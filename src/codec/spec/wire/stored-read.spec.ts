/**
 * A read admits the form that the store returns, and refuses a payload that is no value of its member.
 *
 * A numeric read admits the form the store returns, and no other form.
 *
 * DynamoDB accepts `'1.0'`, `'01'` and `'1e0'`, and returns `'1'` for each. The carrier normalises,
 * so a read of `'1.0'` would hold `1` and write `'1'`: the value read would not write back to the
 * attribute read. The store returns no such numeral, so each numeric read refuses the numeral.
 *
 *
 * A read refuses an attribute whose payload is no value of its member.
 *
 * An attribute comes from outside the program. `{ S: 5 }` names the member `S` and holds a number,
 * and a read that checks the name of the member only hands the number back as a pet name. Each
 * member has one type of payload, and one check in `expect` holds it for every reader.
 */

import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import {
    type AnyCodec,
    array,
    binary,
    boolean,
    decimal,
    nullValue,
    number,
    object,
    opaque,
    set,
    string,
} from '../../codec'
import { native } from '../../native'
import { dynamoNumber } from '../../prisms'
import { failed } from '../../result'

const refused = ['1.0', '01', '1e0']

const stored = ['1', '1.5']

const reason = (text: string): string =>
    `'${text}' is not in the form the store returns: the store returns '1' for this numeral, so the value read would not write back`

/** Each reader of an `N`, as one codec, with the stored numerals that the codec holds. */
const readers: readonly (readonly [string, AnyCodec, readonly string[]])[] = [
    ['decimal', decimal, stored],
    ['dynamoNumber', dynamoNumber, stored],
    ['number', number, stored],
    // one alternative, because more than one report that no option admits the numeral
    ['a numeric literal', number(1), ['1']],
    ['opaque', opaque, stored],
    ['native', native as AnyCodec, stored],
]

/** Each member with a payload of another type, and the codec that reads the member. */
const wrong: readonly (readonly [string, AttributeValue, AnyCodec])[] = [
    ['S', { S: 5 } as never, string],
    ['N', { N: 5 } as never, dynamoNumber],
    ['N', { N: 5 } as never, number],
    ['B', { B: 'bytes' } as never, binary],
    ['BOOL', { BOOL: 'true' } as never, boolean],
    ['NULL', { NULL: false } as never, nullValue],
    ['L', { L: 'abc' } as never, array(string)],
    ['M', { M: ['a'] } as never, object({ petName: string })],
    ['SS', { SS: 'ab' } as never, set(string)],
]

describe('a numeric read refuses a numeral that the store would not return, so every read writes back', () => {
    for (const [name, codec, holds] of readers) {
        it(`${name} refuses a numeral that the store would not return, and writes back what it holds`, () => {
            for (const text of refused) {
                const read = codec.decode({ N: text })
                expect(failed(read) && read.message).toBe(reason(text))
            }
            for (const text of holds) {
                const read = codec.unsafeDecode({ N: text })
                expect(codec.unsafeEncode(read as never)).toEqual({ N: text })
            }
        })
    }

    it('at a numeric literal of more than one alternative', () => {
        const literal = number(1, 1.5)
        for (const text of refused) {
            expect(failed(literal.decode({ N: text }))).toBe(true)
        }
        for (const text of stored) {
            const read = literal.unsafeDecode({ N: text })
            expect(literal.unsafeEncode(read)).toEqual({ N: text })
        }
    })

    const sets: readonly (readonly [string, AnyCodec])[] = [
        ['set(number)', set(number)],
        ['set(decimal)', set(decimal)],
        ['opaque', opaque],
        ['native', native as AnyCodec],
    ]
    for (const [name, codec] of sets) {
        it(`at an NS, read by ${name}`, () => {
            for (const text of refused) {
                const attribute: AttributeValue = { NS: ['2', text] }
                const read = codec.decode(attribute)
                expect(failed(read) && read.message).toContain(reason(text))
            }
            const attribute: AttributeValue = { NS: stored }
            const read = codec.unsafeDecode(attribute)
            expect(codec.unsafeEncode(read as never)).toEqual(attribute)
        })
    }
})

describe('a read refuses a payload of the wrong type, for every member', () => {
    it.each(wrong)(
        'at %s, through a codec of the member',
        (_, stored, codec) => {
            expect(failed(codec.decode(stored as never))).toBe(true)
        },
    )

    it.each(wrong)(
        'at %s, through opaque and native, which read every member',
        (_, stored) => {
            expect(failed(opaque.decode(stored as never))).toBe(true)
            expect(failed((native as AnyCodec).decode(stored as never))).toBe(
                true,
            )
        },
    )

    it('names the member and the payload, and no stored value', () => {
        const refused = string.decode({ S: 5 } as never)
        expect(failed(refused)).toBe(true)
        expect(String(refused)).toMatch(/'S' holds number/)
    })

    it('reads the payload that the member holds', () => {
        expect(string.decode({ S: 'Rex' })).toBe('Rex')
        expect(
            object({ petName: string }).decode({
                M: { petName: { S: 'Rex' } },
            }),
        ).toEqual({
            petName: 'Rex',
        })
    })
})
