/**
 * A union decodes by the literals that its options pin, an option admits a value exactly where its codec writes the value, and a union is a union of anything.
 *
 * A union decodes by the literals that its options pin.
 *
 * Two options that pin distinct required string literals at the same key paths never admit one
 * attribute, so the literals name the option that reads it. Every result must equal the result of
 * attempting each option in turn, and a union that pins no such paths must still decode.
 *
 *
 * An option admits a value exactly where its codec writes the value.
 *
 * A union asks each option whether the option writes the value, and the write of the first option
 * that admits it. The option of a literal of base `string` or `boolean` decides the question by
 * `===`, so the union builds no refusal for each option that does not hold the value. Every other
 * option asks its codec. The two routes give one answer, so the table holds a row for each kind of
 * option that `optionOfTerm` builds. A new literal base needs one row.
 *
 *
 * A term has no codec where the judgment refuses an option of a union, or the element of a set.
 *
 * A slice, a meet or an opening builds a term whose children no former built, so no declaration
 * judged those children. The `union` row and the `set` row of `denote` are where the judgment of
 * such a child runs. A row that read the codec of the child without the judgment gave a codec to a
 * term that the judgment refuses.
 *
 *
 * A union of anything, not only of objects.
 *
 * `union` used to take specs, so every option was a map. The options are codecs now, and the rule
 * that picks one is the same rule it always was — **exactly one option must match** — but what
 * "match" means has to be stated twice, because encoding and decoding know different things.
 *
 * Decoding knows the member the attribute carries, which is a fact about the data. Encoding knows
 * only the JavaScript value — and it could not once ask the codecs directly, because **encoding did
 * not validate**: a codec's input is typed, so `number` given `'x'` wrote `{ N: 'x' }` rather than
 * failing. That was the whole reason `carries` exists.
 *
 * It asks now. Every row validates, `accepts` is an iff with `encode`, and the write side resolves by
 * asking each option rather than by writing through it. `carries` survives as the *declaration*'s
 * filter, which is a question about two codecs rather than about a value.
 */

import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import { DynamoNumber } from '../../attribute'
import { codecOfTerm } from '../../capabilities'
import type { AnyCodec, UnionCodec } from '../../codec'
import {
    array,
    binary,
    boolean,
    CodecError,
    decimal,
    fill,
    item,
    meet,
    nullValue,
    number,
    object,
    optional,
    set,
    string,
    termOf,
    union,
} from '../../codec'
import type { Option } from '../../denote'
import { altSem, optionOfTerm } from '../../denote'
import { failed } from '../../result'
import type { Term } from '../../term'
import { checkRoundTrip } from '../../testing'

type Row = { readonly M: Record<string, AttributeValue> }

const optionsOf = (codec: { readonly def: unknown }): Option[] =>
    (
        codec.def as { options: Parameters<typeof optionOfTerm>[0][] }
    ).options.map(optionOfTerm)

/** The decode of each option, counted: the count says which options a decode touched. */
const counted = (all: readonly Option[]) => {
    const calls = { n: 0 }
    const wrapped = all.map(
        (option): Option => ({
            ...option,
            pair: {
                ...option.pair,
                decode: (attribute: AttributeValue, enclosing: number) => {
                    calls.n++
                    return option.pair.decode(attribute, enclosing)
                },
            },
        }),
    )
    return { wrapped, calls }
}

/** Each valid row, each row damaged at every attribute, and each pair of rows mixed. */
const pool = (valid: readonly Row[]): Row[] => {
    const out: Row[] = [...valid]
    for (const row of valid) {
        for (const name of Object.keys(row.M)) {
            const { [name]: _dropped, ...rest } = row.M
            out.push({ M: rest }, { M: { ...row.M, [name]: { S: 'zz' } } })
        }
        out.push({ M: { ...row.M, extra: { S: 'x' } } })
    }
    for (const a of valid)
        for (const b of valid) out.push({ M: { ...a.M, ...b.M } })
    return out
}

const agreeOn = (all: readonly Option[], rows: readonly Row[]) => {
    const fast = altSem(all).pair.decode
    const slow = altSem(all, false).pair.decode
    let decoded = 0
    for (const row of rows) {
        const a = fast(row as AttributeValue, 0)
        const b = slow(row as AttributeValue, 0)
        if (failed(b)) {
            expect(failed(a), JSON.stringify(row)).toBe(true)
            expect((a as { message: string }).message).toBe(
                (b as { message: string }).message,
            )
        } else {
            decoded++
            expect(a, JSON.stringify(row)).toEqual(b)
        }
    }
    return decoded
}

const categories = union([
    object({ category: string('DOG'), breed: string }),
    object({ category: string('CAT'), coat: string }),
])

const listings = union([
    object({ listing: string('SALE'), price: decimal }),
    object({ listing: string('AUCTION'), startBid: decimal }),
    object({ listing: string('RENTAL'), daily: decimal }),
])

const statuses = union([
    object({ status: string('AVAILABLE') }),
    object({ status: string('ADOPTED'), adopterId: string }),
])

const cross = meet(categories, listings, statuses)

const cell = (a: number, k: number, s: number): Row => ({
    M: {
        category: { S: ['DOG', 'CAT'][a] as string },
        ...(a === 0 ? { breed: { S: 'beagle' } } : { coat: { S: 'tabby' } }),
        listing: {
            S: ['SALE', 'AUCTION', 'RENTAL'][k] as string,
        },
        ...{ [['price', 'startBid', 'daily'][k] as string]: { N: '5' } },
        status: { S: ['AVAILABLE', 'ADOPTED'][s] as string },
        ...(s === 1 ? { adopterId: { S: 'owner-1' } } : {}),
    },
})

const crossRows = [0, 1].flatMap((a) =>
    [0, 1, 2].flatMap((k) => [0, 1].map((s) => cell(a, k, s))),
)

const kinds = {
    'a literal of base string': string('A'),
    'a literal of base string, empty': string(''),
    'a literal of base boolean, true': boolean(true),
    'a literal of base boolean, false': boolean(false),
    'a literal of base number': number(1),
    'the base string': string,
    'the base number': number,
    null: nullValue,
    'an object': object({ a: string }),
    'a list': array(string),
}

const values: Record<string, unknown> = {
    A: 'A',
    B: 'B',
    'the empty string': '',
    'a lower case letter': 'a',
    'a numeral string': '1',
    'a number': 1,
    zero: 0,
    'a numeral': DynamoNumber.from('1'),
    true: true,
    false: false,
    null: null,
    undefined: undefined,
    'an empty object': {},
    'an object with a': { a: 'x' },
    'an empty list': [],
    'a list of strings': ['x'],
    bytes: new Uint8Array(1),
}

const writes = (encode: (value: never) => unknown, value: unknown): boolean => {
    try {
        return !failed(encode(value as never) as never)
    } catch {
        return false
    }
}

const adapted = (): Term => ({
    kind: 'held',
    inner: { kind: 'prim', base: 'string' },
    outer: { kind: 'prim', base: 'string' },
    f: (value: never) => value,
    g: (held: never) => held,
})

// two adapters on one union: the declaration cannot show that the options are compatible
const incompatible = (): Term => ({
    kind: 'union',
    options: [adapted(), adapted()],
})

describe('a union of options that pin distinct literals decodes by the literals', () => {
    it('gives the result and the message of attempting, on valid and damaged rows', () => {
        const rows = pool(crossRows)
        const decoded = agreeOn(optionsOf(cross), rows)
        expect(decoded).toBeGreaterThanOrEqual(crossRows.length)
        expect(rows.length).toBeGreaterThan(decoded)
    })

    it('reads only the option that the literals name', () => {
        const { wrapped, calls } = counted(optionsOf(cross))
        const last = crossRows[crossRows.length - 1] as Row
        expect(
            failed(altSem(wrapped).pair.decode(last as AttributeValue, 0)),
        ).toBe(false)
        expect(calls.n).toBe(1)
        calls.n = 0
        altSem(wrapped, false).pair.decode(last as AttributeValue, 0)
        expect(calls.n).toBe(crossRows.length)
    })

    it('reads only the option that the literals name, past six fields', () => {
        // option 0 pins seven fields to '0', and option j pins field j to '1': no six fields tell them apart
        const fields = [1, 2, 3, 4, 5, 6, 7]
        const bit = (k: number, j: number) => (k === j ? '1' : '0')
        const seven = union(
            Array.from({ length: 8 }, (_, k) =>
                object(
                    Object.fromEntries(
                        fields.map((j) => [`f${j}`, string(bit(k, j))]),
                    ),
                ),
            ) as never,
        )
        const all = optionsOf(seven)
        const rows: Row[] = Array.from({ length: 8 }, (_, k) => ({
            M: Object.fromEntries(
                fields.map((j) => [`f${j}`, { S: bit(k, j) }]),
            ),
        }))
        expect(agreeOn(all, pool(rows))).toBeGreaterThanOrEqual(rows.length)
        const { wrapped, calls } = counted(all)
        const last = rows[rows.length - 1] as Row
        expect(
            failed(altSem(wrapped).pair.decode(last as AttributeValue, 0)),
        ).toBe(false)
        expect(calls.n).toBe(1)
    })

    it('reads only the option that the literals name, past 64 tuples', () => {
        // each option pins nine literals at x and nine at y, so {x, y} gives 81 tuples per option.
        // x alone separates options 0 and 1, and y alone separates options 0 and 2.
        const lits = (p: string) =>
            Array.from({ length: 9 }, (_, i) => `${p}${i}`)
        const pinUnion = (values: readonly string[]) =>
            union(values.map((s) => string(s)) as never)
        const big = union(
            [
                [lits('a'), lits('c')],
                [lits('b'), lits('c')],
                [lits('a'), lits('d')],
            ].map(([x, y]) =>
                object({
                    x: pinUnion(x as string[]),
                    y: pinUnion(y as string[]),
                }),
            ) as never,
        )
        const all = optionsOf(big)
        const rows: Row[] = [
            { M: { x: { S: 'a0' }, y: { S: 'c0' } } },
            { M: { x: { S: 'b0' }, y: { S: 'c0' } } },
            { M: { x: { S: 'a0' }, y: { S: 'd0' } } },
        ]
        expect(agreeOn(all, pool(rows))).toBeGreaterThanOrEqual(rows.length)
        const { wrapped, calls } = counted(all)
        const last = rows[rows.length - 1] as Row
        expect(
            failed(altSem(wrapped).pair.decode(last as AttributeValue, 0)),
        ).toBe(false)
        expect(calls.n).toBe(1)
    })

    it('answers a row that the named option refuses as attempting does', () => {
        const row = cell(1, 2, 1)
        const damaged: Row = { M: { ...row.M, daily: { S: 'not a number' } } }
        const fast = altSem(optionsOf(cross)).pair.decode(
            damaged as AttributeValue,
            0,
        )
        const slow = altSem(optionsOf(cross), false).pair.decode(
            damaged as AttributeValue,
            0,
        )
        expect(failed(fast)).toBe(true)
        expect((fast as { message: string }).message).toBe(
            (slow as { message: string }).message,
        )
    })
})

describe('a union whose options pin no distinct literals still decodes', () => {
    it('attempts each option where two options pin one literal', () => {
        const shared = union([
            object({ kind: string('A'), n: number }),
            object({ kind: string('A'), s: string }),
        ])
        const rows: Row[] = [
            { M: { kind: { S: 'A' }, n: { N: '1' } } },
            { M: { kind: { S: 'A' }, s: { S: 'x' } } },
        ]
        const all = optionsOf(shared)
        expect(agreeOn(all, pool(rows))).toBeGreaterThanOrEqual(2)
        const { wrapped, calls } = counted(all)
        altSem(wrapped).pair.decode(rows[1] as AttributeValue, 0)
        expect(calls.n).toBe(2)
    })

    it('attempts each option where an option is no object', () => {
        const mixed = union([string, number])
        const all = optionsOf(mixed)
        const decode = altSem(all).pair.decode
        expect(decode({ S: 'a' }, 0)).toBe('a')
        expect(decode({ N: '1' }, 0)).toBe(1)
    })
})

describe('a union of objects that differ only under a key decodes by the path', () => {
    const makePet = (category: string, listing: string, extra: string) =>
        object({
            category: string(category),
            listing: string(listing),
            [extra]: decimal,
        } as never)
    const orders = union([
        object({ id: string, pet: makePet('DOG', 'SALE', 'price') }),
        object({ id: string, pet: makePet('DOG', 'AUCTION', 'startBid') }),
        object({
            id: string,
            pet: makePet('CAT', 'SALE', 'price'),
        }),
        object({
            id: string,
            pet: makePet('CAT', 'AUCTION', 'startBid'),
        }),
    ])
    const order = (category: string, listing: string, extra: string): Row => ({
        M: {
            id: { S: 'i' },
            pet: {
                M: {
                    category: { S: category },
                    listing: { S: listing },
                    [extra]: { N: '5' },
                },
            },
        },
    })
    const valid = [
        order('DOG', 'SALE', 'price'),
        order('DOG', 'AUCTION', 'startBid'),
        order('CAT', 'SALE', 'price'),
        order('CAT', 'AUCTION', 'startBid'),
    ]

    it('gives the result and the message of attempting', () => {
        const damaged: Row[] = valid.flatMap((row): Row[] => [
            { M: { ...row.M, pet: { S: 'oops' } } },
            { M: { ...row.M, pet: { M: { category: { S: 'DOG' } } } } },
            { M: { id: { S: 'i' } } },
        ])
        expect(
            agreeOn(optionsOf(orders), pool(valid).concat(damaged)),
        ).toBeGreaterThanOrEqual(4)
    })

    it('reads only the option that the literals under the key name', () => {
        const { wrapped, calls } = counted(optionsOf(orders))
        const last = valid[3] as Row
        expect(
            failed(altSem(wrapped).pair.decode(last as AttributeValue, 0)),
        ).toBe(false)
        expect(calls.n).toBe(1)
    })
})

describe('a union of options that pin distinct literals of any base decodes by the literals', () => {
    const decodesAsAttempting = (
        options: readonly Parameters<typeof union>[0][number][],
        valid: readonly Row[],
    ) => {
        const all = optionsOf(union(options as never))
        expect(agreeOn(all, pool(valid))).toBeGreaterThanOrEqual(valid.length)
        const { wrapped, calls } = counted(all)
        const last = valid[valid.length - 1] as Row
        expect(
            failed(altSem(wrapped).pair.decode(last as AttributeValue, 0)),
        ).toBe(false)
        expect(calls.n).toBe(1)
    }

    it('reads one option where the tags are numbers under an adapter', () => {
        decodesAsAttempting(
            [
                object({ v: number(1), a: string }),
                object({ v: number(2), b: string }),
                object({ v: number(3), c: string }),
            ],
            [
                { M: { v: { N: '1' }, a: { S: 'x' } } },
                { M: { v: { N: '2' }, b: { S: 'x' } } },
                { M: { v: { N: '3' }, c: { S: 'x' } } },
            ],
        )
    })

    it('reads one option where the tags are decimals', () => {
        decodesAsAttempting(
            [
                object({ v: decimal('1.5'), a: string }),
                object({ v: decimal('2'), b: string }),
            ],
            [
                { M: { v: { N: '1.5' }, a: { S: 'x' } } },
                { M: { v: { N: '2' }, b: { S: 'x' } } },
            ],
        )
    })

    it('reads one option where the tags are booleans', () => {
        decodesAsAttempting(
            [
                object({ flag: boolean(true), a: string }),
                object({ flag: boolean(false), b: string }),
            ],
            [
                { M: { flag: { BOOL: true }, a: { S: 'x' } } },
                { M: { flag: { BOOL: false }, b: { S: 'x' } } },
            ],
        )
    })

    it('keeps a string tag and a number tag of one text apart', () => {
        decodesAsAttempting(
            [
                object({ k: string('1'), a: string }),
                object({ k: number(1), b: string }),
            ],
            [
                { M: { k: { S: '1' }, a: { S: 'x' } } },
                { M: { k: { N: '1' }, b: { S: 'x' } } },
            ],
        )
    })

    it('answers a number that is no stored numeral as attempting does', () => {
        const all = optionsOf(
            union([
                object({ v: number(1), a: string }),
                object({ v: number(2), b: string }),
            ]),
        )
        const row = { M: { v: { N: '2.0' }, b: { S: 'x' } } } as Row
        const fast = altSem(all).pair.decode(row as AttributeValue, 0)
        const slow = altSem(all, false).pair.decode(row as AttributeValue, 0)
        expect(failed(fast)).toBe(failed(slow))
        if (failed(fast) && failed(slow))
            expect(fast.message).toBe(slow.message)
    })
})

describe('a union whose tag sits under a fill field decodes as attempting does', () => {
    // A row that lacks the tag reads as the fill value, so the tag is no required literal of the stored
    // view. The row must still reach the option that the fill value names.
    const tagged = union([
        object({
            kind: fill(string('A'), 'A'),
            a: string,
        }),
        object({ kind: string('B'), b: string }),
    ])
    const valid: Row[] = [
        { M: { kind: { S: 'A' }, a: { S: 'x' } } },
        { M: { kind: { S: 'B' }, b: { S: 'x' } } },
    ]

    it('gives the result and the message of attempting, on valid and damaged rows', () => {
        expect(agreeOn(optionsOf(tagged), pool(valid))).toBeGreaterThanOrEqual(
            valid.length,
        )
    })

    it('reads a row that lacks the tag as the option that the fill value names', () => {
        const row: Row = { M: { a: { S: 'x' } } }
        expect(tagged.decode(row as AttributeValue)).toEqual({
            kind: 'A',
            a: 'x',
        })
    })
})

describe('a union writes a value through an option exactly where the codec of the option writes the value', () => {
    for (const [kind, codec] of Object.entries(kinds)) {
        it(`holds for ${kind}`, () => {
            const option = optionOfTerm(termOf(codec as never))
            const { encode } = altSem([option]).pair
            for (const [what, value] of Object.entries(values)) {
                expect(
                    !failed(encode(value as never, 0)),
                    `${kind} and ${what}`,
                ).toBe(writes(option.codec.encode as never, value))
            }
        })
    }

    it('writes through a literal of base string at its own value only', () => {
        const { encode } = altSem([optionOfTerm(termOf(string('A')))]).pair
        expect(encode('A' as never, 0)).toEqual({ S: 'A' })
        expect(encode('B' as never, 0)).toBeInstanceOf(CodecError)
    })
})

describe('a term has no codec where the judgment refuses a child that no former built', () => {
    it('refuses an option of a union that breaks the compatibility rule', () => {
        const outer: Term = { kind: 'union', options: [incompatible()] }
        expect(() => codecOfTerm(outer)).toThrow(/not shown compatible/)
    })

    it('refuses the element of a set that breaks the compatibility rule', () => {
        const set: Term = { kind: 'set', elem: incompatible() }
        expect(() => codecOfTerm(set)).toThrow(/not shown compatible/)
    })
})

describe('a union of bare attributes', () => {
    const Scalar = union([string, number])

    it('writes the member of whichever option takes the value', () => {
        expect(Scalar.unsafeEncode('x')).toEqual({ S: 'x' })
        expect(Scalar.unsafeEncode(4)).toEqual({ N: '4' })
    })

    it('reads back the option the member names', () => {
        expect(Scalar.unsafeDecode({ S: 'x' })).toBe('x')
        expect(Scalar.unsafeDecode({ N: '4' })).toBe(4)
    })

    it('says what it holds, per option, rather than "some attribute"', () => {
        const written = Scalar.unsafeEncode('x')
        // the type is `S | N`, so reading either member needs the narrowing to have happened
        expect('S' in written ? written.S : written.N).toBe('x')
    })

    /**
     * **Pins wording no law has, deliberately.** The refusal is asserted as a `CodecError` beside
     * it; what the regex adds is the diagnostic, which is this test's subject. Here it is that the refusal
     * *lists the options*, so a caller of a generated union learns what it could have passed.
     */
    it('refuses a value no option takes, naming the options', () => {
        expect(() => Scalar.unsafeEncode(true as never)).toThrow(CodecError)
        expect(() => Scalar.unsafeEncode(true as never)).toThrow(
            /no option admits this value; options are string \| number/,
        )
    })

    it('refuses a member no option writes', () => {
        expect(() => Scalar.unsafeDecode({ BOOL: true })).toThrow(CodecError)
    })

    it('round-trips, held by an entity that generates both options', () => {
        checkRoundTrip(item(object({ v: Scalar })), {
            count: 200,
            seed: 20260827,
        })
    })
})

describe('the kind of value is a filter, not the answer', () => {
    /**
     * Two options that take the same kind of value and are still never ambiguous.
     *
     * Filtering by kind leaves both, so both are tried, and exactly one accepts the value. This is
     * the case that rules out deciding by kind alone.
     */
    const Tag = union([string('A'), string('B')])

    it('is settled by trying, where the kind cannot settle it', () => {
        expect(Tag.unsafeEncode('A')).toEqual({ S: 'A' })
        expect(Tag.unsafeEncode('B')).toEqual({ S: 'B' })
        expect(Tag.unsafeDecode({ S: 'B' })).toBe('B')
    })

    it('refuses a string neither literal admits', () => {
        expect(() => Tag.unsafeEncode('C' as never)).toThrow(CodecError)
    })

    /**
     * And the pair that is refused before any value exists.
     *
     * `string` writes `'1'` as an `S` and `decimal` writes it as an `N`, so the option order would
     * decide the attribute, and the declaration cannot show the pair compatible. That is a fact
     * about the declaration, so it is reported there rather than on the first encode.
     */
    it('is refused at the declaration, where two options write one value to two attributes', () => {
        const declare = union as unknown as (
            options: readonly AnyCodec[],
        ) => UnionCodec<string, readonly AnyCodec[]>
        // both are handed a string and neither checks it, which is a fact about the declaration
        expect(() => declare([string, decimal])).toThrow(CodecError)
    })
})

describe('mixed kinds', () => {
    const Note = union([object({ at: string, text: string }), string])

    it('takes a map or a bare string', () => {
        expect(Note.unsafeEncode({ at: 'now', text: 't' })).toEqual({
            M: { at: { S: 'now' }, text: { S: 't' } },
        })
        expect(Note.unsafeEncode('bare')).toEqual({ S: 'bare' })
    })

    it('reads a map and a bare string back as the value that was written', () => {
        expect(Note.unsafeDecode({ S: 'bare' })).toBe('bare')
        expect(
            Note.unsafeDecode({ M: { at: { S: 'now' }, text: { S: 't' } } }),
        ).toEqual({ at: 'now', text: 't' })
    })

    it('nests, like any other attribute codec', () => {
        const Held = object({ note: Note, n: optional(number) })
        expect(Held.unsafeEncode({ note: 'hi' })).toEqual({
            M: { note: { S: 'hi' } },
        })
    })

    it('has no whole-item reading, because an item is always a map', () => {
        // @ts-expect-error the union can hold an `S`, so there is no item to read
        const _no = () => item(Note).unsafeEncode({ at: 'a', text: 't' })
        void _no
    })

    it('and an all-object union still has one', () => {
        const Line = union([
            object({ petId: string, price: decimal }),
            object({ petIds: array(string) }),
        ])
        expect(item(Line).unsafeEncode({ petId: 'p', price: '1' })).toEqual({
            petId: { S: 'p' },
            price: { N: '1' },
        })
    })
})

describe('what the value cannot tell apart', () => {
    /**
     * A set and a list, which the value *does* tell apart — because a set is held as a `Set`.
     *
     * This is the case that decided it. Held as an array, a set and a list were given the same value
     * and read back as the same type, so nothing chose between them and the union was refused. Held
     * as a `Set` they are disjoint in both directions: `Set<string>` against `readonly string[]` at
     * the declaration, and `SS` against `L` in the table.
     */
    const Tags = union([set(string), array(string)])

    it('writes SS for a set and L for a list', () => {
        expect(Tags.unsafeEncode(new Set(['b', 'a']))).toEqual({
            SS: ['a', 'b'],
        })
        expect(Tags.unsafeEncode(['b', 'a'])).toEqual({
            L: [{ S: 'b' }, { S: 'a' }],
        })
    })

    it('and reads each back as what it is', () => {
        expect(Tags.unsafeDecode({ SS: ['a', 'b'] })).toEqual(
            new Set(['a', 'b']),
        )
        expect(Tags.unsafeDecode({ L: [{ S: 'b' }, { S: 'a' }] })).toEqual([
            'b',
            'a',
        ])
    })

    it('which is the distinction the ordering of a list depends on', () => {
        // a list keeps the order it was given; a set has none to keep
        expect(Tags.unsafeDecode(Tags.unsafeEncode(['c', 'a', 'b']))).toEqual([
            'c',
            'a',
            'b',
        ])
    })

    it('and kinds that differ are not ambiguous at all', () => {
        const Blob = union([binary, boolean])
        expect(Blob.unsafeEncode(true)).toEqual({ BOOL: true })
        expect(Blob.unsafeEncode(Uint8Array.from([1]))).toEqual({
            B: Uint8Array.from([1]),
        })
    })
})
