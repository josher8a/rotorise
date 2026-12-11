/**
 * A refusal of `at` names its kind, and a failure carries the path that it took.
 *
 * A refusal carries its kind as data.
 *
 * A reader that tells one refusal from another reads `kind`. The wording of a message is for a
 * person, and a reworded message must not change what a reader decides. Each source below states
 * the kind that its refusal carries.
 *
 *
 * Where a failure happened, not only what it was.
 *
 * A row is data somebody else wrote, possibly years ago. "expected attribute member 'S', found 'N'"
 * is true and useless on a thirty-attribute entity — it names the disagreement and not the place.
 * Each composite knows only its own segment, which is exactly the one the level beneath cannot
 * know, so the path is assembled as the error unwinds.
 */

import { describe, expect, it } from 'vitest'
import { CodecError, RotoriseError, tableItem } from '../../../Rotorise'
import type { AttributeMap } from '../../attribute'
import {
    array,
    at as atOf,
    decimal,
    held,
    item,
    item as itemOf,
    list,
    narrow,
    never,
    number,
    object,
    optional,
    refine,
    string,
    union,
} from '../../codec'
import { Disagreement } from '../../result'
import { checkEquivalent } from '../../testing'

const pathOf = (run: () => unknown): readonly (string | number)[] => {
    try {
        run()
    } catch (thrown) {
        if (thrown instanceof CodecError) return thrown.path
        throw thrown
    }
    throw new Error('expected a CodecError')
}

describe('a refusal of `at`', () => {
    it('a path that no variant declares is vacant, because the walk finds no attribute', () => {
        const Pet = itemOf(object({ name: string }))
        try {
            // @ts-expect-error there is no such attribute
            atOf(Pet, ['owner'])
            expect.unreachable()
        } catch (thrown) {
            expect(thrown).toBeInstanceOf(CodecError)
            expect((thrown as CodecError).kind).toBe('vacant')
        }
    })

    it('a segment below a clause that keeps no option is vacant, because the bottom declares no attribute', () => {
        const Pet = itemOf(
            object({
                pet: union([
                    object({ kind: string('dog'), name: string }),
                    object({ kind: string('cat'), name: string }),
                ]),
            }),
        )
        const none = narrow(
            atOf(Pet, ['pet']),
            object({ kind: string('bird') }),
        )
        try {
            // @ts-expect-error the clause keeps no member, so the place offers no name
            atOf(none, ['name'])
            expect.unreachable()
        } catch (thrown) {
            expect(thrown).toBeInstanceOf(CodecError)
            expect((thrown as CodecError).kind).toBe('vacant')
        }
    })

    it('a path that some variants declare only is someVariants, because a write leaves another variant unreadable', () => {
        const empty = object({ kind: string('dog'), tag: optional(never) })
        const full = object({ kind: string('cat'), tag: string })
        // @ts-expect-error a variant does not declare `tag`, so the path refuses at the type as on use
        const tag = atOf(itemOf(object({ pet: union([empty, full]) })), [
            'pet',
            'tag',
        ])
        const read = tag.decode({ S: 'v' })
        expect(read).toBeInstanceOf(CodecError)
        expect((read as CodecError).kind).toBe('someVariants')
        const written = tag.encode('v')
        expect(written).toBeInstanceOf(CodecError)
        expect((written as CodecError).kind).toBe('someVariants')
    })

    it('a path that the variants declare differently is ambiguous, because no one codec encodes it', () => {
        const Pet = itemOf(
            object({
                pet: union([
                    object({ kind: string('dog'), age: number }),
                    object({ kind: string('cat'), age: string }),
                ]),
            }),
        )
        // @ts-expect-error the variants declare `age` differently, so the path refuses at the type as on use
        const age = atOf(Pet, ['pet', 'age'])
        const read = age.decode({ S: '3' })
        expect(read).toBeInstanceOf(CodecError)
        expect((read as CodecError).kind).toBe('ambiguous')
        const written = age.encode('3')
        expect(written).toBeInstanceOf(CodecError)
        expect((written as CodecError).kind).toBe('ambiguous')
    })

    it('a refusal of a value is refused, because no reader tells it from another', () => {
        const refusal = string.decode({ N: '1' })
        expect(refusal).toBeInstanceOf(CodecError)
        expect((refusal as CodecError).kind).toBe('refused')
    })
})

describe('a refusal of the key builder', () => {
    type Adoption = {
        adoptionId: string
        petId: string
        status: 'OPEN' | 'CLOSED'
        updatedAt: string
    }
    const Adoptions = tableItem<Adoption>()(
        {
            PK: ['adoptionId'],
            SK: ['petId'],
            GSI1PK: ['status'],
            GSI1SK: ['status', 'updatedAt'],
        },
        {
            codec: itemOf(
                object({
                    adoptionId: string,
                    petId: string,
                    status: string('OPEN', 'CLOSED'),
                    updatedAt: string,
                }),
            ),
            key: { partition: 'PK', sort: 'SK' },
        },
    )
    const kindOf = (run: () => unknown) => {
        try {
            const value = run()
            if (value instanceof CodecError) return value.kind
        } catch (thrown) {
            if (thrown instanceof CodecError || thrown instanceof RotoriseError)
                return thrown.kind
            return expect.unreachable()
        }
        return expect.unreachable()
    }

    it('a segment that holds the separator is a separator refusal, because the key reads back as two', () => {
        const item = {
            adoptionId: 'a#b',
            petId: 'p1',
            status: 'OPEN',
            updatedAt: 'now',
        } as const
        expect(kindOf(() => Adoptions.unsafeKey('PK', item))).toBe('separator')
    })

    it('a change to a table key is a rewrite refusal, because DynamoDB cannot update a key attribute', () => {
        const untyped = Adoptions.keyUpdates as (c: object) => unknown
        expect(kindOf(() => untyped({ adoptionId: 'other' }))).toBe('rewrite')
    })

    it('a change that leaves a component of a touched key out is a rewrite refusal, because the key cannot be rebuilt', () => {
        const untyped = Adoptions.keyUpdates as (c: object) => unknown
        expect(kindOf(() => untyped({ updatedAt: 'later' }))).toBe('rewrite')
    })

    it('a write of a decided attribute at another value is a decided refusal, because the codec admits one value', () => {
        type Litter = { litterId: string; species: 'DOG'; born: string }
        const Litters = tableItem<Litter>()(
            { PK: ['litterId'], GSI1PK: ['species', 'born'] },
            {
                codec: itemOf(
                    object({
                        litterId: string,
                        species: string('DOG'),
                        born: string,
                    }),
                ),
            },
        )
        const untyped = Litters.keyUpdates as (c: object) => unknown
        expect(kindOf(() => untyped({ species: 'CAT', born: 'x' }))).toBe(
            'decided',
        )
    })

    it('any other refusal is refused, because no reader tells it apart', () => {
        expect(
            kindOf(() => {
                throw new RotoriseError('a refusal of no kind')
            }),
        ).toBe('refused')
    })
})

describe('a failed property check', () => {
    const short = (name: string): name is string => name.length < 3
    const throughHeld = (
        encode: (value: string) => string,
        decode: (value: string) => string,
    ) => held(string, string, { encode, decode })
    const same = (value: string) => value

    it('two codecs that disagree on whether a value can be written are a disagreement, not a refusal of a value', () => {
        expect(() =>
            checkEquivalent(string, refine(string, short), { count: 50 }),
        ).toThrow(Disagreement)
    })

    it('two codecs that write one value differently are a disagreement, because the check compares the written value', () => {
        const upper = throughHeld((value) => value.toUpperCase(), same)
        expect(() => checkEquivalent(string, upper, { count: 50 })).toThrow(
            Disagreement,
        )
    })

    it('two codecs that disagree on whether a written value can be read are a disagreement', () => {
        const reads = throughHeld(same, (value) => {
            if (!short(value)) throw new Error('too long to read')
            return value
        })
        expect(() => checkEquivalent(string, reads, { count: 50 })).toThrow(
            Disagreement,
        )
    })

    it('two codecs that read one written value differently are a disagreement, because the check compares the read value', () => {
        const marked = throughHeld(same, (value) => `${value}!`)
        expect(() => checkEquivalent(string, marked, { count: 50 })).toThrow(
            Disagreement,
        )
    })
})

describe('a failure carries the path it took', () => {
    it('names the attribute, at the top level', () => {
        const Pet = item(
            object({
                id: string,
                age: number,
            }),
        )
        expect(
            pathOf(() => Pet.unsafeDecode({ id: { S: 'p' }, age: { S: '3' } })),
        ).toEqual(['age'])
    })

    it('names the index, inside a list', () => {
        const Tags = item(object({ tags: array(string) }))
        expect(
            pathOf(() =>
                Tags.unsafeDecode({ tags: { L: [{ S: 'a' }, { N: '2' }] } }),
            ),
        ).toEqual(['tags', 1])
    })

    it('names the key, inside an open block', () => {
        const Prices = item(
            object({
                prices: object([string, optional(decimal)]),
            }),
        )
        expect(
            pathOf(() =>
                Prices.unsafeDecode({
                    prices: { M: { dog: { N: '1' }, cat: { S: 'x' } } },
                }),
            ),
        ).toEqual(['prices', 'cat'])
    })

    it('names the position, inside a tuple', () => {
        const Pair = item(
            object({
                pair: list(string, number),
            }),
        )
        expect(
            pathOf(() =>
                Pair.unsafeDecode({ pair: { L: [{ S: 'a' }, { S: 'b' }] } }),
            ),
        ).toEqual(['pair', 1])
    })

    it('reads as a document path, which is what you paste into a query', () => {
        const Order = item(
            object({
                lines: array(object({ tender: object({ note: string }) })),
            }),
        )
        const broken: AttributeMap = {
            lines: {
                L: [{ M: { tender: { M: { note: { N: '7' } } } } }],
            },
        }
        // PINS A FACT NO LAW HAS, deliberately: the assembled path *is* what this file is for,
        // so the exact string is the subject rather than a stand-in for a refusal. A rewrite that
        // changed it would be changing the thing under test. It stays as it is.
        try {
            Order.unsafeDecode(broken)
            expect.unreachable()
        } catch (thrown) {
            const error = thrown as CodecError
            expect(error.message).toBe(
                "at lines[0].tender.note: expected attribute member 'S', found 'N'",
            )
            // the failure itself is still available without the path spliced in
            expect(error.reason).toBe(
                "expected attribute member 'S', found 'N'",
            )
        }
    })

    /** Encoding fails too — `literal` checks on the way out, and says where. */
    it('says where on the way out, not only on the way in', () => {
        const Row = item(
            object({
                kind: string('A'),
                id: string,
            }),
        )
        expect(
            pathOf(() => Row.unsafeEncode({ kind: 'B' as 'A', id: 'x' })),
        ).toEqual(['kind'])
    })

    it('is empty when the failure is the item itself', () => {
        const Pet = item(object({ id: string }))
        expect(pathOf(() => Pet.unsafeDecode({}))).toEqual([])
    })
})
