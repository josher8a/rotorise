/**
 * The types of a list, of the marshaller that a codec replaces, and of the constants of a spec.
 *
 *  The type of a list: the held side and the written side of a positional container.
 *
 *  The type of a list with a spread.
 *
 *  The type of a codec against the type of the marshaller that it replaces.
 *
 *  The type of the constants of a spec: the names that a codec decides.
 */

import { attest } from '@ark/attest'
import { describe, expect, it } from 'vitest'
import type { ConstantAttributes } from '../../../Rotorise'
import type { BOOL, L, N, S } from '../../attribute'
import type { AttributeCodec, AttributeOf, Decoded } from '../../build'
import type { Encoded, ObjectSlot } from '../../codec'
import {
    array,
    boolean,
    CodecError,
    decimal,
    fill,
    held,
    list,
    number,
    object,
    optional,
    refine,
    set,
    spread,
    string,
} from '../../codec'
import { fieldOf } from '../../derivedItem'
import type { native } from '../../native'
import { constantOf } from '../../objects'

const framed = list(string, spread(decimal), boolean)

const path = list(string, number, spread(decimal))

/**
 * What the shipped walk answers, for the runtime half of each pairing.
 *
 * The type half is `attest<[Expected], [Actual]>()`, written at each call rather than in here.
 * `attest` reads its own source position, so a type-only assertion inside a helper would compare
 * the helper's *generic* types once and say nothing about any particular spec.
 *
 * Wrapped in tuples so that `never` is expressible: `attest`'s second parameter defaults to `never`
 * and it refuses that as an explicit argument, since it cannot tell it from the default.
 */
const decided = (spec: Record<string, ObjectSlot>): readonly string[] =>
    Object.entries(spec)
        .filter(([, declared]) => constantOf(fieldOf(declared)) !== undefined)
        .map(([name]) => name)
        .sort()

describe('a list with a fixed position after the spread', () => {
    it('holds the shape no array and no tuple can state', () => {
        const held = framed.unsafeDecode({
            L: [{ S: 'a' }, { N: '1' }, { N: '2' }, { BOOL: true }],
        })
        attest<readonly [string, ...string[], boolean]>(held)
        expect(held).toEqual(['a', '1', '2', true])
    })

    it('is still an L', () => {
        const written = framed.unsafeEncode(['a', '1', true])
        attest<L<readonly [S, ...N[], BOOL]>>(written)
        expect(written).toEqual({ L: [{ S: 'a' }, { N: '1' }, { BOOL: true }] })
    })
})

describe('a tuple with a tail', () => {
    it('is still an L', () => {
        const written = path.unsafeEncode(['a', 1])
        attest<L<readonly [S, N, ...N[]]>>(written)
        expect(written).toEqual({ L: [{ S: 'a' }, { N: '1' }] })
    })

    /**
     * Asserted with `attest` and not with an assignment, which is the lesson this pair taught.
     *
     * A fixed `[S, N, N]` *is* assignable to `readonly [S, N, ...N[]]` — three elements satisfy a
     * pattern demanding at least two — so the first version of this shipped a tail typed as a single
     * element and every assignment passed. Only strict equality sees it, on either side.
     */
    it('holds the head by position and the tail by repetition', () => {
        const held = path.unsafeDecode({
            L: [{ S: 'a' }, { N: '1' }, { N: '2.5' }, { N: '3' }],
        })
        attest<readonly [string, number, ...string[]]>(held)
        expect(held).toEqual(['a', 1, '2.5', '3'])
    })

    it('and a tuple without a tail is typed as tightly as it always was', () => {
        const fixed = list(string, number)
        attest<readonly [string, number]>(
            fixed.unsafeDecode({ L: [{ S: 'a' }, { N: '1' }] }),
        )
        attest<L<readonly [S, N]>>(fixed.unsafeEncode(['a', 1]))
    })
})

/**
 * The same question of the types, which is the half a generated run cannot reach.
 *
 * A run over 200 entities says the bytes agreed on those 200. It cannot say the two implementations
 * agree on the *shape* of a row, because a shape is not a value — and shape is what a team needs
 * before a migration: whether the attributes their marshaller writes are the attributes the codec
 * writes, and whether reading their rows back yields the entity they have.
 *
 * `attest<[A], [B]>()` is exact in both directions, so a difference is a named failure with both
 * types printed rather than something to spot by eye. Tuples because `attest` cannot take `never`
 * as an explicit second argument — it cannot tell one from its own default.
 */
describe('the two implementations agree on the shape of a row', () => {
    /** What the SDK's marshaller takes: money as a number, because that is all `N` offers it. */
    type SaleTheirs = {
        id: string
        price: number
        qty: number
        tags: ReadonlySet<string>
        fee: { price: number }
        history: readonly number[]
    }

    /** What ours takes: money as the digits, so a price does not become a float. */
    type SaleOurs = {
        id: string
        price: string
        qty: number
        tags: ReadonlySet<string>
        fee: { price: string }
        history: readonly string[]
    }

    const saleSpec = {
        id: string,
        price: decimal,
        qty: number,
        tags: set(string),
        fee: object({ price: decimal }),
        history: array(decimal),
    }

    /**
     * The bytes are the same, attribute for attribute, nested and inside collections.
     *
     * This is the migration answer: a team's existing rows are exactly the rows the codec writes,
     * so adopting it changes nothing on disk. The two disagree about the *entity*, not the table.
     */

    it('writes what their marshaller writes', () => {
        attest<[Encoded<typeof saleSpec>], [native.ItemEncode<SaleTheirs>]>()
    })

    /**
     * Reading those same bytes back through their marshaller does *not* give our entity, and this
     * is where the three differences are.
     *
     * Written out rather than compared to `SaleOurs`, because the differences are the deliverable:
     * a team can read this and know what changes when they swap implementations, which is the whole
     * reason to have the shape as a type.
     */
    it('reads back as an entity that differs from ours, and says how', () => {
        attest<
            [native.ItemDecode<Encoded<typeof saleSpec>, string>],
            [
                {
                    id: string
                    /**
                     * The digits, as asked — but `qty` too, and `qty` is a count.
                     *
                     * The deviation belongs to the *marshaller*, not to an attribute: telling it to
                     * keep digits keeps them for every `N` in the table. Ours reaches the same
                     * result per attribute, `decimal` where it matters and `number` where it does
                     * not, which is the difference that does not show up in the bytes.
                     */
                    price: string
                    qty: string
                    /** A native set, as a `Set` — which is what `set(...)` reads too. */
                    tags: Set<string>
                    /** Nested maps come back readonly, where the top level does not. */
                    fee: { readonly price: string }
                    /** And a list comes back mutable. */
                    history: string[]
                },
            ]
        >()
    })

    /** Our entity, for contrast — the same rows, read the way the codec reads them. */
    it('is not what the codec decodes', () => {
        attest<
            [Pick<SaleOurs, 'qty' | 'tags'>],
            [{ qty: number; tags: ReadonlySet<string> }]
        >()
    })

    /**
     * Left alone, their marshaller reads `N` as a `number`, widening past the safe range.
     *
     * Which is the reason `price` is a `string` on our side, and the fourth difference: a price
     * that becomes a float stops being the price.
     */
    it('differs again on how a number is read, when not told otherwise', () => {
        attest<
            [native.ItemDecode<Encoded<typeof saleSpec>>],
            [
                {
                    id: string
                    price: number | bigint
                    qty: number | bigint
                    tags: Set<string>
                    fee: { readonly price: number | bigint }
                    history: (number | bigint)[]
                },
            ]
        >()
    })
})

describe('the type and the function agree on what is decided', () => {
    it('on a single-valued literal, which is the whole point', () => {
        const spec = { TAG: string('PET'), id: string }
        attest<[ConstantAttributes<typeof spec>], ['TAG']>()
        expect(decided(spec)).toEqual(['TAG'])
    })

    it('on a many-valued literal, which decides nothing', () => {
        const spec = { status: string('NEW', 'DONE'), id: string }
        attest<[ConstantAttributes<typeof spec>], [never]>()
        expect(decided(spec)).toEqual([])
    })

    it('on several, and on a spec with none at all', () => {
        const several = {
            TAG: string('PET'),
            kind: string('DOG'),
            id: string,
        }
        attest<[ConstantAttributes<typeof several>], ['TAG' | 'kind']>()
        expect(decided(several)).toEqual(['TAG', 'kind'])

        const none = { id: string, price: decimal }
        attest<[ConstantAttributes<typeof none>], [never]>()
        expect(decided(none)).toEqual([])
    })

    /**
     * A literal whose one argument has a union type. The type cannot name one value, so the type
     * decides nothing. The run time holds the one value that the call passed, so the run time decides it.
     *
     * Asking only whether a `constant` was declared made the type call a union decided. The type reads
     * the term now, and a union of texts is refused there. The type answers "nothing" where the run
     * time answers "one value", which is the quiet direction: `keyUpdates` asks for a component that it
     * could build.
     */
    it('on a literal whose argument has a union type, where the type is the more careful', () => {
        const either = string('A' as 'A' | 'B')
        const spec = { kind: either, id: string }
        attest<[ConstantAttributes<typeof spec>], [never]>()
        expect(decided(spec)).toEqual(['kind'])
    })

    /**
     * A wrapper may change the value or admit absence, so neither side should call it decided —
     * and `optional` is the one that used to keep the claim on the record.
     */
    it('on a wrapped literal, which neither calls decided', () => {
        const wrapped = { TAG: optional(string('PET')), id: string }
        attest<[ConstantAttributes<typeof wrapped>], [never]>()
        expect(decided(wrapped)).toEqual([])

        const refined = {
            TAG: refine(string('PET'), (v): v is 'PET' => v === 'PET'),
            id: string,
        }
        attest<[ConstantAttributes<typeof refined>], [never]>()
        expect(decided(refined)).toEqual([])
    })

    /**
     * A fill value is written on **every** write, so the attribute still holds one value, and both
     * halves say so.
     *
     * They did not until the mark carried the codec it marks. A field named that codec as an
     * `AttributeCodec`, which has no `constant`, so the brand was gone before the derivation asked
     * and the type answered `never` while the walk answered the value. It was the quiet direction —
     * the caller was asked for a component the runtime could have supplied — and it predated the
     * field types becoming declarations rather than being caused by it.
     */
    it('on a fill over a literal, which both call decided', () => {
        const stood = {
            TAG: fill(string('PET'), 'PET' as const),
            id: string,
        }
        attest<[ConstantAttributes<typeof stood>], ['TAG']>()
        expect(decided(stood)).toEqual(['TAG'])
    })

    /**
     * A `number` literal is the adapter over a numeral. The function reads the value that the call
     * named, so a numeric discriminator or tag decides, and the type read it as no text and asked
     * for the component that the function could supply.
     */
    it('on a single-valued number, which decides, and on a number of two values, which does not', () => {
        const counted = { age: number(5), litter: number(1, 2), id: string }
        attest<[ConstantAttributes<typeof counted>], ['age']>()
        expect(decided(counted)).toEqual(['age'])
    })

    /**
     * A caller's adapter over a literal owes that the pair cancels. One that refuses its own literal
     * admits no value, so the function decides none. The refusal is not a value, and a key built from
     * it would hold a `CodecError` as a component. The type cannot read the function of a caller, so
     * the type states the attribute as decided where the adapter breaks its pair. The codec refuses
     * every row, so no write reaches the key.
     */
    it('on an adapter that refuses its own literal, where the type reads no function', () => {
        const broken = {
            kind: held(string('DOG'), string, {
                encode: () => 'DOG' as const,
                decode: () => new CodecError('this adapter reads no DOG'),
            }),
            id: string,
        }
        attest<[ConstantAttributes<typeof broken>], ['kind']>()
        expect(decided(broken)).toEqual([])
    })

    /**
     * A `boolean` literal decides one value, as a number literal does, and the function reads it.
     * The type asked for a text or a number only, so it asked for a component that the function
     * could supply.
     */
    it('on a single-valued boolean, which decides', () => {
        const spec = { vaccinated: boolean(true), id: string }
        attest<[ConstantAttributes<typeof spec>], ['vaccinated']>()
        expect(decided(spec)).toEqual(['vaccinated'])
    })
})

describe('the variants of a tagged codec decide a constant that they all state', () => {
    it('on a number that every variant states, which decides, and on two numbers, which decide nothing', () => {
        const agree = {
            DOG: { kind: string('DOG'), litter: number(1) },
            CAT: { kind: string('CAT'), litter: number(1) },
        }
        const differ = {
            DOG: { kind: string('DOG'), litter: number(1) },
            CAT: { kind: string('CAT'), litter: number(2) },
        }
        attest<[ConstantAttributes<typeof agree>], ['litter']>()
        attest<[ConstantAttributes<typeof differ>], [never]>()
    })

    it('on a boolean that every variant states, which decides', () => {
        const agree = {
            DOG: { kind: string('DOG'), vaccinated: boolean(true) },
            CAT: { kind: string('CAT'), vaccinated: boolean(true) },
        }
        attest<[ConstantAttributes<typeof agree>], ['vaccinated']>()
    })
})

describe('the type a codec reads as', () => {
    it('is the type its decode returns, and an attribute member names no other type', () => {
        type Named = AttributeCodec<string, S> & {
            readonly attribute: AttributeCodec<number, N>
        }
        attest<[Decoded<Named>], [string]>()
        attest<[AttributeOf<Named>], [S]>()
    })
})
