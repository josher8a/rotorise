/**
 * The type walk over a key spec, and the text of a type error for a key that reads a path as a tuple.
 *
 * The type walk and the runtime walk over a key spec agree: `KeyComponents` is exact in both directions.
 *
 *
 * The text of a type error for a key that reads a path as a tuple.
 */

import { attest } from '@ark/attest'
import { describe, expect, it } from 'vitest'
import type { KeyComponents, MovesTheItem } from '../../../Rotorise'
import { keyComponents, tableEntry } from '../../../Rotorise'

/**
 * What the runtime walk found, for the runtime half of each pairing.
 *
 * The type half is `attest<[KeyComponents<typeof spec>], [...]>()` beside it, exact in both
 * directions. Written per test rather than in a helper: `attest` reads its own source position, so
 * a type-only assertion inside one would compare the helper's *generic* types once and say nothing
 * about any particular spec.
 *
 * Exactness matters in both directions here. The type learning *less* than the function is the
 * dangerous one — a key rebuilt from a value nobody was asked for is how an index comes to disagree
 * with the item. The type learning *more* is the direction this file's prose calls safe, and it is
 * nearly right: an unused component only costs the caller a value that is ignored. But
 * {@link MovesTheItem} reads this same walk to decide which changes rewrite the item's address, so a
 * component over-reported there refuses a legal update at compile time.
 *
 * The asymmetry the prose describes is untouched: it is about the walk *narrowed* by `given`
 * returning a subset, and nothing here passes `given`.
 */
const found = (spec: unknown): readonly string[] =>
    keyComponents(spec)
        .map((path) => path.join('.'))
        .sort()

type Transfer = {
    id: string
    to: { ownerId: string; name: string }
    meta: { kind: 'a'; a: string } | { kind: 'b'; a: string; b: string }
}

describe('the type walk and the runtime walk agree', () => {
    it('on a bare attribute name', () => {
        const spec = 'petId'
        attest<[KeyComponents<typeof spec>], ['petId']>()
        expect(found(spec)).toEqual(['petId'])
    })

    it('on a list of names', () => {
        const spec = ['TAG', 'ownerId', 'petId'] as const
        attest<[KeyComponents<typeof spec>], ['TAG' | 'ownerId' | 'petId']>()
        expect(found(spec)).toEqual(['TAG', 'ownerId', 'petId'].sort())
    })

    it('on a list carrying a transform tuple, whose head is the attribute', () => {
        const spec = [
            'TAG',
            { at: 'createdAt', value: (d: string) => d.slice(0, 10) },
        ] as const
        attest<[KeyComponents<typeof spec>], ['TAG' | 'createdAt']>()
        expect(found(spec)).toEqual(['TAG', 'createdAt'].sort())
    })

    it('on a three-tuple, where the third slot is a default and not a component', () => {
        const spec = [
            {
                at: 'status',
                value: (s: string) => s.toUpperCase(),
                default: 'DRAFT',
            },
        ] as const
        attest<[KeyComponents<typeof spec>], ['status']>()
        expect(found(spec)).toEqual(['status'])
    })

    it('on a discriminated spec, counting the discriminant itself', () => {
        const spec = {
            discriminator: 'type',
            spec: { CARD: ['vendorId'], PICKUP: ['storeId'] },
        } as const
        attest<
            [KeyComponents<typeof spec>],
            ['type' | 'vendorId' | 'storeId']
        >()
        expect(found(spec)).toEqual(['type', 'vendorId', 'storeId'].sort())
    })

    it('on a discriminated spec with a null variant, which contributes nothing', () => {
        const spec = {
            discriminator: 'type',
            spec: { CARD: ['vendorId'], PICKUP: null },
        } as const
        attest<[KeyComponents<typeof spec>], ['type' | 'vendorId']>()
        expect(found(spec)).toEqual(['type', 'vendorId'].sort())
    })

    it('on a discriminated spec nesting a transform tuple', () => {
        const spec = {
            discriminator: 'kind',
            spec: {
                EMAIL: [{ at: 'email', value: (e: string) => e.toLowerCase() }],
                PHONE: ['phone'],
            },
        } as const
        attest<[KeyComponents<typeof spec>], ['kind' | 'email' | 'phone']>()
        expect(found(spec)).toEqual(['kind', 'email', 'phone'].sort())
    })
})

describe('a bare name with a dot', () => {
    it('is refused where the entity holds no attribute of that name, and the message gives the tuple form', () => {
        attest(() =>
            tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error `to.ownerId` is a path, and a path is a tuple
                SK: ['to.ownerId'],
            }),
        ).type.errors.snap(
            "Type '\"to.ownerId\"' is not assignable to type '\"to.ownerId\" & ErrorMessage<\"'to.ownerId' is no attribute of the entity. A path is a tuple: { at: ['to', 'ownerId'] }\">'.Type 'string' is not assignable to type 'ErrorMessage<\"'to.ownerId' is no attribute of the entity. A path is a tuple: { at: ['to', 'ownerId'] }\">'.",
        )
    })
})

describe('a name that holds the separator of the types', () => {
    it('is refused in the type, because two paths would give one text', () => {
        attest(() =>
            tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error the types join the names of a path by U+001F, so a name holds none
                SK: [{ at: ['to', 'owner\u001FId'] }],
            }),
        ).type.errors.snap(
            'Type \'{ at: ["to", "owner\\u001FId"]; }\' is not assignable to type \'{ readonly at: readonly ["to", "owner\\u001FId"]; } & SepName\'.Property \'[errorMessage]\' is missing in type \'{ at: ["to", "owner\\u001FId"]; }\' but required in type \'SepName\'.',
        )
    })
})
