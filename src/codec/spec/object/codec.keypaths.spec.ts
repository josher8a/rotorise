/**
 * A schema that holds a malformed key path is refused where the schema is read.
 *
 * A key path is a tuple of two names or more, and holds no empty name. A path that fails this
 * names no attribute of an item, so the failure surfaces at the first key that reads the path, far
 * from the line that wrote the path. The check walks every position that a schema entry can hold a
 * path in, each arm of a match included, because an arm that no item has selected yet is still
 * part of the schema.
 */
import { describe, expect, it } from 'vitest'
import { tableEntry } from '../../../Rotorise'

type Pet = {
    petId: string
    kind: 'DOG' | 'CAT'
    ownerId: string
}

const declare = (schema: object): void => {
    ;(tableEntry<Pet>() as (schema: object) => unknown)(schema)
}

const refusal = /is a path of two names or more: the name 1 has no character/

describe('a schema that holds a malformed key path', () => {
    it('refuses the path of a whole spec', () => {
        expect(() => declare({ PK: { at: ['a', ''] } })).toThrow(refusal)
    })

    it('refuses the path of a list of names', () => {
        expect(() => declare({ PK: ['petId', { at: ['a', ''] }] })).toThrow(
            refusal,
        )
    })

    it('refuses the path at the head of a transform tuple', () => {
        expect(() =>
            declare({
                PK: [{ at: ['a', ''], value: (value: unknown) => value }],
            }),
        ).toThrow(refusal)
    })

    it('refuses the discriminator of a match', () => {
        expect(() =>
            declare({
                PK: { discriminator: ['a', ''], spec: { DOG: ['petId'] } },
            }),
        ).toThrow(refusal)
    })

    it('refuses the path in an arm of a match, whether or not an item selects the arm', () => {
        expect(() =>
            declare({
                PK: {
                    discriminator: 'kind',
                    spec: { DOG: ['petId'], CAT: [{ at: ['a', ''] }] },
                },
            }),
        ).toThrow(refusal)
    })

    it('refuses the path in a grouped case of a match', () => {
        expect(() =>
            declare({
                PK: {
                    discriminator: 'kind',
                    cases: [[['DOG', 'CAT'], [{ at: ['a', ''] }]]],
                },
            }),
        ).toThrow(refusal)
    })

    it('refuses an empty name, because a name has a character', () => {
        expect(() => declare({ PK: '' })).toThrow(
            /a name of one character or more/,
        )
    })

    it('reads a dot, a bracket and a position as characters of a name, because a name is a name', () => {
        expect(() =>
            declare({ PK: ['.ownerId', 'ownerId.', 'litter[0]', 'a..b'] }),
        ).not.toThrow()
    })

    it('admits a well formed path in each position', () => {
        expect(() =>
            declare({
                PK: ['petId'],
                SK: {
                    discriminator: 'kind',
                    spec: { DOG: ['ownerId'], CAT: [{ at: ['owner', 'id'] }] },
                },
            }),
        ).not.toThrow()
    })
})
