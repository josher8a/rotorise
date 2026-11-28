/**
 * A key reads a path as a tuple of names.
 *
 * A component record holds a path at `at` as a tuple of two names or more, a discriminator holds one,
 * and a whole spec that reads one path is a record with `at`. One name is an attribute, and an
 * attribute is written as a string, so a tuple of one name is refused. The text of a key from a
 * tuple is the text of the key from the same path joined by `.`.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import { RotoriseError, tableEntry } from '../../../Rotorise'

type Transfer = {
    id: string
    to: { ownerId: string; name: string }
    meta: { kind: 'a'; a: string } | { kind: 'b'; a: string; b: string }
}

describe('a component that reads a path as a tuple', () => {
    it('prints the key of the path joined by a dot, because the two forms read one path', () => {
        const Dotted = tableEntry<Transfer>()({
            PK: ['id'],
            SK: [{ at: 'to.ownerId', tag: 'owner' }],
        })
        const Tupled = tableEntry<Transfer>()({
            PK: ['id'],
            SK: [{ at: ['to', 'ownerId'], tag: 'owner' }],
        })
        const item = { id: 't1', to: { ownerId: 'u1' } } as const
        expect(Tupled.unsafeKey('SK', item)).toBe('owner#u1')
        expect(Tupled.unsafeKey('SK', item)).toBe(Dotted.unsafeKey('SK', item))
        expectTypeOf(Tupled.unsafeKey('SK', item)).toEqualTypeOf<'owner#u1'>()
    })

    it('prints the last name of the path where the record holds no tag', () => {
        const Tupled = tableEntry<Transfer>()({
            PK: [{ at: ['to', 'name'] }],
        })
        expect(Tupled.unsafeKey('PK', { to: { name: 'bea' } })).toBe('NAME#bea')
    })

    it('reads a transform at the tuple, and refuses a path that the entity does not hold', () => {
        const Tupled = tableEntry<Transfer>()({
            PK: [
                {
                    at: ['to', 'name'],
                    value: (name: string) => name.toUpperCase(),
                },
            ],
        })
        expect(Tupled.unsafeKey('PK', { to: { name: 'bea' } })).toBe('NAME#BEA')
        tableEntry<Transfer>()({
            // @ts-expect-error the entity holds no path `to.nonsense`
            PK: [{ at: ['to', 'nonsense'] }],
        })
    })

    it('refuses a tuple of one name in the type and at run time, because a name is written as a string', () => {
        const run = () =>
            tableEntry<Transfer>()({
                // @ts-expect-error a path has two names or more
                PK: [{ at: ['id'] }],
            })
        expect(run).toThrow(RotoriseError)
        expect(run).toThrow(/a path of one name is a name/)
    })

    it('reads a name that holds a dot as one name of the path, because a path is a list of names', () => {
        const Dotted = tableEntry<Transfer>()({
            // @ts-expect-error the type of a key reads the text of a path until the grammar of the dot ends: the entity holds no path `to.ownerId.x`
            PK: [{ at: ['to.ownerId', 'x'] }],
        })
        const key = Dotted.unsafeKey as never as (
            name: string,
            item: object,
        ) => unknown
        expect(key('PK', { 'to.ownerId': { x: 'v' } })).toBe('X#v')
        expect(() => key('PK', { to: { ownerId: { x: 'v' } } })).toThrow(
            /not found/,
        )
    })
})

describe('a whole spec that is a record with a path', () => {
    it('prints the value at the path with no tag, as the path joined by a dot prints it', () => {
        const Whole = tableEntry<Transfer>()({
            PK: ['id'],
            SK: { at: ['to', 'ownerId'] },
        })
        const Dotted = tableEntry<Transfer>()({
            PK: ['id'],
            SK: 'to.ownerId',
        })
        const item = { id: 't1', to: { ownerId: 'u1' } } as const
        expect(Whole.unsafeKey('SK', item)).toBe('u1')
        expect(Whole.unsafeKey('SK', item)).toBe(Dotted.unsafeKey('SK', item))
        expectTypeOf(Whole.unsafeKey('SK', item)).toEqualTypeOf<'u1'>()
    })

    it('refuses a tag, a transform and a default in the type, and at run time', () => {
        const run = () =>
            tableEntry<Transfer>()({
                // @ts-expect-error a whole spec that is a record holds `at` only
                SK: { at: ['to', 'ownerId'], tag: 'owner' },
            })
        expect(run).toThrow(/holds `at` and no other property/)
    })

    it('refuses a path that the entity does not hold, on the record', () => {
        tableEntry<Transfer>()({
            // @ts-expect-error the entity holds no path `to.nonsense`
            SK: { at: ['to', 'nonsense'] },
        })
    })
})

describe('a discriminator that is a path as a tuple', () => {
    it('selects the arm by the value at the path, as the path joined by a dot selects it', () => {
        const Matched = tableEntry<Transfer>()({
            PK: ['id'],
            SK: {
                discriminator: ['meta', 'kind'],
                spec: { a: [{ at: ['meta', 'a'] }], b: ['id'] },
            },
        })
        expect(
            Matched.unsafeKey('SK', { meta: { kind: 'a', a: 'x' } } as const),
        ).toBe('A#x')
        expect(
            Matched.unsafeKey('SK', { id: 'i1', meta: { kind: 'b' } } as const),
        ).toBe('ID#i1')
    })

    it('refuses a discriminator of one name, because a name is written as a string', () => {
        const run = () =>
            tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error a path has two names or more
                SK: { discriminator: ['id'], spec: {} },
            })
        expect(run).toThrow(/a path of one name is a name/)
    })
})
