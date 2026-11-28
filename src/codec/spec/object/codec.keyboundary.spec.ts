/**
 * The boundary of a derived key.
 *
 * A key is the segments of its components, joined by the separator. A component prints one or two
 * segments: a name and a value, a tag and a value, or a value alone, where a transform gives an
 * object with no tag. `enforceBoundary` appends one empty segment, so a trailing separator, where
 * the print stops before the last component. A prefix match on a partial key then selects the items
 * that agree on the components, and no item whose component only begins with the same characters.
 */
import { describe, expect, it } from 'vitest'
import { tableEntry } from '../../../Rotorise'

type Row = { a: string; b: string }

describe('a key with enforceBoundary', () => {
    const Mixed = tableEntry<Row>()({
        K: [{ at: 'a', tag: false, value: (x: string) => x }, 'b'],
        L: [{ at: 'a', tag: false, value: (x: string) => x }],
        M: [{ at: 'a', tag: 'T', value: (x: string) => x }, 'b'],
        N: ['a', 'b'],
    })
    const row = { a: '1', b: '2' }

    it('has no trailing separator on a full key with a tagless transform', () => {
        expect(Mixed.unsafeKey('K', row, { enforceBoundary: true })).toBe(
            '1#B#2',
        )
        expect(
            Mixed.unsafeKey('L', { a: '1' }, { enforceBoundary: true }),
        ).toBe('1')
    })

    it('ends a partial key with the tag of the next component and the separator, where the first component has a tagless transform', () => {
        expect(
            Mixed.unsafeKey(
                'K',
                { a: '1' },
                { allowPartial: true, enforceBoundary: true },
            ),
        ).toBe('1#B#')
        expect(
            Mixed.unsafeKey('K', row, { depth: 1, enforceBoundary: true }),
        ).toBe('1#B#')
    })

    it('prints the tag of the next component after the cut of a spec with no tagless transform, and leaves the full key as it was', () => {
        expect(Mixed.unsafeKey('M', row, { enforceBoundary: true })).toBe(
            'T#1#B#2',
        )
        expect(Mixed.unsafeKey('N', row, { enforceBoundary: true })).toBe(
            'A#1#B#2',
        )
        expect(
            Mixed.unsafeKey('N', row, { depth: 1, enforceBoundary: true }),
        ).toBe('A#1#B#')
    })

    it('adds nothing where the option is absent', () => {
        expect(Mixed.unsafeKey('K', row)).toBe('1#B#2')
        expect(Mixed.unsafeKey('K', row, { depth: 1 })).toBe('1')
    })
    it('reads the same option in the type of the key', () => {
        const as = { a: '1', b: '2' } as const
        const full: 'A#1#B#2' = Mixed.unsafeKey('N', as, {
            enforceBoundary: true,
        })
        const cut: 'A#1#B#' = Mixed.unsafeKey('N', as, {
            depth: 1,
            enforceBoundary: true,
        })
        const plain: 'A#1' = Mixed.unsafeKey('N', as, { depth: 1 })
        const partial: 'A#1#B#' | 'A#1#B#2' = Mixed.unsafeKey('N', as, {
            allowPartial: true,
            enforceBoundary: true,
        })
        // a key that stops before the last component ends with the separator, and a full key does not
        // @ts-expect-error the key stops before the last component, so the separator ends it
        const wrong: 'A#1' = Mixed.unsafeKey('N', as, {
            depth: 1,
            enforceBoundary: true,
        })
        expect([full, cut, plain, partial, typeof wrong]).toEqual([
            'A#1#B#2',
            'A#1#B#',
            'A#1',
            'A#1#B#2',
            'string',
        ])
    })
})

describe('a key of a path component with enforceBoundary', () => {
    type Nested = { a: { x: string }; b: string }
    const Paths = tableEntry<Nested>()({ P: [{ at: ['a', 'x'] }, 'b'] })
    const as = { a: { x: '1' }, b: '2' } as const

    it('ends a full key with no separator, and a cut key with the separator, in the type and at run time', () => {
        const full: 'X#1#B#2' = Paths.unsafeKey('P', as, {
            enforceBoundary: true,
        })
        const cut: 'X#1#B#' = Paths.unsafeKey('P', as, {
            depth: 1,
            enforceBoundary: true,
        })
        expect([full, cut]).toEqual(['X#1#B#2', 'X#1#B#'])
    })
})
