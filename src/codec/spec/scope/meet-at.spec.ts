/**
 * `meet` at a place.
 *
 * A located codec is a codec at a place of a root. Its meet with a pattern is the restriction of the
 * root to the items whose value at the place lies in the pattern: the codec there meets the pattern,
 * and the location keeps its root, its path and its guard. The meet commutes, so the located factor
 * can stand at any position. `preconditions` states the pattern at the place.
 */
import { describe, expect, it } from 'vitest'
import {
    at,
    CodecError,
    decimal,
    exclude,
    extract,
    item,
    list,
    meet,
    narrow,
    number,
    object,
    optional,
    path,
    preconditions,
    string,
    union,
} from '../../codec'

const Doc = item(object({ x: string, n: number, l: list(string) }))

const Tagged = item(
    object({
        u: union([
            object({ k: string('A'), y: object({ t: string }) }),
            object({ k: string('B'), y: number }),
        ]),
    }),
)

describe('a meet at a place', () => {
    it('a meet with a located factor keeps the place, and restricts the codec there', () => {
        const restricted = meet(at(Doc, ['x']), string('a'))
        expect(path(restricted)).toBe('x')
        expect(restricted.encode('a')).not.toBeInstanceOf(CodecError)
        // @ts-expect-error the restriction holds `'a'` at the place
        expect(restricted.encode('b')).toBeInstanceOf(CodecError)
    })

    it('the located factor stands at any position, because the meet commutes', () => {
        const first = meet(at(Doc, ['x']), string('a'))
        const second = meet(string('a'), at(Doc, ['x']))
        expect(path(second)).toBe(path(first))
        expect(preconditions(second)).toEqual(preconditions(first))
    })

    it('the guard of a restriction states the pattern at the place', () => {
        expect(preconditions(meet(at(Doc, ['x']), string('a')))).toEqual([
            { segments: ['x'], in: [{ S: 'a' }] },
        ])
    })

    it('a restriction after a narrowing keeps the guard of the narrowing, and adds its own', () => {
        const kept = narrow(at(Tagged, ['u']), object({ k: string('A') }))
        const restricted = meet(at(kept, ['y']), object({ t: string('p') }))
        expect(path(restricted)).toBe('u.y')
        expect(preconditions(restricted)).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'A' }] },
            // the clause at `u` reads `y` as a map before it reads `t`
            { segments: ['u', 'y'], type: 'M' },
            { segments: ['u', 'y', 't'], in: [{ S: 'p' }] },
        ])
    })

    it('the type of a restriction reads the restricted codec at the place', () => {
        const restricted = meet(
            at(narrow(at(Tagged, ['u']), object({ k: string('A') })), ['y']),
            object({ t: string('p') }),
        )
        const t = at(restricted, ['t'])
        expect(t.encode('p')).not.toBeInstanceOf(CodecError)
        // @ts-expect-error the restriction holds `'p'` at `t`
        expect(t.encode('q')).toBeInstanceOf(CodecError)
    })

    it('two located factors refuse, because one location holds the guards of one root', () => {
        expect(() => meet(at(Doc, ['x']), at(Doc, ['x']) as never)).toThrow(
            /two factors are located/,
        )
    })

    it('a restriction refuses its guard where the codec at the place and the pattern read one stored value as two values', () => {
        // `number(1)` writes `1` and `decimal('1')` writes `'1'`, and each stores `N "1"`
        const Numeric = item(object({ v: union([number(1), number(2)]) }))
        const restricted = meet(at(Numeric, ['v']), decimal('1') as never)
        expect(preconditions(restricted)).toBeInstanceOf(CodecError)
    })

    it('a restriction at the root that does not require a key refuses its guard, because each condition holds only where the attribute exists', () => {
        // the root of an object codec that is no item: the clause stands at the place itself
        const Plain = object({ x: string, nick: optional(string) })
        const restricted = meet(
            at(Plain, []),
            object({ x: string('a'), nick: optional(string) }),
        )
        expect(String(preconditions(restricted))).toMatch(
            /'nick' gives no exact precondition: the clause does not require the key/,
        )
    })

    it('a restriction at an element of a list refuses its guard, because a clause names keys only', () => {
        const restricted = meet(at(Doc, ['l', 0]), string('a'))
        expect(preconditions(restricted)).toEqual(
            expect.objectContaining({
                reason: expect.stringMatching(/an element of a list/),
            }),
        )
    })

    it('a selection of a bare codec has no place, so its meet with another selection is the meet of the codecs', () => {
        const A = object({ k: string('A'), x: string })
        const B = object({ k: string('B'), x: string })
        const AB = union([A, B])
        const met = meet(
            extract(AB, object({ k: string('A') })),
            exclude(AB, object({ k: string('B') })),
        )
        expect(met.encode({ k: 'A', x: 'x' })).not.toBeInstanceOf(CodecError)
        // a codec with no place reads the empty path of its own root
        expect(path(met)).toBe('')
    })
})
