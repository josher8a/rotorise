/**
 * Disjointness over terms: `Calculus.Closed.disjoint` on this side of the bridge.
 *
 * The rule each test names is the one the model proves. `true` says that no value and no
 * attribute is shared. `false` states nothing: the test is sound, not complete. So a pair that
 * shares a value is pinned at `false`, and a pair that the test cannot read is pinned at `false`
 * too, with the reason.
 */
import { describe, expect, it } from 'vitest'
import type { AnyCodec } from '../../codec'
import {
    array,
    boolean,
    decimal,
    held,
    list,
    never,
    nullValue,
    number,
    object,
    opaque,
    optional,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    union,
} from '../../codec'
import { failed } from '../../result'
import { callerApart, disjoint, viewsDisjoint } from '../../scoped'
import type { RefSlot, Term } from '../../term'
import { arbitraryOf, rngFrom } from '../../testing'

const termOf = (codec: { readonly def: Term }): Term => codec.def

/** The test in both orders: the answer of a sound test does not read the order. */
const apart = (x: Term, y: Term): boolean => {
    const one = disjoint(x, y)
    expect(disjoint(y, x)).toBe(one)
    return one
}

describe('two terms are disjoint exactly where no value that one carries is carried by the other', () => {
    /**
     * The pool holds the terms that the test decides exactly: no refinement, adapter or recursion,
     * which the test declines by design. A sound test never calls two terms apart that share a
     * value, and an exact test never calls two terms together that share none. A draw of each side
     * is the witness of a shared value, so the verdict must be the absence of a witness.
     */
    it('reads the verdict of a pair as the absence of a shared value, in both orders', () => {
        const pool: AnyCodec[] = [
            string,
            string('a'),
            string('b'),
            string('a', 'b'),
            boolean,

            never,
            nullValue,
            object({}),
            object({ k: string }),
            object({ k: string('a') }),
            object({ k: string('b') }),
            object({ k: optional(string('a')) }),
            object({ k: string('a'), j: string }),
            array(string),
            array(string('a')),
            set(string('a')),
            set(string('b')),
            union([string('a'), boolean]),
            list(string),
            list(boolean),
            list(string, boolean),
            list(string('a'), boolean),
            list(string, spread(string)),
            list(string, string, spread(string)),
            list(string('a'), spread(string)),
            list(spread(string), boolean),
            list(spread(boolean)),
        ] as never
        const stat = { apart: 0, together: 0 }
        for (const a of pool)
            for (const b of pool) {
                const draws = (c: AnyCodec): unknown[] =>
                    c.def.kind === 'never'
                        ? []
                        : Array.from({ length: 30 }, (_, i) =>
                              arbitraryOf(c, rngFrom(i), 3),
                          )
                const shared = [
                    [a, b],
                    [b, a],
                ].some(([from, into]) =>
                    draws(from as AnyCodec).some(
                        (v) => !failed((into as AnyCodec).encode(v as never)),
                    ),
                )
                expect([a.def, b.def, disjoint(a.def, b.def)]).toEqual([
                    a.def,
                    b.def,
                    !shared,
                ])
                expect(disjoint(b.def, a.def)).toBe(!shared)
                stat[shared ? 'together' : 'apart']++
            }
        expect(Math.min(stat.apart, stat.together)).toBeGreaterThan(20)
    })
})

describe('an adapter is disjoint from the bottom alone, and the views read it', () => {
    /**
     * `string` and `decimal` admit the same text and store it at `S` and at `N`, so a value they
     * share is stored two ways. The caller views share the text, so the certificate refuses.
     */
    it('refuses string beside decimal, and a set of string beside a set of decimal', () => {
        for (const [x, y] of [
            [string, decimal],
            [string('1'), decimal],
            [string, decimal('1')],
            [set(string), set(decimal)],
        ] as const) {
            expect(apart(termOf(x), termOf(y))).toBe(false)
            expect(viewsDisjoint(termOf(x), termOf(y))).toBe(false)
            expect(viewsDisjoint(termOf(y), termOf(x))).toBe(false)
        }
    })

    /**
     * `number` and `decimal` write different value kinds and read the same member `N`. The caller
     * views are disjoint and the stored views are not, so the certificate refuses.
     */
    it('refuses the number family beside the decimal family, because both read N', () => {
        for (const [x, y] of [
            [number, decimal],
            [set(number), set(decimal)],
        ] as const) {
            expect(viewsDisjoint(termOf(x), termOf(y))).toBe(false)
            expect(viewsDisjoint(termOf(y), termOf(x))).toBe(false)
        }
    })

    /**
     * `number(1)` and `number(2)` write the values `1` and `2`, so a narrowing by the values separates
     * two numeric tags. The caller view reads the literal, as the caller view of `decimal('1')` does.
     */
    it('certifies two number literals apart at the caller view, because each writes one value', () => {
        expect(callerApart(termOf(number(1)), termOf(number(2)))).toBe(true)
        expect(callerApart(termOf(number(1)), termOf(number(1, 2)))).toBe(false)
        expect(viewsDisjoint(termOf(number(1)), termOf(number(2)))).toBe(true)
    })

    /** `decimal` holds text and stores `N`, and `boolean` shares neither, so the views are apart. */
    it('certifies decimal beside boolean through the views, where the raw terms decline', () => {
        expect(apart(termOf(decimal), termOf(boolean))).toBe(false)
        expect(viewsDisjoint(termOf(decimal), termOf(boolean))).toBe(true)
    })
})

describe('opaque admits every value, so it is disjoint from the bottom alone', () => {
    it('keeps opaque together with an object, a base and the null point', () => {
        expect(apart(termOf(opaque()), termOf(object({ a: string })))).toBe(
            false,
        )
        expect(apart(termOf(opaque()), termOf(string))).toBe(false)
        expect(
            apart(
                { kind: 'union', options: [termOf(string), termOf(nullValue)] },
                termOf(opaque()),
            ),
        ).toBe(false)
    })
})

/**
 * A refinement admits a part of what its inner term admits. So a refinement is disjoint from each
 * partner that its inner term is disjoint from, whatever the predicate is.
 */
describe('a refinement by a closure is disjoint where its inner term is', () => {
    const nonEmpty = refine(string, (s: string): s is string => s.length > 0)

    it('keeps the closure apart from what its inner term keeps apart', () => {
        expect(apart(termOf(nonEmpty), termOf(boolean))).toBe(true)
        expect(apart(termOf(nonEmpty), termOf(array(decimal)))).toBe(true)
    })

    it('declines where the inner term shares a value, because a closure is not data', () => {
        expect(apart(termOf(nonEmpty), termOf(string))).toBe(false)
        expect(apart(termOf(string('A')), termOf(nonEmpty))).toBe(false)
    })

    it('declines a refinement beside an adapter, which the raw test does not read', () => {
        const one = refine(string, (s: string): s is string => s === '1')
        expect(apart(termOf(one), termOf(decimal))).toBe(false)
    })
})

describe('two recursive terms are disjoint where their bodies are', () => {
    const { json, other } = scope({
        json: union([string, array(ref('json'))]),
        other: union([string, array(ref('other'))]),
    })

    it('keeps two recursive terms together where the bodies share a value, and ends', () => {
        expect(apart(json.def as Term, other.def as Term)).toBe(false)
    })

    it('keeps a recursive term apart from a partner that no stage shares', () => {
        expect(apart(json.def as Term, termOf(nullValue))).toBe(true)
    })
})

/**
 * Each child of a container is an entry of the graph, so a walk pairs two entries at each
 * container and the table of pairs ends every cycle. A nest of lists is apart at any depth, and a
 * cycle beside a cycle of another phase is apart: the walk no longer spends its fuel on a child in
 * place.
 */
describe('two terms are disjoint where they part at any depth below containers', () => {
    const nest = (depth: number, inner: AnyCodec): AnyCodec =>
        depth === 0 ? inner : nest(depth - 1, list(inner))

    it('keeps two nests of lists apart where the innermost literals part, at every depth', () => {
        for (const depth of [3, 6, 10]) {
            const a = nest(depth, string('a'))
            const b = nest(depth, string('b'))
            expect(apart(termOf(a), termOf(b))).toBe(true)
            expect(viewsDisjoint(termOf(a), termOf(b))).toBe(true)
        }
    })

    it('keeps a cycle apart from a cycle of another phase, and from a deep nest', () => {
        const twice = (inner: AnyCodec): AnyCodec => list(list(inner))
        const { evenA } = scope({
            evenA: union([string('a'), twice(ref('evenA'))]),
        })
        const { oddB } = scope({
            evenB: union([string('b'), twice(ref('evenB'))]),
            oddB: list(ref('evenB')),
        })
        expect(apart(termOf(evenA), termOf(oddB))).toBe(true)
        const { recA } = scope({
            recA: union([string('a'), array(ref('recA'))]),
        })
        expect(apart(termOf(recA), termOf(nest(10, string('b'))))).toBe(true)
    })
})

/**
 * The test reads through a refinement on each side, and a right recursive term is read whole and
 * unfolded. So no right `refine` and no right recursive term hides an option, and the verdict does
 * not read the order of the operands.
 */
describe('the verdict does not read the order of the operands', () => {
    const listOf = (head: AnyCodec): AnyCodec =>
        scope({ self: union([head, object({ k: ref('self') })]) }).self
    const booleans = listOf(boolean)
    const strings = refine(
        listOf(string) as never,
        (_v: unknown): _v is unknown => true,
    ) as unknown as AnyCodec

    it('keeps a literal apart from a right union whose refined options it shares no member with', () => {
        const yb: Term = {
            kind: 'union',
            options: [
                {
                    kind: 'refine',
                    inner: {
                        kind: 'union',
                        options: [
                            termOf(string('a')),
                            { kind: 'prim', base: 'number' },
                        ],
                    },
                    q: { is: () => true, what: 'any' },
                },
                { kind: 'prim', base: 'number' },
            ],
        }
        expect(apart(termOf(string('b')), yb)).toBe(true)
    })

    it('keeps a literal apart from a right recursive term whose stages it shares no member with', () => {
        const toStages: RefSlot = { name: 'Stages' }
        const stages: Term = {
            kind: 'union',
            options: [
                termOf(string('a')),
                {
                    kind: 'object',
                    body: {
                        fields: {
                            k: {
                                kind: 'field',
                                mark: 'req',
                                def: { kind: 'ref', slot: toStages },
                            },
                        },
                    },
                },
            ],
        }
        toStages.bound = { Stages: stages }
        expect(apart(termOf(string('b')), stages)).toBe(true)
    })

    it('keeps two recursive terms apart where a refinement covers the right one', () => {
        expect(apart(termOf(booleans), termOf(strings))).toBe(true)
    })

    /**
     * A wall reaches no cycle, so the adapter holds a refined union that reaches none. The right
     * refinement still hides an option from a split that stops at the top.
     */
    it('certifies a recursive term beside an adapter over a refined union in both orders', () => {
        const adapted = held(
            string as never,
            refine(
                union([string, object({ k: string })]) as never,
                (_v: unknown): _v is unknown => true,
            ) as never,
            {
                encode: (v: never) => v,
                decode: (v: never) => v,
            } as never,
        ) as unknown as AnyCodec
        expect(() => union([booleans, adapted] as never)).not.toThrow()
        expect(() => union([adapted, booleans] as never)).not.toThrow()
    })
})

describe('a list with a spread and a fixed list share the length of the fixed list', () => {
    it('keeps them from being disjoint, because each holds a list of that length', () => {
        expect(
            apart(termOf(list(string, spread(string))), termOf(list(string))),
        ).toBe(false)
        expect(
            apart(termOf(list(spread(string), string)), termOf(list(string))),
        ).toBe(false)
    })

    it('keeps them disjoint where the fixed list is shorter than the declared positions', () => {
        expect(
            apart(
                termOf(list(string, string, spread(string))),
                termOf(list(string)),
            ),
        ).toBe(true)
    })
})
