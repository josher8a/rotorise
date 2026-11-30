/**
 * **The lattice laws of `meet`**, over a grounded pool of codecs.
 *
 * The pool holds unions of tagged objects and patterns that name literals, built through the public
 * constructors. Each law compares two routes to one codec: the terms are equal, or both routes
 * refuse. A pair that both routes refuse proves nothing, so each law counts the pairs where a codec
 * came back and requires at least one.
 *
 * The laws that hold with `meet` are the meet laws (commute, associate, idempotent, covariant, bottom
 * is the disjoint pair, path), and the laws of `extract` and `exclude` that read the lattice (the meet
 * of two patterns, commute, idempotent, the exclusions of two patterns against the exclusion of their union, which is an inequality, and the order of fit). `extract` is
 * total: a pattern that no member fits gives `never`, and `extract` of `never` is `never`. So no law
 * skips a pair.
 */
import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import { codecOfTerm } from '../../capabilities'
import type { AnyCodec } from '../../codec'
import {
    array,
    at,
    boolean,
    decimal,
    discriminatedUnion,
    encodeAny,
    exclude,
    extract,
    fill,
    held,
    legacy,
    list,
    meet,
    never,
    nullable,
    number,
    object,
    optional,
    ref,
    refine,
    set,
    spread,
    string,
    undefinable,
    union,
} from '../../codec'
import { failed } from '../../result'
import { disjoint } from '../../scoped'
import { fits } from '../../separation'
import type { Term } from '../../term'
import { sameTerm } from '../../term'
import { arbitraryOf, rngFrom, structuralEquals } from '../../testing'

/**
 * The erased forms of the operators. The constructors return precise codecs and refuse a pair at the
 * type; a pool holds codecs of one erased type, so the law reads the run time that a cast or a
 * JavaScript caller reaches.
 */
const meetOf: (a: AnyCodec, b: AnyCodec) => AnyCodec = meet
const extractOf: (t: AnyCodec, p: AnyCodec) => AnyCodec = extract
/** `exclude` takes an erased codec and an erased pattern, and gives an erased codec. */
const excludeOf = (t: AnyCodec, p: AnyCodec): AnyCodec => exclude(t, p)
const atOf: (c: AnyCodec, path: readonly string[]) => AnyCodec = at
/** `union` of an erased list of options, where a pool member is one option. */
const unionOf: (options: readonly AnyCodec[]) => AnyCodec = union

type Outcome = { readonly kind: 'codec'; readonly codec: AnyCodec } | 'refused'

const run = (f: () => AnyCodec): Outcome => {
    try {
        return { kind: 'codec', codec: f() }
    } catch {
        return 'refused'
    }
}

const same = (x: Outcome, y: Outcome): boolean =>
    x === 'refused' || y === 'refused'
        ? x === y
        : sameTerm(x.codec.def as Term, y.codec.def as Term)

const then = (o: Outcome, f: (c: AnyCodec) => AnyCodec): Outcome =>
    o === 'refused' ? o : run(() => f(o.codec))

/** The options of a codec: a union gives its options, `never` gives none, and any other term is one option. */
const optionsOfCodec = (c: AnyCodec): readonly Term[] =>
    c.def.kind === 'union'
        ? c.def.options
        : c.def.kind === 'never'
          ? []
          : [c.def]

const isNever = (o: Outcome): boolean =>
    o !== 'refused' && (o.codec.def as Term).kind === 'never'

/** The names that an object pattern declares. */
const namesOf = (c: AnyCodec): readonly string[] =>
    c.def.kind === 'object' ? Object.keys(c.def.body.fields) : []

/** The two extracts in a row. */
const twiceOf = (t: AnyCodec, first: AnyCodec, second: AnyCodec): Outcome =>
    then(
        run(() => extractOf(t, first)),
        (e) => extractOf(e, second),
    )

/** The open reading of an object, which `meet` takes: an undeclared name may hold any value. */
const open = (t: Term): Term =>
    t.kind === 'object'
        ? {
              kind: 'object',
              body: { fields: t.body.fields, rest: { kind: 'opaq' } },
          }
        : t

const TAGGED: readonly AnyCodec[] = [
    union([
        object({ kind: string('a'), x: string }),
        object({ kind: string('b'), y: boolean }),
    ]),
    union([
        object({ kind: string('a'), n: string('p', 'q') }),
        object({ kind: string('b'), n: string('q') }),
        object({ kind: string('c') }),
    ]),
]

const PATTERNS: readonly AnyCodec[] = [
    object({ kind: string('a') }),
    object({ kind: string('b') }),
    object({ kind: string('a', 'b') }),
    object({ x: string }),
    object({ y: boolean }),
    object({ n: string('q') }),
    object({ n: string('p') }),
    object({ n: string('p', 'q') }),
]

/** The leaves that two meets compare: the bases, a literal set, and a literal inside it. */
const LEAVES: readonly AnyCodec[] = [
    string,
    boolean,
    string('a', 'b'),
    string('a'),
    string('b'),
    string('b', 'c'),
]

/** The kinds that the older pool lacks: dissections, an open block of key entries, an adapter, and unions in unions. */
const adapterOne = {
    encode: (v: 'b') => v,
    decode: (_: string) => 'b' as const,
}
const adapterTwo = {
    encode: (v: 'b') => v,
    decode: (_: string) => 'b' as const,
}
const isB = (value: string): value is string => value === 'b'
const notZ = (value: string): value is string => value !== 'z'
const heldAB1 = held(string('a', 'b'), string('b'), adapterOne)
const heldBC1 = held(string('b', 'c'), string('b'), adapterOne)
const heldAB2 = held(string('a', 'b'), string('b'), adapterTwo)
const heldRefinedZ = held(string('a', 'b'), refine(string, notZ), {
    encode: (_: string) => 'b' as const,
    decode: (v: 'a' | 'b'): string => v,
})
const heldRefinedB = held(string('b', 'c'), refine(string, isB), {
    encode: (_: string) => 'b' as const,
    decode: (v: 'b' | 'c'): string => v,
})
const EXTRA: readonly AnyCodec[] = [
    discriminatedUnion('kind', [
        object({ kind: string('a'), x: string }),
        object({ kind: string('b'), y: boolean }),
    ]),
    discriminatedUnion('kind', [
        object({ kind: string('a'), n: string('p', 'q') }),
        object({ kind: string('b'), n: string('q') }),
        object({ kind: string('c') }),
    ]),
    discriminatedUnion('kind', [
        object({ kind: string('a') }),
        object({ kind: string('b'), x: optional(string) }),
    ]),
    discriminatedUnion(
        ['kind', 'sub'],
        [
            object({ kind: string('a'), sub: string('x'), v: string }),
            object({ kind: string('a'), sub: string('y'), v: boolean }),
            object({ kind: string('b'), sub: string('x') }),
        ],
    ),
    object({ k: string }, [string, optional(string)]),
    object({ k: string }, [string, optional(object({ s: string('p') }))]),
    object({ k: string('a') }, [string, optional(number)]),
    object({ k: optional(string) }, [string, optional(string)]),
    object({ k: string, n: optional(string) }, [string, optional(boolean)]),
    heldAB1,
    heldBC1,
    heldAB2,
    heldRefinedZ,
    heldRefinedB,
    legacy({ current: string, older: decimal }),
    object({ k: heldAB1 }),
    unionOf([heldAB1, number]),
    unionOf([object({ k: string('a') }), object({ k: string('b') })]),
    unionOf([unionOf([string('a'), string('b')]), number]),
]

const pairs = <X>(xs: readonly X[]): readonly (readonly [X, X])[] =>
    xs.flatMap((x) => xs.map((y) => [x, y] as const))

const triples = <X>(xs: readonly X[]): readonly (readonly [X, X, X])[] =>
    pairs(xs).flatMap(([a, b]) => xs.map((c) => [a, b, c] as const))

describe('the meet is a lattice operation over the pool', () => {
    /** `meet(A, B)` and `meet(B, A)` hold the same values, so the terms are one term. */
    it('commutes', () => {
        let compared = 0
        for (const [a, b] of pairs(PATTERNS)) {
            const left = run(() => meetOf(a, b))
            const right = run(() => meetOf(b, a))
            expect(same(left, right)).toBe(true)
            if (left !== 'refused') compared++
        }
        for (const [a, b] of pairs(LEAVES)) {
            expect(
                same(
                    run(() => meetOf(a, b)),
                    run(() => meetOf(b, a)),
                ),
            ).toBe(true)
        }
        expect(compared).toBeGreaterThan(0)
    })

    it('associates', () => {
        let compared = 0
        for (const [a, b, c] of triples([...PATTERNS, ...LEAVES])) {
            const left = then(
                run(() => meetOf(a, b)),
                (ab) => meetOf(ab, c),
            )
            const right = then(
                run(() => meetOf(b, c)),
                (bc) => meetOf(a, bc),
            )
            expect(same(left, right)).toBe(true)
            if (left !== 'refused') compared++
        }
        expect(compared).toBeGreaterThan(0)
    })

    it('is idempotent: a codec meets itself at itself', () => {
        let compared = 0
        for (const a of [...PATTERNS, ...LEAVES, ...TAGGED]) {
            const one = run(() => meetOf(a, a))
            expect(same(one, { kind: 'codec', codec: a })).toBe(true)
            compared++
        }
        expect(compared).toBeGreaterThan(0)
    })

    /**
     * A union of one option holds the values of that option, so the meet reads the union as the
     * option. A factor that lies below the other is the meet as written, so the terms compare with
     * each union of one option replaced by its option.
     */
    it('reads a union of one option as the option', () => {
        const bare = (t: Term): Term =>
            t.kind === 'union' && t.options.length === 1 && t.options[0]
                ? bare(t.options[0])
                : t
        let compared = 0
        for (const [a, b] of pairs([...PATTERNS, ...LEAVES, ...TAGGED])) {
            const left = run(() => meetOf(union([a]), b))
            const right = run(() => meetOf(a, b))
            expect(
                left === 'refused' || right === 'refused'
                    ? left === right
                    : sameTerm(bare(left.codec.def), bare(right.codec.def)),
            ).toBe(true)
            if (left !== 'refused') compared++
        }
        expect(compared).toBeGreaterThan(0)
    })

    /** The meet of two patterns keeps the options that each pattern keeps: extract twice is extract once. */
    it('makes extract by two patterns the extract by their meet', () => {
        let compared = 0
        for (const t of TAGGED) {
            for (const [a, b] of pairs(PATTERNS)) {
                const twice = twiceOf(t, a, b)
                const once = then(
                    run(() => meetOf(a, b)),
                    (m) => extractOf(t, m),
                )
                expect(same(twice, once)).toBe(true)
                if (twice !== 'refused') compared++
            }
        }
        expect(compared).toBeGreaterThan(0)
    })

    /** The same law on two patterns that name no common key, where the meet is the union of names. */
    it('makes extract by two patterns on distinct keys the extract by their meet', () => {
        let compared = 0
        for (const t of TAGGED) {
            for (const [a, b] of pairs(PATTERNS)) {
                if (namesOf(a).some((k) => namesOf(b).includes(k))) continue
                const twice = twiceOf(t, a, b)
                const once = then(
                    run(() => meetOf(a, b)),
                    (m) => extractOf(t, m),
                )
                expect(same(twice, once)).toBe(true)
                if (twice !== 'refused') compared++
            }
        }
        expect(compared).toBeGreaterThan(0)
    })

    it('makes extract by two patterns commute', () => {
        let compared = 0
        for (const t of TAGGED) {
            for (const [a, b] of pairs(PATTERNS)) {
                const left = twiceOf(t, a, b)
                const right = twiceOf(t, b, a)
                expect(same(left, right)).toBe(true)
                if (left !== 'refused') compared++
            }
        }
        expect(compared).toBeGreaterThan(0)
    })

    it('makes extract by one pattern idempotent', () => {
        let compared = 0
        for (const t of TAGGED) {
            for (const a of PATTERNS) {
                const once = run(() => extractOf(t, a))
                const twice = twiceOf(t, a, a)
                expect(same(twice, once)).toBe(true)
                if (twice !== 'refused') compared++
            }
        }
        expect(compared).toBeGreaterThan(0)
    })

    /**
     * **`exclude` keeps whole options, as `Exclude<T, U>` does**, so an option that a pattern
     * covers in part stays whole. Two exclusions hold each option that the exclusion by the union
     * of the patterns holds. An option that only the two patterns together cover is the one
     * difference: neither pattern fits the option, and the union fits it.
     */
    it('holds by two exclusions each option that the exclusion by their union holds, and only an option that neither pattern fits and the union fits besides', () => {
        let compared = 0
        for (const t of TAGGED) {
            for (const [a, b] of pairs(PATTERNS)) {
                const twice = then(
                    run(() => excludeOf(t, a)),
                    (x) => excludeOf(x, b),
                )
                const once = then(
                    run(() => union([a, b])),
                    (p) => excludeOf(t, p),
                )
                if (twice === 'refused' || once === 'refused') {
                    expect(twice).toBe(once)
                    continue
                }
                const both = union([a, b]).def
                const kept = optionsOfCodec(once.codec)
                for (const option of optionsOfCodec(twice.codec)) {
                    if (kept.some((one) => sameTerm(one, option))) continue
                    expect(fits(option, a.def)).toBe(false)
                    expect(fits(option, b.def)).toBe(false)
                    expect(fits(option, both)).toBe(true)
                }
                for (const option of kept) {
                    expect(
                        optionsOfCodec(twice.codec).some((one) =>
                            sameTerm(one, option),
                        ),
                    ).toBe(true)
                }
                compared++
            }
        }
        expect(compared).toBeGreaterThan(0)
    })

    /**
     * The strict case. The option `{ kind: 'a', n: 'p' | 'q' }` fits neither `{ n: 'q' }` nor
     * `{ n: 'p' }`, and fits their union. Each exclusion alone keeps the option whole, and the
     * exclusion by the union drops it.
     */
    it('keeps an option that two patterns cover only together, in two exclusions, and drops the option in one exclusion by their union', () => {
        const t = TAGGED[1] as AnyCodec
        const q = object({ n: string('q') })
        const p = object({ n: string('p') })
        const twice = excludeOf(excludeOf(t, q), p)
        const once = excludeOf(t, union([q, p]))
        const whole = object({ kind: string('a'), n: string('p', 'q') }).def
        expect(optionsOfCodec(twice).some((one) => sameTerm(one, whole))).toBe(
            true,
        )
        expect(optionsOfCodec(once).some((one) => sameTerm(one, whole))).toBe(
            false,
        )
    })
})

describe('the meet orders the options by fit', () => {
    /** An option that `extract` keeps is the option that meets the pattern at itself, and no other. */
    it('keeps exactly the options that meet the pattern at themselves', () => {
        let compared = 0
        for (const t of TAGGED) {
            const options = (t.def as Extract<Term, { kind: 'union' }>).options
            for (const p of PATTERNS) {
                const kept = run(() => extractOf(t, p))
                if (kept === 'refused') continue
                const keptOptions = isNever(kept)
                    ? []
                    : (kept as { codec: AnyCodec }).codec.def.kind === 'union'
                      ? (
                            (kept as { codec: AnyCodec }).codec.def as Extract<
                                Term,
                                { kind: 'union' }
                            >
                        ).options
                      : [(kept as { codec: AnyCodec }).codec.def as Term]
                for (const option of options) {
                    const isKept = keptOptions.some((one) =>
                        sameTerm(one, option),
                    )
                    const meetsAtItself = same(
                        run(() => meetOf(codecOfTerm(option), p)),
                        { kind: 'codec', codec: codecOfTerm(option) },
                    )
                    expect(isKept).toBe(meetsAtItself)
                    compared++
                }
            }
        }
        expect(compared).toBeGreaterThan(0)
    })
})

describe('the meet commutes with the covariant formers', () => {
    const forms: readonly (readonly [string, (c: AnyCodec) => AnyCodec])[] = [
        ['an object field', (c) => object({ k: c })],
        ['an optional field', (c) => object({ k: optional(c) })],
        ['an array', (c) => array(c)],
        ['a list of one position', (c) => list(c)],
    ]

    for (const [name, wrap] of forms) {
        it(`meets ${name} where the element meets`, () => {
            let compared = 0
            for (const [x, y] of pairs(LEAVES)) {
                const outer = run(() => meetOf(wrap(x), wrap(y)))
                const inner = then(
                    run(() => meetOf(x, y)),
                    wrap,
                )
                // an element at `never` makes a slot at `never`, which the constructor refuses,
                // and a meet at `never` of the wrapped codecs is the same bottom
                if (inner === 'refused') {
                    expect(isNever(outer) || outer === 'refused').toBe(true)
                    continue
                }
                expect(same(outer, inner)).toBe(true)
                compared++
            }
            expect(compared).toBeGreaterThan(0)
        })
    }
})

describe('the meet of two codecs that share no value', () => {
    /** A pair that no value fits is the bottom, and `never` is the bottom, as the owner rules. */
    it('is never exactly where the two codecs are disjoint', () => {
        let compared = 0
        for (const [a, b] of pairs(PATTERNS)) {
            const apart = disjoint(open(a.def as Term), open(b.def as Term))
            const met = run(() => meetOf(a, b))
            expect(apart).toBe(isNever(met))
            compared++
        }
        expect(compared).toBeGreaterThan(0)
    })

    it('is never where a name meets at never, and never absorbs the rest', () => {
        const apart = meetOf(
            object({ a: string('x') }),
            object({ a: string('y') }),
        )
        expect(apart.def).toEqual(never.def)
        expect(meetOf(apart, object({ b: string })).def).toEqual(never.def)
        expect(meetOf(object({ b: string }), apart).def).toEqual(never.def)
    })
})

describe('the meet commutes with a path', () => {
    it('reads at a name the meet of the two slots', () => {
        let compared = 0
        for (const [x, y] of pairs(LEAVES)) {
            const a = object({ k: x })
            const b = object({ k: y })
            const through = then(
                run(() => meetOf(a, b)),
                (m) => atOf(m, ['k']),
            )
            const slot = run(() => meetOf(x, y))
            if (isNever(slot) || slot === 'refused') continue
            expect(through === 'refused').toBe(false)
            if (through !== 'refused') {
                expect(
                    sameTerm(through.codec.def as Term, slot.codec.def as Term),
                ).toBe(true)
                compared++
            }
        }
        expect(compared).toBeGreaterThan(0)
    })
})

describe('a meet refuses a free name at each position and each depth of the unions of a factor', () => {
    /**
     * A factor that names a free `ref` at any depth of its unions, at any position of an option list,
     * is refused by `meetOptions`, whatever the other factor is. The `ref` stands first, last, and
     * below one or two unions. The unit and the absorbing element of the meet decide before the factor
     * is read, and the pool holds neither.
     */
    const free = ref('Pet')
    const placements: readonly (readonly [string, AnyCodec])[] = [
        ['the factor itself', free],
        ['alone in a union', unionOf([free])],
        ['first in a union', unionOf([free, string])],
        ['last in a union', unionOf([string, free])],
        ['in the middle of three options', unionOf([string, free, boolean])],
        ['alone under two unions', unionOf([unionOf([free])])],
        ['last under two unions', unionOf([unionOf([string, free])])],
        [
            'last under a union that holds a union',
            unionOf([string, unionOf([boolean, free])]),
        ],
    ]

    it('refuses on each side, for each pool member, at each placement, and names the free name', () => {
        let refused = 0
        for (const other of [...PATTERNS, ...LEAVES, ...TAGGED])
            for (const [place, factor] of placements) {
                expect(
                    () => meetOf(factor, other),
                    `${place}, on the left`,
                ).toThrow("names ref('Pet')")
                expect(
                    () => meetOf(other, factor),
                    `${place}, on the right`,
                ).toThrow("names ref('Pet')")
                refused += 2
            }
        expect(refused).toBeGreaterThan(0)
    })
})

describe('the meet is the greatest lower bound, read through decode', () => {
    /**
     * **A stored value decodes under `meet(a, b)` exactly where it decodes under `a` and under `b`, to
     * one value.** `decode` lies outside `meet.ts`, so the law is an oracle and not a restatement of the
     * meet. The meet reads each factor open, and its object holds the names of both factors and no
     * other, so each side reads the value at the names that the side declares, and the meet reads the
     * value at the names that either side declares. The values come from the draws of each side,
     * encoded, from the literals of the pool, and from the values that break a carrier: the empty
     * string and set, the bounds of a number, and a value of another kind. A pair that the meet
     * refuses proves nothing here, and the law counts it.
     */
    const long = (s: string): s is string => s.length > 1
    const adapter = {
        encode: (v: 'b') => v,
        decode: (_: string) => 'b' as const,
    }
    const heldAB = held(string('a', 'b'), string('b'), adapter)
    const heldBC = held(string('b', 'c'), string('b'), adapter)
    const WIDE: readonly AnyCodec[] = [
        ...LEAVES,
        ...PATTERNS,
        ...TAGGED,
        number,
        decimal,
        nullable(string),
        nullable(string('a', 'b')),
        list(string, string),
        list(string('a'), spread(string)),
        list(spread(string('a', 'b'))),
        list(string, string('b'), spread(string)),
        array(string),
        array(string('a', 'b')),
        set(string('x', 'y')),
        set(string('y', 'z')),
        set(number),
        refine(string, long),
        object({ k: optional(string) }),
        object({ k: optional(string('a', 'b')) }),
        object({ k: string('a', 'b') }),
        object({ k: undefinable(string) }),
        object({ k: fill(string('a', 'b'), 'a') }),
        object({ k: list(string), j: set(string('x', 'y')) }),
        object({ k: object({ n: string }) }),
        object({ k: object({ n: optional(string), m: boolean }) }),
        object({ k: string('a'), n: string }),
        object({ k: string, n: boolean }),
        heldAB,
        heldBC,
        unionOf([string('a'), number]),
        unionOf([string, number]),
        unionOf([list(string), set(string('x'))]),
        never,
        set(string('x', 'y', 'z')),
        list(string('a', 'b'), string('a', 'b')),
        list(spread(string)),
        array(string('a')),
        nullable(object({ k: string })),
        object({ k: list(object({ n: string })) }),
        object({ k: array(string('a')) }),
        object({ a: optional(string), b: optional(boolean) }),
        object({ a: string('x'), b: boolean }),
        object({ a: undefinable(string), b: optional(boolean) }),
        object({ k: fill(string, 'a') }),
        object({ k: optional(object({ n: string })) }),
        unionOf([
            object({ k: string('a'), n: string }),
            object({ k: string('b'), m: boolean }),
        ]),
        unionOf([object({ k: string('a') }), object({ k: string('b') })]),
        unionOf([list(string('a')), list(string('b'), spread(string))]),
        ...EXTRA,
    ]

    /** The stored values that break a carrier, whatever the pool holds. */
    const BREAKERS: readonly AttributeValue[] = [
        { S: '' },
        { S: 'a' },
        { S: 'b' },
        { S: 'c' },
        { S: 'x' },
        { S: 'y' },
        { S: 'z' },
        { S: 'ab' },
        { N: '0' },
        { N: '-0' },
        { N: '1' },
        { N: '7' },
        { N: '9007199254740991' },
        { N: '-9007199254740991' },
        { N: '1e308' },
        { NULL: true },
        { BOOL: true },
        { BOOL: false },
        { L: [] },
        { L: [{ S: 'a' }] },
        { L: [{ S: 'a' }, { S: 'b' }] },
        { L: [{ S: 'x' }, { S: 'b' }, { S: 'z' }] },
        { M: {} },
        { M: { k: { S: 'a' } } },
        { M: { k: { S: 'x' } } },
        { M: { k: { NULL: true } } },
        { M: { k: { M: { n: { S: 'p' } } } } },
        { SS: ['x'] },
        { SS: ['y'] },
        { SS: ['x', 'y'] },
        { SS: ['y', 'z'] },
        { NS: ['1'] },
        { L: [{ S: 'a' }, { S: 'a' }] },
        { L: [{ S: 'b' }, { S: 'b' }] },
        { L: [{ S: 'a' }, { S: 'x' }] },
        { M: { k: { L: [] } } },
        { M: { k: { L: [{ M: { n: { S: 'p' } } }] } } },
        { M: { kind: { S: 'c' } } },
        { M: { kind: { S: 'a' }, x: { S: 'q' }, n: { S: 'p' } } },
        { M: { a: { S: 'x' }, b: { BOOL: true } } },
        { M: { a: { S: 'x' } } },
        { M: { b: { BOOL: false } } },
        { M: { k: { S: 'a' }, n: { S: 'p' } } },
        { M: { k: { S: 'b' }, m: { BOOL: true } } },
        { M: { k: { S: 'b' }, n: { BOOL: true } } },
    ]

    /** Whether a codec is an object with an open block of key entries. */
    const hasRest = (c: AnyCodec): boolean =>
        c.def.kind === 'object' && c.def.body.rest !== undefined

    /** The names that a term declares at its top: an object its keys, a union the names of its options. */
    const topNames = (t: Term): ReadonlySet<string> =>
        t.kind === 'object'
            ? new Set(Object.keys(t.body.fields))
            : t.kind === 'union'
              ? new Set(t.options.flatMap((one) => [...topNames(one)]))
              : new Set()

    /**
     * The stored value as the open reading of a term sees it: an object keeps the names that it
     * declares, at each depth, and any other name holds whatever it holds.
     */
    const projectTo = (
        t: Term,
        stored: AttributeValue,
        keepAll = false,
    ): AttributeValue => {
        if (t.kind === 'object' && 'M' in stored)
            return {
                M: Object.fromEntries(
                    Object.entries(stored.M).flatMap(([name, v]) => {
                        const field = Object.hasOwn(t.body.fields, name)
                            ? t.body.fields[name]
                            : undefined
                        return field === undefined
                            ? t.body.rest === undefined && !keepAll
                                ? []
                                : [[name, v]]
                            : [[name, projectTo(field.t, v)]]
                    }),
                ),
            }
        if (t.kind === 'list' && 'L' in stored) {
            const length = stored.L.length
            return {
                L: stored.L.map((v, at) => {
                    const place =
                        at < t.pre.length
                            ? t.pre[at]
                            : at >= length - t.suf.length
                              ? t.suf[at - (length - t.suf.length)]
                              : t.spread
                    return place === undefined ? v : projectTo(place, v)
                }),
            }
        }
        if (t.kind === 'refine') return projectTo(t.inner, stored)
        return stored
    }

    /**
     * Two decoded values agree where each name that both hold carries one value, at each depth. A name
     * that holds `undefined` is absent.
     */
    const agrees = (x: unknown, y: unknown): boolean => {
        if (Array.isArray(x) && Array.isArray(y))
            return x.length === y.length && x.every((v, at) => agrees(v, y[at]))
        if (!plain(x) || !plain(y)) return structuralEquals(x, y)
        return Object.keys(x)
            .filter((name) => x[name] !== undefined && y[name] !== undefined)
            .every((name) => agrees(x[name], y[name]))
    }
    /** The value `big` holds each name of the value `small`, to the value of `small`. */
    const holdsAll = (big: unknown, small: unknown): boolean => {
        if (Array.isArray(big) && Array.isArray(small))
            return (
                big.length === small.length &&
                small.every((v, at) => holdsAll(big[at], v))
            )
        if (!plain(big) || !plain(small)) return structuralEquals(big, small)
        return Object.keys(small)
            .filter((name) => small[name] !== undefined)
            .every((name) => holdsAll(big[name], small[name]))
    }
    const plain = (x: unknown): x is Record<string, unknown> =>
        typeof x === 'object' &&
        x !== null &&
        Object.getPrototypeOf(x) === Object.prototype

    /** A name that both sides declare is present on both sides or absent on both, so a fill and an optional name differ. */
    const sameAbsence = (
        mine: ReadonlySet<string>,
        theirs: ReadonlySet<string>,
        x: unknown,
        y: unknown,
    ): boolean =>
        !plain(x) ||
        !plain(y) ||
        [...mine]
            .filter((name) => theirs.has(name))
            .every(
                (name) => (x[name] === undefined) === (y[name] === undefined),
            )

    /**
     * The open reading of a side holds a name that the side does not declare as it finds the name in
     * the stored value. Where the stored value lacks the name, the side that declares it must read it
     * as absent, so a fill, which writes a value for an absent row, is no pair of the meet.
     */
    const absentRead = (
        declared: ReadonlySet<string>,
        other: ReadonlySet<string>,
        stored: AttributeValue,
        value: unknown,
    ): boolean => {
        if (!('M' in stored) || !plain(value)) return true
        const row = stored.M
        return [...declared]
            .filter((name) => !other.has(name) && !(name in row))
            .every(
                (name) =>
                    (value as Record<string, unknown>)[name] === undefined,
            )
    }

    const rng = rngFrom(20260612)
    /** The stored form of a few draws of a codec, and nothing for a draw that the codec cannot write. */
    const storedOf = (c: AnyCodec): readonly AttributeValue[] =>
        Array.from({ length: 12 }, () => {
            try {
                const written = encodeAny(c, arbitraryOf(c, rng, 4))
                return failed(written) ? [] : [written]
            } catch {
                return []
            }
        }).flat()
    const drawn = new Map(WIDE.map((c) => [c, storedOf(c)] as const))
    const decoded = (c: AnyCodec, stored: AttributeValue) => {
        const one = c.decode(stored)
        return failed(one) ? undefined : { value: one, term: c.def as Term }
    }
    /** The decode of a codec at the open reading: each option of a union reads the value as it is open. */
    const openDecode = (
        c: AnyCodec,
        stored: AttributeValue,
        keepAll = false,
    ): { readonly value: unknown; readonly term: Term } | undefined => {
        const t = c.def as Term
        if (t.kind !== 'union') return decoded(c, projectTo(t, stored, keepAll))
        for (const option of t.options) {
            const one = openDecode(
                codecOfTerm<never, never>(option),
                stored,
                keepAll,
            )
            if (one !== undefined) return one
        }
        return undefined
    }

    it('decodes a stored value under the meet exactly where both sides decode it, to one value', () => {
        let metAtACodec = 0
        let underBoth = 0
        const bad: string[] = []
        for (const [a, b] of pairs(WIDE)) {
            const met = run(() => meetOf(a, b))
            if (met === 'refused') continue
            if (!isNever(met)) metAtACodec++
            for (const raw of [
                ...(drawn.get(a) ?? []),
                ...(drawn.get(b) ?? []),
                ...BREAKERS,
            ]) {
                const stored = raw
                const left = openDecode(a, stored)
                const right = openDecode(b, stored)
                const both = openDecode(
                    met.codec,
                    stored,
                    hasRest(a) || hasRest(b),
                )
                const mine = topNames(left?.term ?? (a.def as Term))
                const theirs = topNames(right?.term ?? (b.def as Term))
                const agree =
                    left !== undefined &&
                    right !== undefined &&
                    absentRead(mine, theirs, stored, left.value) &&
                    absentRead(theirs, mine, stored, right.value) &&
                    sameAbsence(mine, theirs, left.value, right.value) &&
                    agrees(left.value, right.value)
                if ((both !== undefined) !== agree) {
                    bad.push(
                        `DEC ${WIDE.indexOf(a)} ${WIDE.indexOf(b)} ${JSON.stringify(stored)} a=${left !== undefined} b=${right !== undefined} agree=${agree} m=${both !== undefined}`,
                    )
                    continue
                }
                if (
                    both === undefined ||
                    left === undefined ||
                    right === undefined
                )
                    continue
                underBoth++
                if (
                    !holdsAll(both.value, left.value) ||
                    !holdsAll(both.value, right.value)
                )
                    bad.push(
                        `VAL ${WIDE.indexOf(a)} ${WIDE.indexOf(b)} ${JSON.stringify(stored)}`,
                    )
            }
        }
        expect(bad).toEqual([])
        expect(metAtACodec).toBeGreaterThanOrEqual(20)
        expect(underBoth).toBeGreaterThanOrEqual(20)
    })
})
