/**
 * The order of the slice, `fits`, is a preorder: each term fits a structural copy of itself, and where `a`
 * fits `b` and `b` fits `c`, then `a` fits `c`. The pool is each subterm of the codecs that the generator of
 * `codec.decodeboundary.spec.ts` draws. A copy is a new object, so the identity test of `below` gives no answer.
 */
import { describe, expect, it } from 'vitest'
import type { AnyCodec } from '../../codec'
import {
    array,
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    fill,
    held,
    legacy,
    list,
    never,
    nullable,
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
    undefinable,
    union,
} from '../../codec'
import { termOf } from '../../denote'
import { below, fits } from '../../separation'
import type { Rng } from '../../term'
import { childrenOf, type Term } from '../../term'
import { rngFrom } from '../../testing'

const A = object({ kind: string('A'), a: string })
const B = object({ kind: string('B'), b: number })
const as_ = (codec: AnyCodec): typeof string => codec as never

const { Tree } = scope({
    Tree: object({ name: string, kids: optional(array(ref('Tree'))) }),
})

const named: readonly (readonly [string, AnyCodec])[] = [
    ['string', string],
    ['number', number],
    ['decimal', decimal],
    ['boolean', boolean],
    ['binary', binary],
    ['null', nullValue],
    ['literal', string('A', 'B')],
    ['flags', boolean(true, false)],
    ['numbers', number(1, 2)],
    ['list', array(string)],
    ['set', set(string)],
    ['setOfBinary', set(binary)],
    ['tuple', list(string, number)],
    ['tail', list(string, spread(number), boolean)],
    [
        'object',
        object({ a: string, b: optional(number), c: fill(string, 'z') }),
    ],
    ['open', object({ a: string }, [string, optional(number)])],
    ['marks', object({ a: undefinable(string), b: optional(boolean) })],
    ['empty', object({})],
    ['nested', object({ inner: object({ list: array(string('A', 'B')) }) })],
    ['nullable', nullable(string)],
    ['opaque', opaque],
    ['lossy', opaque('lossy')],
    ['refuse', opaque('refuse')],
    ['refined', refine(string, (s): s is string => s.length > 1)],
    [
        'held',
        held(string, string, {
            encode: (s: string) => s.toUpperCase(),
            decode: (s: string) => s.toLowerCase(),
        }),
    ],
    [
        'legacy',
        legacy({
            current: string,
            older: { decode: (attribute: unknown) => String(attribute) },
        }),
    ],
    ['union', union([string, number])],
    ['objects', union([A, B])],
    ['tagged', discriminatedUnion('kind', [A, B])],
    ['multi', discriminatedUnion(['kind'], [A, B])],
    ['never', never as never],
    ['arrayOfNever', array(never as never)],
    ['unionOfNever', union([never as never, string])],
    ['tree', Tree],
]

const leaves: readonly (readonly [string, AnyCodec])[] = [
    ['string', string],
    ['number', number],
    ['boolean', boolean],
    ['binary', binary],
    ['literal', string('A', 'B')],
    ['null', nullValue],
]

const grow = (rng: Rng, depth: number): readonly [string, AnyCodec] => {
    const at = <T>(xs: readonly T[]): T =>
        xs[Math.floor(rng() * xs.length)] as T
    if (depth === 0) return at(leaves)
    const [n1, c1] = grow(rng, depth - 1)
    const [n2, c2] = grow(rng, depth - 1)
    const built: readonly (() => readonly [string, AnyCodec])[] = [
        () => [`array(${n1})`, array(as_(c1))],
        () => [`list(${n1},${n2})`, list(as_(c1), as_(c2))],
        () => [`list(${n1},spread(${n2}))`, list(as_(c1), spread(as_(c2)))],
        () => [`object(a:${n1},b:${n2})`, object({ a: as_(c1), b: as_(c2) })],
        () => [`nullable(${n1})`, nullable(as_(c1))],
        () => [`union(${n1},${n2})`, union([as_(c1), as_(c2)])],
        () => [`refine(${n1})`, refine(as_(c1), (_v): _v is never => true)],
    ]
    // a constructor refuses a combination at construction, and the draw keeps the first part
    try {
        return at(built)()
    } catch (error) {
        if (error instanceof CodecError) return [n1, c1]
        throw error
    }
}

const kindsOf = (
    term: unknown,
    out = new Set<string>(),
    seen = new Set<unknown>(),
): Set<string> => {
    if (typeof term !== 'object' || term === null || seen.has(term)) return out
    seen.add(term)
    if ('kind' in term && typeof term.kind === 'string') out.add(term.kind)
    for (const part of Object.values(term)) kindsOf(part, out, seen)
    return out
}

const rng = rngFrom(20261201)
const pool: readonly (readonly [string, AnyCodec])[] = [
    ...named,
    ...Array.from({ length: 80 }, () => grow(rng, 3)).map(
        ([n, c]) => [`drawn ${n}`, c] as const,
    ),
]

const copyOf = (t: unknown, seen = new Map<object, unknown>()): unknown => {
    if (typeof t !== 'object' || t === null) return t
    if (Object.getPrototypeOf(t) !== Object.prototype && !Array.isArray(t))
        return t
    if ((t as Term).kind === 'ref') return t
    const known = seen.get(t)
    if (known) return known
    const out: Record<string, unknown> = Array.isArray(t)
        ? ([] as unknown as Record<string, unknown>)
        : {}
    seen.set(t, out)
    for (const [k, v] of Object.entries(t)) out[k] = copyOf(v, seen)
    return out
}

const subterms = (root: Term, out: Set<Term>): void => {
    if (out.has(root)) return
    out.add(root)
    if (root.kind === 'ref') return
    for (const one of childrenOf(root, 'all')) subterms(one, out)
}

const terms: Term[] = (() => {
    const all = new Set<Term>()
    for (const [, c] of pool) subterms(termOf(c), all)
    return [...all]
})()

const run = (
    f: (a: Term, b: Term) => boolean,
    a: Term,
    b: Term,
): boolean | string => {
    try {
        return f(a, b)
    } catch (error) {
        return `THROW ${error instanceof Error ? error.message.slice(0, 80) : String(error)}`
    }
}

const relations: readonly (readonly [string, (a: Term, b: Term) => boolean])[] =
    [
        ['fits', fits],
        ['below(value)', (a, b) => below(a, b, 'value')],
    ]

const hasRefine = (t: Term): boolean => kindsOf(t).has('refine')
const plain: Term[] = terms.filter((t) => !hasRefine(t))

describe('the order of the slice is a preorder', () => {
    it('a term with no refinement fits a copy of itself, and the order is transitive over such terms', () => {
        const refl: string[] = []
        for (const t of plain)
            for (const [name, rel] of relations) {
                const r = run(rel, copyOf(t) as Term, t)
                if (r !== true) refl.push(`${name} ${t.kind} ${String(r)}`)
            }
        const sample = plain.slice(0, 220)
        const trans: string[] = []
        let triples = 0
        for (const [name, rel] of relations) {
            const m = sample.map((a) =>
                sample.map((b) => run(rel, a, b) === true),
            )
            for (let i = 0; i < sample.length; i++)
                for (let j = 0; j < sample.length; j++) {
                    if (!m[i]?.[j]) continue
                    for (let k = 0; k < sample.length; k++) {
                        if (!m[j]?.[k]) continue
                        triples++
                        if (!m[i]?.[k]) trans.push(`${name} ${i} ${j} ${k}`)
                    }
                }
        }
        console.log(
            `PLAIN terms ${plain.length} of ${terms.length}; reflexive failures ${refl.length}; transitive triples ${triples}, failures ${trans.length}`,
        )
        const rk = new Map<string, number>()
        for (const t of terms.filter(hasRefine))
            rk.set(t.kind, (rk.get(t.kind) ?? 0) + 1)
        console.log('REFINE-CONTAINING terms by kind', JSON.stringify([...rk]))
        // the plainest refine: a refine of one term against a copy of itself, with the same predicate object
        const q = { is: (_v: never) => true, what: 'x' }
        const one: Term = { kind: 'refine', inner: { kind: 'string' }, q }
        const two: Term = { kind: 'refine', inner: { kind: 'string' }, q }
        console.log(
            'SAME-PREDICATE refine(string) fits its copy:',
            fits(two, one),
            '; fits(string, refine(string)):',
            fits({ kind: 'string' }, one),
            '; fits(refine(string), string):',
            fits(one, { kind: 'string' }),
            '; identical object:',
            fits(one, one),
        )
        expect(refl).toEqual([])
        expect(trans).toEqual([])
    })

    it('each term fits a structural copy of itself', () => {
        const failures: string[] = []
        let tested = 0
        for (const t of terms)
            for (const [name, rel] of relations) {
                const copy = copyOf(t) as Term
                tested++
                const r = run(rel, copy, t)
                if (r !== true)
                    failures.push(
                        `${name} kind=${t.kind} -> ${String(r)} :: ${JSON.stringify(t, (_k, v) => (typeof v === 'function' ? '[fn]' : v)).slice(0, 140)}`,
                    )
            }
        console.log(
            `REFLEXIVE terms ${terms.length} tested ${tested} failures ${failures.length}`,
        )
        console.log(failures.slice(0, 25).join('\n'))
        expect(failures).toEqual([])
    })

    it('where a fits b and b fits c, a fits c', () => {
        const cap = Math.min(terms.length, 220)
        const sample = terms.slice(0, cap)
        const failures: string[] = []
        for (const [name, rel] of relations) {
            const m = sample.map((a) =>
                sample.map((b) => run(rel, a, b) === true),
            )
            let triples = 0
            let held = 0
            for (let i = 0; i < cap; i++)
                for (let j = 0; j < cap; j++) {
                    if (!m[i]?.[j]) continue
                    for (let k = 0; k < cap; k++) {
                        if (!m[j]?.[k]) continue
                        triples++
                        if (m[i]?.[k]) held++
                        else
                            failures.push(
                                `${name} ${sample[i]?.kind}[${i}] <= ${sample[j]?.kind}[${j}] <= ${sample[k]?.kind}[${k}]`,
                            )
                    }
                }
            console.log(
                `TRANSITIVE ${name}: terms ${cap} triples(a<=b<=c) ${triples} held ${held}`,
            )
        }
        console.log(`TRANSITIVE failures ${failures.length}`)
        console.log(failures.slice(0, 25).join('\n'))
        expect(failures).toEqual([])
    })
})

describe('a refinement on the side of the pattern', () => {
    const same = { is: (_value: never) => true, what: 'same' }
    const other = { is: (_value: never) => true, what: 'other' }
    const refinement = (q: typeof same, inner: Term): Term => ({
        kind: 'refine',
        inner,
        q,
    })
    const text: Term = { kind: 'string' }
    const flag: Term = { kind: 'boolean' }

    it('holds a refinement of the same predicate over an inner term that fits, and no other refinement', () => {
        expect(
            fits(refinement(same, text), refinement({ ...same }, text)),
        ).toBe(true)
        expect(fits(refinement(same, text), refinement(other, text))).toBe(
            false,
        )
        expect(fits(refinement(same, text), refinement(same, flag))).toBe(false)
    })

    it('holds no term that is no refinement, because the host cannot read the predicate', () => {
        expect(fits(text, refinement(same, text))).toBe(false)
        expect(fits(refinement(same, text), text)).toBe(true)
    })

    it('holds a refinement that is below one option of a pattern union', () => {
        const flags: Term = {
            kind: 'union',
            options: [
                { kind: 'literal', base: 'boolean', v: true },
                { kind: 'literal', base: 'boolean', v: false },
            ],
        }
        expect(fits(refinement(same, flag), flags)).toBe(true)
        // the option of the union is a refinement of the same predicate, which no part of the inner term reaches
        const choice: Term = {
            kind: 'union',
            options: [refinement({ ...same }, text), flag],
        }
        expect(fits(refinement(same, text), choice)).toBe(true)
        expect(fits(refinement(other, text), choice)).toBe(false)
    })
})
