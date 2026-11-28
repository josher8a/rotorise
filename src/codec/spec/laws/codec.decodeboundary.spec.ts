/**
 * A decode of any stored value returns a value or a CodecError, and throws nothing.
 *
 * `decode` is the boundary. A stored value is unknown data: the caller holds no type for the value.
 * So each codec parses the value one time and refuses a value of the wrong shape with a CodecError.
 * The law runs over codecs that the constructors build, a pool of stored values that break a carrier,
 * and the stored values that the codec itself writes.
 */
import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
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
import type { Rng } from '../../term'
import { arbitraryOf, rngFrom } from '../../testing'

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

/** Each kind of the term language, from the `kind` fields of `term.ts`. */
const allKinds = [
    'literal',
    'alternatives',
    'string',
    'number',
    'boolean',
    'binary',
    'null',
    'set',
    'list',
    'held',
    'refine',
    'legacy',
    'ref',
    'opaq',
    'object',
    'union',
    'never',
]

const rng = rngFrom(20261201)
const pool: readonly (readonly [string, AnyCodec])[] = [
    ...named,
    ...Array.from({ length: 80 }, () => grow(rng, 3)).map(
        ([n, c]) => [`drawn ${n}`, c] as const,
    ),
]

const cyclic: Record<string, unknown> = {}
cyclic.M = cyclic
const nullProto = Object.assign(Object.create(null) as object, { S: 'a' })
const listCycle: unknown[] = []
listCycle.push(listCycle)

const base: readonly (readonly [string, unknown])[] = [
    ['null', null],
    ['undefined', undefined],
    ['text', 'x'],
    ['number', 5],
    ['{}', {}],
    ['foreign key', { foo: 1 }],
    ['null prototype', nullProto],
    ['S wrong kind', { S: 5 }],
    ['N wrong kind', { N: 5 }],
    ['N not a number', { N: 'abc' }],
    ['B wrong kind', { B: 'x' }],
    ['BOOL wrong kind', { BOOL: 'x' }],
    ['NULL wrong kind', { NULL: 'x' }],
    ['SS wrong kind', { SS: 'x' }],
    ['SS holds numbers', { SS: [1] }],
    ['NS holds text', { NS: ['x'] }],
    ['BS holds text', { BS: ['x'] }],
    ['L wrong kind', { L: 'x' }],
    ['L null', { L: null }],
    ['M null', { M: null }],
    ['M wrong kind', { M: 'x' }],
    ['M array', { M: [] }],
    ['cyclic M', cyclic],
    ['cyclic L', { L: listCycle }],
    ['valid S', { S: 'a' }],
    ['valid N', { N: '1' }],
    ['valid BOOL', { BOOL: true }],
    ['valid NULL', { NULL: true }],
    ['valid empty M', { M: {} }],
    ['valid empty L', { L: [] }],
]

/** Each seed at the top, and at each nesting point: a member of `M`, an element of `L`. */
const nested = (x: unknown): readonly (readonly [string, unknown])[] => [
    ['', x],
    [' in M', { M: { a: x, b: x, kind: x, name: x, kids: x, inner: x } }],
    [' in L', { L: [x, x, x] }],
]
const seeds: readonly (readonly [string, unknown])[] = base.flatMap(([n, x]) =>
    nested(x).map(([w, v]) => [`${n}${w}`, v] as const),
)

const where = (error: unknown): string => {
    const stack = error instanceof Error ? (error.stack ?? '') : ''
    const frame = stack
        .split('\n')
        .find((l) => l.includes('/src/') && !l.includes('.spec.'))
    const text = error instanceof Error ? error.message : String(error)
    return `${(frame ?? '?').trim().replace(/^at /, '')} :: ${text.slice(0, 90)}`
}

type Run = { pairs: number; thrown: Map<string, string[]>; refused: number }

const run = (
    inputs: (codec: AnyCodec) => readonly (readonly [string, unknown])[],
): Run => {
    const out: Run = { pairs: 0, thrown: new Map(), refused: 0 }
    for (const [name, codec] of pool)
        for (const [label, stored] of inputs(codec)) {
            out.pairs++
            try {
                const result = codec.decode(stored as AttributeValue)
                if (result instanceof CodecError) out.refused++
            } catch (error) {
                const key = where(error)
                const hits = out.thrown.get(key) ?? []
                hits.push(`${name} <- ${label}`)
                out.thrown.set(key, hits)
            }
        }
    return out
}

const report = (r: Run): string[] =>
    [...r.thrown].map(
        ([k, v]) => `${k}  x${v.length}  e.g. ${v.slice(0, 2).join(' | ')}`,
    )

describe('a decode of any stored value returns a value or a CodecError and throws nothing', () => {
    it('the drawn pool reaches each kind of the term language', () => {
        const kinds = new Set(pool.flatMap(([, c]) => [...kindsOf(termOf(c))]))
        const missing = allKinds.filter((k) => !kinds.has(k))
        console.log(
            `kinds reached ${kinds.size}: ${[...kinds].sort().join(', ')}; missing: ${missing.join(', ') || 'none'}`,
        )
        // a constructor never builds `alternatives`: a literal choice is a union of literals
        expect(missing).toEqual(['alternatives'])
    })

    it('a stored value that breaks a carrier is refused with a CodecError', () => {
        const r = run(() => seeds)
        console.log(`seed pairs ${r.pairs}, refused ${r.refused}`)
        console.log(report(r).join('\n'))
        expect(r.pairs).toBeGreaterThanOrEqual(1000)
        expect(report(r)).toEqual([])
    })

    it('a stored value that the codec writes is read without a throw', () => {
        const r = run((codec) => {
            const r2 = rngFrom(7)
            const out: (readonly [string, unknown])[] = []
            for (let k = 0; k < 10; k++) {
                try {
                    const written = codec.encode(
                        arbitraryOf(codec, r2, 3) as never,
                    )
                    if (!(written instanceof Error))
                        out.push(['written', written])
                } catch {
                    /* the arbitrary may refuse a codec; the encode law is not under test */
                }
            }
            return out
        })
        console.log(`written pairs ${r.pairs}, refused ${r.refused}`)
        console.log(report(r).join('\n'))
        expect(r.pairs).toBeGreaterThan(0)
        expect(report(r)).toEqual([])
    })
})
