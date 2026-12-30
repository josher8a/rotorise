/**
 * **The generated pool: one set of pairs, put to the kernel.**
 *
 * A seeded draw builds codecs through the public constructors, so the pool holds what the
 * library constructs and not what a reader imagined. Each pair of the pool goes to the model as the
 * disjointness and separation vectors, through the same emitter that the hand corpus uses. Each
 * kernel file names its own failing rows.
 *
 * The hand corpus in `lean.spec.ts` stays as the hand-picked part. The pool depends on the seed
 * alone, so a change of the pool counts below is a change of the draw, of the constructors, or
 * of the emitter.
 *
 * A `ref` that no scope binds is an unknown term, and each host check takes its worst case, so a
 * pair has two readings: the guard reads the `ref` as the root of its option, and the other tests
 * read the open term.
 */
import { createHash } from 'node:crypto'
import { mkdirSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { isDeepStrictEqual } from 'node:util'
import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../attribute'
import { DynamoNumber, isNumeral, isStoredNumeral } from '../attribute'
import { codecOfTerm } from '../capabilities'
import { opened } from '../clause'
import type { AnyCodec } from '../codec'
import {
    array,
    at,
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    drop as dropApart,
    exclude,
    extract,
    fill,
    held,
    item,
    legacy,
    list,
    meet,
    narrow,
    never,
    nullable,
    nullValue,
    number,
    object,
    opaque,
    optional,
    type Precondition,
    preconditions,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    undefinable,
    union,
} from '../codec'
import { termOf } from '../denote'
import { dynamoNumber } from '../prisms'
import { Disagreement, failed, orThrow } from '../result'
import { agrees, disjoint, storedApart, viewsDisjoint } from '../scoped'
import { fits } from '../separation'
import { meetOrdered } from '../spec/slice/meet.testkit'
import type { SameCode, Term } from '../term'
import {
    componentsOf,
    holdsNoValue,
    kindName,
    mapChildren,
    nodeOf,
    openRefusal,
    optionsOf,
    RecursionRefused,
    recursionRefusal,
    sameTerm,
    targetOf,
} from '../term'
import {
    arbitraryOf,
    checkEquivalent,
    rngFrom,
    structuralEquals,
} from '../testing'
import {
    callOf,
    constantly,
    identity,
    nonEmptyX,
    notNull,
    notZz,
    shifted,
} from './alphabet'
import type {
    DisjointPair,
    FitRow,
    FormerGuard,
    HostAt,
    MeetCover,
    PathStep,
    PathVectors,
    Separation,
    SliceCase,
    WalkRow,
} from './lean'
import {
    disjointRows,
    hostAt,
    LeanUnemittable,
    leanAttrOf,
    leanClosedOf,
    leanClosedOfTerm,
    leanDisjointRowModule,
    leanFitModule,
    leanFormerGuard,
    leanFormerGuardModule,
    leanGraphOf,
    leanMeetCoverModule,
    leanPath,
    leanPathModules,
    leanSeparationRowModule,
    leanShapes,
    leanSliceModules,
    leanValueOf,
    reachable,
    separationForm,
    separationRows,
    sliceableOf,
    sliceWalks,
    unionAt,
} from './lean'
import type { ForeignSample, MeetPair } from './typeVectors'
import { PROGRAM_LINES, typeVectorFiles } from './typeVectors'

/** The emitter takes the erased codec; the constructors return precise ones. */
const erase = (codec: unknown): AnyCodec => codec as AnyCodec

/** The seeds of the pool. A new seed is a new pool, and the pinned counts move with it. */
const SEEDS = [20261004, 1, 4] as const
/** The number of codecs that the draw makes for each seed. */
const DRAWS = 150
/** The depth of each drawn codec. */
const DEPTH = 3
/** The partners of each codec, drawn from the draw indices, after the codec itself. A slot skips a refused draw. */
const PARTNERS = 8
/** The values that the meet rows draw from each of the two factors. */
const MEET_SAMPLES = 1
/** The values that the fit rows draw from each option. */
const FIT_SAMPLES = 1

type Entry = { readonly name: string; readonly codec: AnyCodec }

/**
 * **A name is a function of the content or of the draw, never of a running count.** A refused draw
 * removes the rows that name it and moves no other id. A hash of the content names what the pool
 * keeps once by content, and a draw index and a slot name the rest.
 */
const tag = (text: string): string =>
    createHash('sha256').update(text).digest('hex').slice(0, 10)

/** The stream of draw `i` of a seed: a draw reads no state that another draw wrote. */
const streamOf = (seed: number, i: number) =>
    rngFrom((Math.imul(seed, 0x9e3779b1) ^ Math.imul(i + 1, 0x85ebca6b)) >>> 0)

/** The picks that a slot makes before it gives up on a refused draw. */
let TRIES = 8

/** The draws that a test makes refuse before the draw builds anything. Empty in the pool. */
let refusedDraws: ReadonlySet<number> = new Set()

/** The stream that {@link pool} draws from, and the seed and the draw that it is in. */
let rng = rngFrom(SEEDS[0])
let poolAt = ''
let drawAt = 0
let declaredAt = 0
const pick = <T>(xs: readonly T[]): T => xs[Math.floor(rng() * xs.length)] as T

/**
 * **No adapter of the library is a leaf.** `number` and `opaque('lossy')` are each a `held`
 * whose adapter converts a JS float. The analysis reads a `held` by its two sides and the identity
 * of its adapter, and a declaration verdict quantifies the adapter, so the `held` former with a
 * caller's adapter stands for every adapter. The former draws its outer side from the leaves, so
 * `held(dynamoNumber, number)` is one of its shapes. The specs of each adapter check what the
 * adapter computes.
 */
const leaves: readonly (readonly [string, () => AnyCodec])[] = [
    ['string', () => erase(string)],
    ['boolean', () => erase(boolean)],
    ['binary', () => erase(binary)],
    ['null', () => erase(nullValue)],
    ['decimal', () => erase(decimal)],
    ['dynamoNumber', () => erase(dynamoNumber)],
    ['lit_s', () => erase(string('a', 'b'))],
    ['lit_s1', () => erase(string('a'))],
    ['lit_d', () => erase(decimal('1', '2.5'))],
    [
        'lit_n',
        () =>
            erase(
                dynamoNumber(
                    orThrow(DynamoNumber.from('1')),
                    orThrow(DynamoNumber.from('2.5')),
                ),
            ),
    ],
    ['lit_b', () => erase(binary(new Uint8Array([1, 2])))],
    ['opaque', () => erase(opaque)],
    ['never', () => erase(never)],
    ['undeclared', () => erase(undeclared)],
]
const setable: readonly (readonly [string, () => AnyCodec])[] = [
    ['string.set', () => erase(set(string))],
    ['lit_s.set', () => erase(set(string('a', 'b')))],
    ['dynamoNumber.set', () => erase(set(dynamoNumber))],
    ['decimal.set', () => erase(set(decimal))],
    ['binary.set', () => erase(set(binary))],
]
/** A `ref` that no scope binds: a free variable, and each codec that reads it an open fragment. */
const undeclared = ref('undeclared')
const names = ['a', 'b', 'c']

/** A union that a constructor accepted, and the discriminators where the union is a dissection. */
type Declared = { readonly codec: AnyCodec; readonly keys: readonly string[] }
/** The unions of the seed under draw: each declared union, then each union of a pair. */
let unions: Declared[] = []

/**
 * **The unions that the draw declares inside one drawn codec.** Each declaration is a host verdict, and
 * a refused declaration refuses the whole draw, so the pool puts each declared pair to the model as
 * well. A recursive option names the union under declaration: where the host refuses, the thunk
 * still throws, and the pair is the declaration itself; where the host accepts, the thunk returns
 * the union, and the pair is the same two options declared later.
 */
let declared: {
    readonly name: string
    readonly pair: [Entry, Entry]
    readonly draw: number
}[] = []

/**
 * **The terms that a former of the seed under draw refused at its guard.** No union reads such a
 * term, so the pool puts each term to the model's guard alone.
 */
let refused: { readonly draw: number; readonly term: Term }[] = []

/**
 * **Each codec that the seed under draw offers to a pair**, in the order of the offer, before the
 * print decides the pair. The path vectors read this list, so a partner that the print refuses
 * removes no codec from the path coverage.
 */
let offered: AnyCodec[] = []
const declare = (
    a: Entry,
    b: Entry,
    make: () => unknown,
    keys: readonly string[] = [],
): AnyCodec => {
    const pair: [Entry, Entry] = [a, b]
    declared.push({
        name: `pool_${poolAt}_d${drawAt}_${declaredAt++}`,
        pair,
        draw: drawAt,
    })
    const made = erase(make())
    // **A scope closes a copy**, so a fragment of the scope stays open, and the pair reads each
    // option of the entry in place of the fragment
    const t = made.def
    if (t.kind === 'union')
        for (const [at, option] of t.options.entries()) {
            const was = pair[at]
            if (was !== undefined && option !== was.codec.def)
                pair[at] = { ...was, codec: erase(codecOfTerm(option)) }
        }
    unions.push({ codec: made, keys })
    return made
}

/**
 * **The spelling of a leaf and of a tag.** With `thunked`, each one sits behind a `ref` to another
 * entry of its scope, which closes no cycle, so a reader of the host passes a thunk to reach it. The
 * emitter prints the entry as its body and the wrap draws no number, so a seed builds the same pool
 * in both spellings, and every emitted file must come out the same.
 *
 * `never` keeps its plain spelling, because `nullable` reads the declared term: `nullable(never)`
 * is `NULL`, and `nullable` of a `ref` to `never` is a union with `NULL`. `undeclared` keeps its
 * plain spelling, because a scope refuses a `ref` to a name that the scope does not declare.
 */
let thunked = false
const spelled = (codec: unknown): AnyCodec =>
    thunked
        ? erase(scope({ At: ref('It'), It: erase(codec) }).At)
        : erase(codec)

/** One codec, drawn through the public constructors. A constructor can refuse the draw. */
const draw = (depth: number): Entry => {
    if (depth === 0 || rng() < 0.25) {
        const [name, make] = pick(rng() < 0.8 ? leaves : setable)
        return {
            name,
            codec:
                name === 'never' || name === 'undeclared'
                    ? make()
                    : spelled(make()),
        }
    }
    switch (Math.floor(rng() * 20)) {
        case 0: {
            const c = draw(depth - 1)
            return { name: `array(${c.name})`, codec: erase(array(c.codec)) }
        }
        case 1: {
            const a = draw(depth - 1)
            const b = draw(depth - 1)
            return {
                name: `list(${a.name},${b.name})`,
                codec: erase(list(a.codec, b.codec)),
            }
        }
        case 2: {
            const a = draw(depth - 1)
            const b = draw(depth - 1)
            const c = draw(depth - 1)
            return {
                name: `list(${a.name},...${b.name},${c.name})`,
                codec: erase(list(a.codec, spread(b.codec), c.codec)),
            }
        }
        case 3:
        case 4: {
            const count = 1 + Math.floor(rng() * 3)
            const spec: Record<string, unknown> = {}
            const parts: string[] = []
            for (let i = 0; i < count; i++) {
                const c = draw(depth - 1)
                const at = names[i] as string
                const slot = Math.floor(rng() * 5)
                if (slot === 0) {
                    spec[at] = c.codec
                    parts.push(`${at}:${c.name}`)
                } else if (slot === 1) {
                    spec[at] = optional(c.codec)
                    parts.push(`${at}?:${c.name}`)
                } else if (slot === 2) {
                    let filled: unknown
                    try {
                        filled = arbitraryOf(c.codec, rng, 2)
                    } catch {
                        filled = 'x'
                    }
                    spec[at] = fill(c.codec, filled as never)
                    parts.push(
                        `${at}~${JSON.stringify(filled) ?? 'u'}:${c.name}`,
                    )
                } else if (slot === 3) {
                    spec[at] = legacy({
                        current: c.codec,
                        older: olderOf(c.codec, 'older'),
                    } as never)
                    parts.push(`${at}<older:${c.name}`)
                } else {
                    spec[at] = undefinable(c.codec)
                    parts.push(`${at}?u:${c.name}`)
                }
            }
            const build = object as (...xs: unknown[]) => unknown
            if (rng() < 0.3) {
                const r = draw(depth - 1)
                return {
                    name: `object{${parts.join(',')}}+rest(${r.name})`,
                    codec: erase(build(spec, [string, optional(r.codec)])),
                }
            }
            return {
                name: `object{${parts.join(',')}}`,
                codec: erase(build(spec)),
            }
        }
        case 5:
        case 6: {
            const a = draw(depth - 1)
            const b = draw(depth - 1)
            return {
                name: `union(${a.name}|${b.name})`,
                codec: declare(a, b, () => union([a.codec, b.codec] as never)),
            }
        }
        case 7: {
            const [name, make] = pick(setable)
            return { name, codec: make() }
        }
        case 8: {
            const shipped = rng()
            if (shipped < 0.17)
                return {
                    name: 'refine(string,isNumeral)',
                    codec: erase(refine(string, isNumeral as never)),
                }
            if (shipped < 0.33)
                return {
                    name: 'refine(decimal,isStoredNumeral)',
                    codec: erase(refine(decimal, isStoredNumeral as never)),
                }
            const c = draw(depth - 1)
            return {
                name: `refine(${c.name},caller)`,
                codec: erase(refine(c.codec as never, notZz as never)),
            }
        }
        case 9: {
            const c = draw(depth - 1)
            const [side, make] = pick(leaves)
            const outer = make()
            return {
                name: `held(${c.name},${side},caller)`,
                codec: erase(
                    held(c.codec as never, outer as never, identity() as never),
                ),
            }
        }
        case 10: {
            const c = draw(depth - 1)
            return {
                name: `ref(${c.name})`,
                codec: erase(scope({ At: ref('It'), It: c.codec }).At),
            }
        }
        case 11: {
            const c = draw(depth - 1)
            // the scope runs the guard, so a refusal of the body is a refusal of the draw. The
            // draw is the thunk that closes the cycle, as an entry that is a `ref`
            const { top } = scope({
                top: ref('tree'),
                tree: object({ v: c.codec, kids: array(ref('top')) }),
            })
            return { name: `scope.tree(${c.name})`, codec: erase(top) }
        }
        case 12: {
            const c = draw(depth - 1)
            const kids = {
                name: 'array(self)',
                codec: erase(array(ref('self'))),
            }
            const self: AnyCodec = declare(
                c,
                kids,
                () => scope({ self: union([c.codec, kids.codec]) }).self,
            )
            return { name: `scope.json(${c.name})`, codec: self }
        }
        case 13: {
            const a = draw(depth - 1)
            const b = draw(depth - 1)
            const left = {
                name: `{k:a,x:${a.name}}`,
                codec: erase(object({ k: spelled(string('a')), x: a.codec })),
            }
            const right = {
                name: `{k:b,y:${b.name}}`,
                codec: erase(object({ k: spelled(string('b')), y: b.codec })),
            }
            return {
                name: `dunion(k:a{x:${a.name}}|b{y:${b.name}})`,
                codec: declare(
                    left,
                    right,
                    () =>
                        (discriminatedUnion as (...x: unknown[]) => unknown)(
                            'k',
                            [left.codec, right.codec],
                        ),
                    ['k'],
                ),
            }
        }
        case 14: {
            const c = draw(depth - 1)
            return {
                name: `legacy(${c.name})`,
                codec: erase(
                    legacy({
                        current: c.codec,
                        older: olderOf(c.codec, 'o'),
                    } as never),
                ),
            }
        }
        case 15: {
            const c = draw(depth - 1)
            const node = {
                name: '{m?:self}',
                codec: erase(object({ m: optional(ref('self')) })),
            }
            const self: AnyCodec = declare(
                c,
                node,
                () => scope({ self: union([c.codec, node.codec]) }).self,
            )
            return { name: `scope.opt(${c.name})`, codec: self }
        }
        case 17: {
            const a = draw(depth - 1)
            const b = draw(depth - 1)
            const merge = meet as (...factors: unknown[]) => unknown
            const right = erase(object({ b: b.codec }))
            if (rng() < 0.5)
                return {
                    name: `meet({a:${a.name}},{b:${b.name}})`,
                    codec: erase(merge(object({ a: a.codec }), right)),
                }
            const left = {
                name: `{a:${a.name}}`,
                codec: erase(object({ a: a.codec })),
            }
            const other = {
                name: '{c:string}',
                codec: erase(object({ c: string })),
            }
            const factor = declare(left, other, () =>
                union([left.codec, other.codec] as never),
            )
            return {
                name: `meet(union({a:${a.name}}|{c:string}),{b:${b.name}})`,
                codec: erase(merge(factor, right)),
            }
        }
        case 18: {
            const a = draw(depth - 1)
            const b = draw(depth - 1)
            const small = {
                name: `{k:p,s:x,x:${a.name}}`,
                codec: erase(
                    object({
                        k: spelled(string('p')),
                        s: spelled(string('x')),
                        x: a.codec,
                    }),
                ),
            }
            const large = {
                name: `{k:p,s:y,y:${b.name}}`,
                codec: erase(
                    object({
                        k: spelled(string('p')),
                        s: spelled(string('y')),
                        y: b.codec,
                    }),
                ),
            }
            const name = `discriminatedUnion(k,s:${small.name}|${large.name})`
            const whole = declare(
                small,
                large,
                () =>
                    (discriminatedUnion as (...x: unknown[]) => unknown)(
                        ['k', 's'],
                        [small.codec, large.codec],
                    ),
                ['k', 's'],
            )
            const slice = rng()
            // `whole` is erased, so its member specs are unknown and the type refuses every
            // pattern on it. The cast on the pattern states that the pool chose a valid one.
            if (slice < 0.33)
                return {
                    name: `extract(s=x,${name})`,
                    codec: erase(
                        extract(whole, object({ s: string('x') }) as AnyCodec),
                    ),
                }
            if (slice < 0.67)
                return {
                    name: `exclude(s=x,${name})`,
                    codec: erase(
                        exclude(whole, object({ s: string('x') }) as AnyCodec),
                    ),
                }
            return { name, codec: whole }
        }
        // **A mutual recursion entered at two members.** Each member is an entry of one scope, and
        // each root of the draw reaches the other member through the cycle
        case 19: {
            const c = draw(depth - 1)
            // the scope runs the guard, so a refusal of a body is a refusal of the draw. Each
            // member is the thunk that closes the cycle, as an entry that is a `ref`
            const mutual = scope({
                A: ref('a'),
                B: ref('b'),
                a: object({ v: c.codec, b: optional(ref('B')) }),
                b: object({ a: optional(ref('A')) }),
            })
            const left = { name: `scope.a(${c.name})`, codec: erase(mutual.A) }
            const right = { name: 'scope.b', codec: erase(mutual.B) }
            if (rng() < 0.5)
                return {
                    name: `{x:${left.name},y:${right.name}}`,
                    codec: erase(object({ x: left.codec, y: right.codec })),
                }
            return {
                name: `union(${left.name}|${right.name})`,
                codec: declare(left, right, () =>
                    union([left.codec, right.codec] as never),
                ),
            }
        }
        default: {
            const c = draw(depth - 1)
            return {
                name: `nullable(${c.name})`,
                codec: erase(nullable(c.codec as never)),
            }
        }
    }
}

/** The part of a pair that a fit row reads: the name and the two codecs. */
type FitPair = Pick<PoolPair, 'name' | 'left' | 'right'>

/** One pair of the pool, with the host verdicts and the two terms that the model reads. */
type PoolPair = {
    readonly name: string
    readonly label: string
    readonly left: AnyCodec
    readonly right: AnyCodec
    /** The host verdicts, in the order disjoint, views, agrees, guard, union. */
    readonly host: string
    readonly l: string
    readonly r: string
    readonly closures: readonly string[]
    /** The draws that the pair holds. */
    readonly draws: readonly number[]
    /** The refused draws that the slot of the partner picked before it landed. */
    readonly tried: readonly number[]
}

const bit = (b: boolean): string => (b ? '1' : '0')

/**
 * The older reading of a drawn current term: a `held` of the old format `binary` that holds the
 * current term, where the current term reads no `B`, and `never` otherwise. A `held` of a caller
 * needs a stored term that shares no attribute with the current term, and a drawn term can read
 * each kind of attribute. The identity over a term and itself would print one term for two
 * verdicts, because the verdict of `agrees` reads the sharing of a node.
 */
const olderOf = (current: AnyCodec, answer: string) =>
    storedApart(current.def, binary.def)
        ? held(binary, current as never, constantly(answer))
        : never

/** Where a draw or a pair left the pool, by reason. */
const dropped = new Map<string, number>()
const drop = (why: string) => dropped.set(why, (dropped.get(why) ?? 0) + 1)

/**
 * **The covers: a finite base against the union of its literals.** The random draw builds no union
 * of every literal of a base, so a pattern that covers a base by its literals needs a fixed
 * draw. Each cover is a root or a field of a pattern, built through the public constructors.
 * The pairs among the covers hold the cases where a union on the pattern side must split: a base,
 * an object field, two fields against the four combinations, and a tuple position. A list of a
 * base does not split, so `array(boolean)` stands against `array(true) | array(false)` as the
 * pair that must stay refused.
 */
const covers: readonly Entry[] = (() => {
    const both = union([boolean(true), boolean(false)])
    const cell = (a: boolean, b: boolean) =>
        object({ a: boolean(a), b: boolean(b) })
    return [
        ['boolean', boolean],
        ['true', boolean(true)],
        ['true|false', both],
        ['object{k:boolean}', object({ k: boolean })],
        ['object{k:true|false}', object({ k: both })],
        ['object{k:boolean,n:string}', object({ k: boolean, n: string })],
        ['object{a:boolean,b:boolean}', object({ a: boolean, b: boolean })],
        [
            'object{a,b:literal}x4',
            union([
                cell(true, true),
                cell(true, false),
                cell(false, true),
                cell(false, false),
            ]),
        ],
        ['list(boolean,string)', list(boolean, string)],
        [
            'list(true,string)|list(false,string)',
            union([list(boolean(true), string), list(boolean(false), string)]),
        ],
        ['array(boolean)', array(boolean)],
        [
            'array(true)|array(false)',
            union([array(boolean(true)), array(boolean(false))]),
        ],
    ].map(([name, codec]) => ({
        name: name as string,
        codec: erase(codec),
    }))
})()

/**
 * **The deep splits: an option against a union that splits the option below the root.** `fits`
 * splits an option into parts at each depth, and each part must fit one option of the pattern: a
 * union at a field against one object for each option, an object in an object, and a tuple in a
 * tuple. Two fields against two of their four combinations must stay refused. A discriminated
 * union of ten options splits a field of one tag, so a bound on the maps of the split refuses the
 * pair that the host accepts. A recursive object splits at each level, so the split meets its own
 * cycle at a name. The pairs reach the fit rows only. The covers pair each cover with each other cover, and a new cover moves the
 * count of each law of the pool.
 */
const splits: readonly FitPair[] = (() => {
    const cell = (a: boolean, b: boolean) =>
        object({ a: boolean(a), b: boolean(b) })
    const tagged = (tag: string, k?: boolean) =>
        k === undefined
            ? object({
                  tag: string(tag),
                  k: boolean,
                  x: string,
                  y: string,
                  z: string,
              })
            : object({
                  tag: string(tag),
                  k: boolean(k),
                  x: string,
                  y: string,
                  z: string,
              })
    return [
        {
            name: 'split_field',
            left: erase(object({ k: union([string, boolean]) })),
            right: erase(
                union([object({ k: string }), object({ k: boolean })]),
            ),
        },
        {
            name: 'split_nested',
            left: erase(object({ a: object({ k: boolean }) })),
            right: erase(
                union([
                    object({ a: object({ k: boolean(true) }) }),
                    object({ a: object({ k: boolean(false) }) }),
                ]),
            ),
        },
        {
            name: 'split_tuple',
            left: erase(list(list(boolean))),
            right: erase(
                union([list(list(boolean(true))), list(list(boolean(false)))]),
            ),
        },
        {
            name: 'split_correlated',
            left: erase(object({ a: boolean, b: boolean })),
            right: erase(union([cell(true, true), cell(false, false)])),
        },
        {
            name: 'split_recursive',
            left: erase(
                scope({ X: object({ k: boolean, n: optional(ref('X')) }) }).X,
            ),
            right: erase(
                scope({
                    P: union([
                        object({ k: boolean(true), n: optional(ref('P')) }),
                        object({ k: boolean(false), n: optional(ref('P')) }),
                    ]),
                }).P,
            ),
        },
        {
            name: 'split_discriminated',
            left: erase(tagged('a')),
            right: erase(
                union([
                    tagged('a', true),
                    tagged('a', false),
                    ...[...'bcdefghi'].map((tag) => tagged(tag)),
                ]),
            ),
        },
    ]
})()

/**
 * **The fills: two fill values at one name, equal and apart.** The random draw gives each fill a
 * fill value of its own, so it rarely draws two equal ones. Each pair is two objects that declare
 * one name through `fill`: two equal texts, two texts that differ, and two equal objects.
 * The meet of the first and of the third pair is the fill, and the meet of the second is refused.
 */
const fills: readonly (readonly [Entry, Entry])[] = (() => {
    const build = object as unknown as (spec: unknown) => AnyCodec
    const text = (current: AnyCodec, whenMissing: string) =>
        erase(
            build({
                a: fill(current as never, whenMissing as never),
            }),
        )
    const named = (nick: string) =>
        erase(
            object({
                a: fill(object({ nick: string }), { nick }),
            }),
        )
    const entry = (name: string, codec: AnyCodec): Entry => ({ name, codec })
    return [
        [
            entry('object{a~x:x|y}', text(string('x', 'y'), 'x')),
            entry('object{a~x:x|z}', text(string('x', 'z'), 'x')),
        ],
        [
            entry('object{a~x:x|y}', text(string('x', 'y'), 'x')),
            entry('object{a~y:x|y}', text(string('x', 'y'), 'y')),
        ],
        [
            entry('object{a~{rex}}', named('rex')),
            entry('object{a~{rex}}', named('rex')),
        ],
    ]
})()

/**
 * **The sampler miss: an option whose block holds an older reading, against a pattern with an
 * optional name at a recursive entry.** The random draw met this pair once in a pool, and a change
 * of the pool must not lose it, because the check of `fits` names the pair as one of its three
 * causes of a difference. The meet holds the name at `never`, and the option holds the name at the
 * rest of the block, and a draw from the option shows the difference.
 */
const samplerMiss: readonly [Entry, Entry] = (() => {
    const build = object as unknown as (...parts: unknown[]) => AnyCodec
    return [
        {
            name: 'object{a~legacy(decimal)}[decimal]',
            codec: build(
                {
                    a: legacy({
                        current: decimal('1', '2.5'),
                        older: held(
                            binary,
                            decimal('1', '2.5'),
                            constantly('1'),
                        ) as never,
                    }),
                },
                [string, optional(decimal('1', '2.5'))],
            ),
        },
        {
            name: 'object{m?:Q}',
            codec: (
                scope({
                    Q: object({ m: optional(ref('Q')) }),
                }) as unknown as { Q: AnyCodec }
            ).Q,
        },
    ]
})()

/**
 * The pairs of one seed, `at` its index. Draw `i` has a stream of its own, and so has the choice of
 * its partners, so a refused draw moves no other draw and no other pair. A pair is named by its
 * draws and its slot: the partner of slot `j` is draw `floor(u * DRAWS)`, and a partner that the
 * draw refused leaves the slot empty.
 */
const pool = (seed: number, at: number): readonly PoolPair[] => {
    poolAt = String(at)
    declared = []
    unions = []
    refused = []
    offered = []
    const built: (Entry | undefined)[] = []
    for (let i = 0; i < DRAWS; i++) {
        rng = streamOf(seed, i)
        drawAt = i
        declaredAt = 0
        if (refusedDraws.has(i)) continue
        try {
            built[i] = draw(DEPTH)
        } catch (error) {
            drop('a constructor refused the draw')
            if (error instanceof RecursionRefused)
                refused.push({ draw: i, term: error.term })
        }
    }
    const pairs: PoolPair[] = []
    const add = (
        a: Entry,
        b: Entry,
        name: string,
        draws: readonly number[] = [],
        tried: readonly number[] = [],
    ) => {
        offered.push(a.codec, b.codec)
        const bound = {
            closures: new Map<unknown, string>(),
            adapters: new Map<unknown, string>(),
        }
        let l: string
        let r: string
        try {
            l = leanGraphOf(a.codec, name, bound)
            r = leanGraphOf(b.codec, name, bound)
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`term: ${error.reason}`)
            return
        }
        const x = a.codec.def
        const y = b.codec.def
        // a union over a `ref` that no scope binds is an open fragment, which refuses each use
        let declared = true
        try {
            const u = erase(union([a.codec, b.codec] as never))
            declared = openRefusal(u.def) === undefined
            if (declared) unions.push({ codec: u, keys: [] })
        } catch {
            declared = false
        }
        const guarded =
            recursionRefusal(x) === undefined &&
            recursionRefusal(y) === undefined
        const host = [
            disjoint(x, y),
            viewsDisjoint(x, y),
            agrees(x, y),
            guarded,
            declared,
        ]
            .map(bit)
            .join('')
        pairs.push({
            name,
            label: `${a.name} | ${b.name}`,
            left: a.codec,
            right: b.codec,
            host,
            l,
            r,
            closures: [...bound.closures.values()],
            draws,
            tried,
        })
    }
    for (const [i, e] of built.entries()) {
        if (e === undefined) continue
        add(e, e, `pool_${at}_${i}_s`, [i])
        for (let j = 0; j < PARTNERS; j++) {
            // a slot reads a stream of its own, and picks again where it lands on a refused draw
            const slot = streamOf(seed, DRAWS * (1 + j) + DRAWS + i)
            const tried: number[] = []
            for (let t = 0; t < TRIES; t++) {
                const k = Math.floor(slot() * DRAWS)
                const partner = built[k]
                if (partner === undefined) {
                    tried.push(k)
                    continue
                }
                add(e, partner, `pool_${at}_${i}_${j}`, [i, k], tried)
                break
            }
        }
    }
    if (seed === SEEDS[0]) {
        for (let i = 0; i < covers.length; i++) {
            for (let j = i; j < covers.length; j++) {
                add(
                    covers[i] as Entry,
                    covers[j] as Entry,
                    `pool_${at}_c${i}_${j}`,
                )
            }
        }
    }
    if (seed === SEEDS[0])
        for (const [i, [a, b]] of fills.entries()) add(a, b, `pool_${at}_f${i}`)
    if (seed === SEEDS[0]) add(...samplerMiss, `pool_${at}_m`)
    for (const {
        name,
        pair: [a, b],
        draw: d,
    } of declared)
        add(a, b, name, [d])
    return pairs
}

/** The pairs that each kernel module states; a refusal of the emitter drops the pair by reason. */
const kernelPairs = (pairs: readonly PoolPair[]) => {
    const disjoints: DisjointPair[] = []
    const separations: Separation[] = []
    for (const p of pairs) {
        const one = { name: p.name, left: p.left, right: p.right }
        try {
            disjointRows([one]).rows(leanShapes(() => 'f'))
            disjoints.push(one)
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`disjoint: ${error.reason}`)
        }
        try {
            separationRows([one]).rows(leanShapes(() => 'f'))
            separations.push(one)
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`separation: ${error.reason}`)
        }
    }
    return { disjoints, separations }
}

/** The guard verdicts of one seed. The name holds the seed and the draw. */
const formerGuards = (
    refusals: readonly { readonly draw: number; readonly term: Term }[],
    at: number,
): FormerGuard[] => {
    const guards: FormerGuard[] = []
    for (const { draw: d, term } of refusals) {
        const one = { name: `former_${at}_${d}`, term }
        try {
            leanFormerGuard(one)
            guards.push(one)
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`guard: ${error.reason}`)
        }
    }
    return guards
}

/**
 * **The clauses that the pool puts to each name of a union.** The values that the draw pins,
 * two values that the draw never pins, one literal at each base and form, and one union of
 * two literals.
 */
const clauseVocabulary: readonly (() => AnyCodec)[] = [
    ...['a', 'b', 'p', 'x', 'y', 'A', 'q'].map((s) => () => erase(string(s))),
    () => erase(string('a', 'b')),
    ...['1', '2.5'].map((s) => () => erase(decimal(s))),
    ...['1', '2.5'].map(
        (s) => () => erase(dynamoNumber(orThrow(DynamoNumber.from(s)))),
    ),
    ...[1, 2.5].map((n) => () => erase(number(n))),
    ...[true, false].map((b) => () => erase(boolean(b))),
    () => erase(binary(new Uint8Array([1, 2]))),
]

/** The clauses that the kernel rows read beside {@link clauseVocabulary}. */
const rowClauses: readonly (() => AnyCodec)[] = [
    () => erase(nullValue),
    () => erase(union([boolean(true), boolean(false)])),
]

/**
 * The names of the objects that a term holds, through `refine`, `legacy`, `ref` and `union`, or
 * nothing where a part of the term is no object.
 */
const namesIn = (
    t: Term,
    above: ReadonlySet<Term> = new Set(),
): readonly string[] | undefined => {
    if (above.has(t)) return undefined
    const inside = new Set([...above, t])
    const all = (parts: readonly Term[]) => {
        const names: string[] = []
        for (const part of parts) {
            const found = namesIn(part, inside)
            if (found === undefined) return undefined
            names.push(...found)
        }
        return names
    }
    switch (t.kind) {
        case 'object':
            return Object.keys(t.body.fields)
        case 'refine':
            return namesIn(t.inner, inside)
        case 'legacy':
            return all([t.inner, t.from])
        case 'union':
            return all(t.options)
        case 'ref': {
            const target = nodeOf(t)
            return target === t ? undefined : namesIn(target, inside)
        }
        default:
            return undefined
    }
}

/**
 * The slices of one seed, and the rows that the kernel reads. The slices hold each union of object
 * options, once, with each clause that the emitter states. The rows also hold a union whose options
 * reach objects through another former, and the clauses of {@link rowClauses}. A name holds the seed
 * and a hash of the union.
 */
const slicesOf = (
    declared: readonly Declared[],
    at: number,
): { readonly slices: SliceCase[]; readonly walks: WalkRow[] } => {
    const seen = new Set<string>()
    const slices: SliceCase[] = []
    const walks: WalkRow[] = []
    for (const { codec, keys } of declared) {
        const def = codec.def
        if ('mark' in def || def.kind !== 'union') continue
        const fields = def.options.flatMap((t) => {
            const names = namesIn(t)
            return names === undefined ? [] : [names]
        })
        if (fields.length !== def.options.length) continue
        // the class of the laws and of the type square: a union whose options are all objects
        const objects = def.options.every((t) => t.kind === 'object')
        const row = objects ? '' : 'row '
        let printed: string
        try {
            printed = leanGraphOf(codec, 'slice', {
                closures: new Map(),
                adapters: new Map(),
            })
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`${row}slice term: ${error.reason}`)
            continue
        }
        const id = `${keys.join(',')}|${printed}`
        if (seen.has(`${row}${id}`)) continue
        seen.add(`${row}${id}`)
        const sliceable = sliceableOf(codec)
        const name = objects ? `slice_${at}_${tag(id)}` : `row_${at}_${tag(id)}`
        const clauses: Readonly<Record<string, AnyCodec>>[] = []
        for (const key of new Set(fields.flat())) {
            for (const [i, make] of [
                ...clauseVocabulary,
                ...rowClauses,
            ].entries()) {
                const clause = { [key]: make() }
                const law = objects && i < clauseVocabulary.length
                try {
                    walks.push(
                        ...sliceWalks({
                            name: `${name}_${key}_${i}`,
                            codec: sliceable,
                            clauses: [clause],
                        }),
                    )
                    if (law) clauses.push(clause)
                } catch (error) {
                    if (!(error instanceof LeanUnemittable)) throw error
                    drop(`${law ? '' : 'row '}slice: ${error.reason}`)
                }
            }
        }
        let assigned = keys
        try {
            walks.push(
                ...sliceWalks({ name, codec: sliceable, clauses: [], keys }),
            )
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`${row}assignment: ${error.reason}`)
            assigned = []
        }
        if (!objects || (clauses.length === 0 && assigned.length === 0))
            continue
        slices.push({ name, codec: sliceable, clauses, keys: assigned })
    }
    return { slices, walks }
}

/**
 * **The slices that a draw can miss**, each with one clause that keeps the first option and one clause
 * that does not. A reader that stops at the node of the option decides each of them wrong.
 */
const fixedSlices = (): readonly WalkRow[] => {
    const a = string('a')
    const b = string('b')
    const every = (_: unknown): _ is never => true
    const two = [object({ k: a, x: string }), object({ k: a, y: string })]
    const { Field, Union } = scope({
        A: a,
        Field: object({ k: ref('A') }),
        Two: union(two as never),
        Union: ref('Two'),
    } as never) as unknown as Record<string, AnyCodec>
    const rows: readonly (readonly [string, unknown, unknown, unknown])[] = [
        ['refined_object', refine(object({ k: a }), every as never), a, b],
        [
            'refined_union',
            refine(union(two as never) as never, every as never),
            a,
            b,
        ],
        ['ref_union', Union, a, b],
        [
            'wide_boolean',
            object({ k: boolean }),
            union([boolean(true), boolean(false)]),
            boolean(true),
        ],
        ['null_field', object({ k: nullValue }), nullValue, b],
        [
            'legacy_objects',
            legacy({ current: two[0], older: two[1] } as never),
            a,
            b,
        ],
        [
            'legacy_one_outside',
            legacy({
                current: two[0],
                older: object({ k: b, y: string }),
            } as never),
            string('a', 'b'),
            a,
        ],
        ['ref_field', Field, a, b],
        [
            'number_literal',
            object({ k: number(1) }),
            number(1),
            dynamoNumber(orThrow(DynamoNumber.from('1'))),
        ],
    ]
    return rows.flatMap(([name, option, keeps, refuses]) =>
        ['k', 'j'].flatMap((other) =>
            sliceWalks({
                name: `fixed_${name}_${other}`,
                codec: sliceableOf(
                    erase(
                        union([
                            option,
                            object({ [other]: string('zz') }),
                        ] as never),
                    ),
                ),
                clauses: [{ k: erase(keeps) }, { k: erase(refuses) }],
            }),
        ),
    )
}

/**
 * **The roots that only the type square reads.** A key that a `ref` pins below a union in a field
 * needs a scope in the print. The printer prints a `ref` that closes no cycle as its body, so each
 * root here closes a cycle: the entry that names the literal reaches the entry that holds the
 * field. The model reads these roots through the pool, and the square puts the literals of the
 * root to `extract` and `exclude`.
 */
const typeOnlySlices: readonly SliceCase[] = (() => {
    const pet = object({ kind: string('pet'), size: string('small') })
    const { Large, Red } = scope({
        Large: object({
            kind: string('pet'),
            size: string('large'),
            colour: union([ref('Red'), string('blue')]),
        }),
        Red: union([string('red'), array(ref('Large'))]),
    })
    const { Wide } = scope({
        Wide: object({
            kind: string('pet'),
            size: string('wide'),
            colour: union([ref('Hot'), ref('Cold')]),
        }),
        Hot: union([string('red'), array(ref('Wide'))]),
        Cold: string('blue'),
    })
    void Red
    return [
        { name: 'type_only_ref_union', codec: union([pet, Large]) },
        { name: 'type_only_ref_refs', codec: union([pet, Wide]) },
    ].map(({ name, codec }) => ({
        name,
        codec: sliceableOf(erase(codec)),
        clauses: [],
    }))
})()

/**
 * **The meets that only the type square reads**, each pinned so that the first roots of the pool
 * never drop it. A plain part against an opaque part fits neither side, and the two views overlap,
 * so the run time refuses the pair. A plain part against a plain part that the views keep apart
 * meets at the bottom. Two literal sets under one adapter meet at the common literals.
 */
const typeOnlyMeets: readonly MeetPair[] = (() => {
    const widened = legacy({ current: string, older: decimal })
    const shiftedNumber = () => held(number, number, shifted())
    return [
        [string, opaque('lossy')],
        [opaque('lossy'), string],
        [string, number],
        [decimal('1', '2'), decimal('2', '3')],
        [decimal, decimal],
        [widened, decimal('1')],
        // two adapters of a caller with one type: the run time tells them apart by identity
        [shiftedNumber(), shiftedNumber()],
    ].map(([left, right]) => ({
        left: erase(left),
        right: erase(right),
        pinned: true,
    }))
})()

/**
 * **One foreign sample for each family of codec that decodes a plain value**: a value of another
 * kind, which the run time refuses and no decoded type of the codec admits. The `decoded` rows of
 * the pool are `accept` rows, and a decoded type of `unknown` admits each of them, so these rows
 * are what sees the widening.
 */
const typeOnlyForeign: readonly ForeignSample[] = [
    { codec: string, sample: 1 },
    { codec: number, sample: '1' },
    { codec: dynamoNumber, sample: 1 },
    { codec: decimal, sample: 1 },
    { codec: boolean, sample: 'true' },
    { codec: binary, sample: 'x' },
    // a value at an undeclared name, with the type of a declared field: the rest holds a number
    {
        codec: object({ a: string }, [string, optional(number)]),
        sample: { a: 'x', c: 'y' },
    },
].map(({ codec, sample }) => ({ codec: erase(codec), sample }))

/**
 * **The roots whose slots differ in presence, adapter and layout**, against the patterns that the
 * square puts to them: an `undefinable` or an `optional` slot, a `held` slot, a base slot, a list
 * with a prefix and a spread, a decimal literal set against a union of decimal literals, and a
 * pattern of two keys. The members hold an older reading, a fill value, a list and a decimal union.
 */
const presenceAndHolds: SliceCase = (() => {
    const dog = object({
        kind: string('dog'),
        name: string,
        petIds: list(string),
        price: union([decimal('1'), decimal('2')]),
    })
    const cat = object({
        kind: string('cat'),
        nickname: optional(string),
        name: legacy({ current: string, older: decimal }),
        petIds: list(string, spread(string)),
    })
    const fish = object({
        kind: string('fish'),
        name: fill(string, 'unnamed'),
        price: string('free'),
    })
    return {
        name: 'presence_and_holds',
        codec: sliceableOf(erase(union([dog, cat, fish]))),
        clauses: [],
        shapes: [
            { nickname: erase(undefinable(string)) },
            { nickname: erase(optional(string)) },
            { name: erase(opaque('lossy')) },
            { name: erase(string) },
            { kind: erase(string) },
            { petIds: erase(list(string, spread(string))) },
            { petIds: erase(list(string)) },
            { price: erase(decimal('1', '2')) },
            { kind: erase(string('dog')), name: erase(string) },
        ],
    }
})()

/**
 * **The roots whose member reads an object through a `ref`**, bare in a slot, below a `list`, below an
 * `array`, and in a recursive entry. Each cat and dog names its basket back through an optional
 * slot, so the `ref` closes a cycle and the print keeps it. The patterns are the shapes that the
 * square puts to the roots: an object pattern, a `list` pattern and an `array` pattern of one
 * object.
 */
const refObjects: readonly SliceCase[] = (() => {
    const kind = (name: string) => erase(object({ kind: string(name) }))
    const tagged = (name: string) => erase(object({ tag: string(name) }))
    const roots = (
        slot: (name: string) => AnyCodec,
        key: string,
        shape: (c: AnyCodec) => AnyCodec,
        [a, b]: readonly [string, string],
    ): SliceCase => {
        const entries = scope({
            Cat: object({ kind: string('cat'), home: optional(ref(a)) }),
            Dog: object({ kind: string('dog'), home: optional(ref(b)) }),
            [a]: object({ tag: string(a), [key]: slot('Cat') }),
            [b]: object({ tag: string(b), [key]: slot('Dog') }),
        } as never) as unknown as Record<string, AnyCodec>
        return {
            name: `through_ref_${key}`,
            codec: sliceableOf(erase(union([entries[a], entries[b]] as never))),
            clauses: [],
            shapes: [
                { [key]: shape(kind('cat')) },
                { [key]: shape(kind('dog')) },
            ],
        }
    }
    const one = (c: AnyCodec) => c
    const first = (name: string) => erase(ref(name))
    const many = (name: string) => erase(list(ref(name)))
    const each = (name: string) => erase(array(ref(name)))
    const { Mother, Stray } = scope({
        Mother: object({
            tag: string('mother'),
            kits: optional(list(ref('Mother'))),
        }),
        Stray: object({
            tag: string('stray'),
            kits: optional(list(ref('Stray'))),
        }),
    })
    // a union slot of refs, where one ref names a recursive union entry, below the field of a pattern
    const tree = scope({
        Leaf: object({ kind: string('leaf') }),
        Branch: object({
            kind: string('branch'),
            kids: union([ref('Leaf'), ref('Tree')]),
        }),
        Tree: union([ref('Leaf'), ref('Branch')]),
        Holder: object({ tag: string('holder'), tree: ref('Tree') }),
        Other: object({ tag: string('other'), tree: ref('Leaf') }),
    })
    const unions = (nested: boolean): SliceCase => {
        const entries = scope({
            Cat: object({ kind: string('cat'), home: optional(ref('Basket')) }),
            Dog: object({ kind: string('dog'), home: optional(ref('Crate')) }),
            Bird: object({
                kind: string('bird'),
                home: optional(ref('Basket')),
            }),
            Pets: union([ref('Cat'), ref('Dog')]),
            Zoo: union([ref('Pets'), ref('Bird')]),
            Basket: object({
                tag: string('basket'),
                pet: ref(nested ? 'Zoo' : 'Pets'),
            }),
            Crate: object({ tag: string('crate'), pet: ref('Dog') }),
        })
        return {
            name: `through_ref_${nested ? 'zoo' : 'pets'}`,
            codec: sliceableOf(erase(union([entries.Basket, entries.Crate]))),
            clauses: [],
            shapes: [
                { pet: erase(union([kind('cat'), kind('dog')])) },
                { pet: kind('dog') },
                ...(nested
                    ? [
                          {
                              pet: erase(
                                  union([
                                      kind('cat'),
                                      kind('dog'),
                                      kind('bird'),
                                  ]),
                              ),
                          },
                      ]
                    : []),
            ],
        }
    }
    return [
        roots(first, 'pet', one, ['Basket', 'Crate']),
        unions(false),
        unions(true),
        roots(many, 'pets', (c) => erase(list(c)), ['Kennel', 'Run']),
        roots(each, 'herd', (c) => erase(array(c)), ['Herd', 'Pack']),
        {
            // a number tag that JS prints with an exponent, and a text tag of the same text
            name: 'dissection_number_tag',
            codec: sliceableOf(
                erase(
                    union([
                        object({ size: number(1e21), a: string }),
                        object({ size: string('1e+21'), b: string }),
                    ]),
                ),
            ),
            clauses: [],
            keys: ['size'],
        },
        {
            name: 'through_ref_recursive_entry',
            codec: sliceableOf(erase(union([tree.Holder, tree.Other]))),
            clauses: [],
            shapes: [
                {
                    tree: erase(
                        object({
                            kind: string('branch'),
                            kids: object({ kind: string('leaf') }),
                        }),
                    ),
                },
            ],
        },
        {
            name: 'through_ref_cycle',
            codec: sliceableOf(erase(union([Mother, Stray]))),
            clauses: [],
            shapes: [
                { kits: erase(list(tagged('mother'))) },
                {
                    kits: erase(
                        list(
                            object({
                                tag: string('mother'),
                                kits: list(tagged('mother')),
                            }),
                        ),
                    ),
                },
            ],
        },
    ]
})()

/** A path with no clause. */
const plainPath = (path: readonly PathStep[]): boolean =>
    path.every((step) => typeof step !== 'object')

/** A path with a `drop` step, which the type vectors state and no Lean row states. */
const dropsIn = (path: readonly PathStep[]): boolean =>
    path.some((step) => typeof step === 'object' && 'drop' in step)

/** The segments of a path below the codec, at most. */
const PATH_DEPTH = 3

/**
 * The segments of a path below a clause, at most. The clause decides the frontier at the union,
 * and one segment reads the narrowed frontier. A deeper segment walks what a path without the
 * clause walks, and the bridge pays for each row in time.
 */
const NARROW_DEPTH = 1

/**
 * **The paths into one codec.** A step is each name that a reachable object declares, and each
 * position of a reachable prefix with the first position past the prefix. A path grows only where
 * the host lets a codec stand, to {@link PATH_DEPTH} segments. Past a resolved codec, a path tries
 * the steps that the codec declares at its top, one name and one position. A path under a `narrow` starts at each
 * path where the host resolves a union that {@link drawsNarrowing} accepts, with each clause of {@link clauseVocabulary} at each name
 * of an option, and grows under the clause to {@link NARROW_DEPTH} segments. A path that ends at a
 * `drop` step takes the same place and the same pattern.
 */
const pathsOf = (codec: AnyCodec): (readonly PathStep[])[] => {
    const names = new Set<string>()
    let positions = 0
    for (const t of reachable(codec.def)) {
        if (t.kind === 'object')
            for (const name of Object.keys(t.body.fields)) names.add(name)
        if (t.kind === 'list') positions = Math.max(positions, t.pre.length + 1)
    }
    const steps = [...names, ...Array.from({ length: positions }, (_, i) => i)]
    const paths: (readonly PathStep[])[] = []
    // **A `ref` that names a codec not yet declared ends the path.** The walk reads the `ref`,
    // and the `ReferenceError` of the unbound name propagates: the host reads no refusal there. The model reads the
    // variable that no binder binds as an empty frontier, so the two state no common decision
    const decide = (path: readonly PathStep[]) => {
        try {
            return hostAt(codec, path)
        } catch (error) {
            if (!(error instanceof ReferenceError)) throw error
            drop('path: a thunk names a codec not yet declared')
            return undefined
        }
    }
    // one name and one position of the codec stand for each step that the codec at a prefix
    // does not declare: each such step is the same refusal of the store
    const probes = [...[...names].slice(0, 1), 0]
    const next = (decided: HostAt): readonly (string | number)[] => {
        if (decided.kind !== 'resolved') return steps
        const declared = new Set<string | number>(probes)
        for (const t of topTerms(decided.codec.def)) {
            if (t.kind === 'object')
                for (const name of Object.keys(t.body.fields))
                    declared.add(name)
            if (t.kind === 'list')
                for (let i = 0; i <= t.pre.length; i++) declared.add(i)
        }
        return steps.filter((step) => declared.has(step))
    }
    const grow = (path: readonly PathStep[], left: number) => {
        const decided = decide(path)
        if (decided === undefined) return
        paths.push(path)
        if (decided.kind === 'refused' || decided.kind === 'vacant') return
        if (left > 0)
            for (const step of next(decided)) grow([...path, step], left - 1)
    }
    const narrowing = (path: readonly PathStep[], left: number) => {
        const decided = decide(path)
        if (decided === undefined) return
        if (decided.kind === 'resolved' && drawsNarrowing(decided)) {
            const keys = new Set(
                [...reachable(decided.codec.def)].flatMap((t) =>
                    t.kind === 'object' ? Object.keys(t.body.fields) : [],
                ),
            )
            const depth = Math.min(left, NARROW_DEPTH)
            // `drop` keeps the options that `narrow` drops, so each pattern of a narrow step is a pattern
            // of a drop step at the same place. A drop step states its place alone: a segment below it
            // walks the options as a segment below a narrow does, and the bridge pays for each row in time
            const both = (pattern: AnyCodec) => {
                grow([...path, { narrow: pattern }], depth)
                grow([...path, { drop: pattern }], 0)
            }
            for (const key of keys) {
                for (const make of clauseVocabulary)
                    both(object({ [key]: make() }))
                // narrow keeps joins, so a union pattern keeps each option that one of its options keeps
                both(joinOf(key, 'a', key, 'p'))
            }
            const [first, second] = [...keys]
            if (first !== undefined && second !== undefined)
                both(joinOf(first, 'p', second, 'x'))
        }
        if (decided.kind === 'refused' || decided.kind === 'vacant') return
        if (left > 0)
            for (const step of next(decided))
                narrowing([...path, step], left - 1)
    }
    grow([], PATH_DEPTH)
    narrowing([], PATH_DEPTH)
    // the wrapper holds the codec at its name, so the path of no step under the name states the
    // codec against itself
    return paths.filter((path) => path.length > 0)
}

/** A union pattern of two objects, each with one text literal at a name. */
const joinOf = (k1: string, s1: string, k2: string, s2: string): AnyCodec =>
    erase(
        union([
            object({ [k1]: erase(string(s1)) }),
            object({ [k2]: erase(string(s2)) }),
        ]),
    )

/** **A union that the draw narrows**: a union under its `ref`s, recursive or not. */
const drawsNarrowing = (decided: HostAt): boolean => {
    if (!unionAt(decided) || decided.kind !== 'resolved') return false
    const def = decided.codec.def
    if ('mark' in def) return false
    return throughRefs(def) !== undefined
}

/** The term under a chain of `ref`s, or nothing where a `ref` has no target. */
const throughRefs = (t: Term): Term | undefined => {
    if (t.kind !== 'ref') return t
    const target = targetOf(t)
    return target === undefined ? undefined : throughRefs(target)
}

/** The terms at the top of a term, under `ref`s and unions. */
const topTerms = (t: Term): Term[] => {
    const u = throughRefs(t)
    if (u === undefined) return []
    return u.kind === 'union' ? u.options.flatMap(topTerms) : [u]
}

/**
 * The path vectors of one seed: each codec that the seed offered to a pair, once, with the paths
 * into it. The name is a hash of the print, so the seeds share one name space. A codec whose
 * theorem prints as the theorem of a codec before it adds nothing, and goes.
 */
const pathVectorsOf = (
    codecs: readonly AnyCodec[],
    seen: Set<string>,
): PathVectors[] => {
    const vectors: PathVectors[] = []
    for (const codec of new Set(codecs)) {
        const all = pathsOf(codec)
        const one = {
            name: 'path',
            codec,
            paths: all.filter((path) => !dropsIn(path)),
        }
        let printed: string
        try {
            printed = leanPath(one)
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`path: ${error.reason}`)
            continue
        }
        if (seen.has(printed)) continue
        seen.add(printed)
        vectors.push({
            ...one,
            drops: all.filter(dropsIn),
            name: `path_${tag(printed)}`,
        })
    }
    return vectors
}

/**
 * The decision of `at` at each path into each codec of the pairs, keyed by the term of the codec
 * and the path. Two spellings that print one term key one decision.
 */
const decisionsOf = (
    seeds: ReturnType<typeof buildPool>,
): ReadonlyMap<string, string> => {
    const bound = () => ({
        closures: new Map(),
        adapters: new Map(),
        standIn: true,
    })
    const print = (codec: AnyCodec): string =>
        leanGraphOf(codec, 'decision', bound())
    const stepKey = (step: PathStep): string =>
        typeof step !== 'object'
            ? String(step)
            : 'narrow' in step
              ? `narrow{${print(step.narrow)}}`
              : `drop{${print(step.drop)}}`
    const decided = new Map<string, string>()
    for (const codec of new Set(
        seeds.flatMap((one) => one.pairs.flatMap((p) => [p.left, p.right])),
    )) {
        let root: string
        try {
            root = print(codec)
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            continue
        }
        for (const path of pathsOf(codec).filter((path) => !dropsIn(path))) {
            let clause: string
            try {
                clause = path.map(stepKey).join('.')
            } catch (error) {
                if (!(error instanceof LeanUnemittable)) throw error
                continue
            }
            decided.set(`${root}\u0000${clause}`, hostAt(codec, path).kind)
        }
    }
    return decided
}

/**
 * The term a codec prints alone, or nothing where the print binds a caller's function: a bound name
 * is numbered afresh in each print, so two different functions print one name.
 */
const printedAlone = (codec: AnyCodec): string | undefined => {
    const bound = {
        closures: new Map<unknown, string>(),
        adapters: new Map<unknown, string>(),
    }
    let printed: string
    try {
        printed = leanGraphOf(codec, 'alone', bound)
    } catch (error) {
        if (!(error instanceof LeanUnemittable)) throw error
        return undefined
    }
    const binds = bound.closures.size + bound.adapters.size > 0
    return binds ? undefined : printed
}

/** What one half answered: a refusal, or the result. A refusal's wording is not compared. */
const answer = (run: () => unknown): { readonly result?: unknown } => {
    try {
        const result = run()
        return result instanceof CodecError ? {} : { result }
    } catch (error) {
        if (error instanceof CodecError) return {}
        throw error
    }
}

const sameAnswer = (
    a: { readonly result?: unknown },
    b: { readonly result?: unknown },
): boolean =>
    'result' in a === 'result' in b && structuralEquals(a.result, b.result)

/**
 * Each place where two codecs that print one term get two host verdicts: a pair verdict, an encode
 * of a value that one of them generates, or a decode of an attribute that one of them writes. The
 * counts say how much was compared, so a pool that offers no group reads as no check.
 */
const samePrintDisagreements = (
    pairs: readonly PoolPair[],
): {
    readonly disagreements: readonly string[]
    readonly pairGroups: number
    readonly termGroups: number
} => {
    const out: string[] = []
    let pairGroups = 0
    let termGroups = 0
    const byPair = new Map<string, PoolPair>()
    for (const p of pairs) {
        const binds = p.closures.length > 0
        if (binds || `${p.l}${p.r}`.includes('.caller')) continue
        const key = `${p.l}\u0000${p.r}`
        const seen = byPair.get(key)
        if (seen === undefined) byPair.set(key, p)
        else if (seen.label !== p.label) pairGroups++
        if (seen !== undefined && seen.host !== p.host)
            out.push(
                `pair ${seen.label} (${seen.host}) / ${p.label} (${p.host})`,
            )
    }
    const byTerm = new Map<string, AnyCodec[]>()
    for (const codec of new Set(pairs.flatMap((p) => [p.left, p.right]))) {
        const printed = printedAlone(codec)
        if (printed === undefined) continue
        byTerm.set(printed, [...(byTerm.get(printed) ?? []), codec])
    }
    for (const [printed, codecs] of byTerm) {
        if (codecs.length < 2) continue
        termGroups++
        for (const from of codecs) {
            for (let k = 1; k <= 6; k++) {
                let value: unknown
                try {
                    value = arbitraryOf(from, rngFrom(k), 3)
                } catch {
                    continue
                }
                const written = codecs.map((c) =>
                    answer(() => c.encode(value as never)),
                )
                if (written.some((w) => !sameAnswer(w, written[0] ?? {})))
                    out.push(`encode under ${printed}`)
                const attribute = written[codecs.indexOf(from)]?.result
                if (attribute === undefined) continue
                const read = codecs.map((c) =>
                    answer(() => c.decode(attribute as never)),
                )
                if (read.some((r) => !sameAnswer(r, read[0] ?? {})))
                    out.push(`decode under ${printed}`)
            }
        }
    }
    return { disagreements: [...new Set(out)], pairGroups, termGroups }
}

/** The pool of every seed, with the kernel vectors of each pair. */
const buildPool = () => {
    const seeds: {
        seed: number
        pairs: readonly PoolPair[]
        slices: readonly SliceCase[]
        walks: readonly WalkRow[]
        guards: readonly FormerGuard[]
        paths: readonly PathVectors[]
    }[] = []
    const printedPaths = new Set<string>()
    for (const [at, seed] of SEEDS.entries()) {
        const pairs = pool(seed, at)
        seeds.push({
            seed,
            pairs,
            ...slicesOf(unions, at),
            guards: formerGuards(refused, at),
            paths: pathVectorsOf(offered, printedPaths),
        })
    }
    return seeds.map(({ seed, pairs, slices, walks, guards, paths }) => ({
        seed,
        pairs,
        slices,
        walks,
        guards,
        paths,
        ...kernelPairs(pairs),
    }))
}

/**
 * **A narrowing at a recursive union**, beside the pool: the option `node` of `Node` returns to
 * `Node`. The draw depends on the seed, so this vector puts the shape to the kernel in every run.
 * The vector goes to the path modules only, and not to the type vectors. The clause `leaf` keeps the option that declares `v`, and the clause `node` keeps the
 * option whose elements return to the union.
 */
const recursiveNarrowing = (): PathVectors => {
    const { Node } = scope({
        Node: union([
            object({ k: string('leaf'), v: string }),
            object({ k: string('node'), c: array(ref('Node')) }),
        ]),
    })
    return {
        name: 'path_recursive_union',
        codec: erase(object({ n: Node })),
        paths: [
            ['n', { narrow: object({ k: erase(string('leaf')) }) }, 'v'],
            [
                'n',
                { narrow: object({ k: erase(string('node')) }) },
                'c',
                0,
                'k',
            ],
        ],
    }
}

/**
 * **A member read across an entry on a cycle**, beside the pool: `B` returns to `A`, so the print
 * reads `B` as a reference under `refine`, and the model's `μG` reads no member at a reference. The
 * walk cannot pass the `refine`, and the row states the refusal of the run time.
 */
const cycleMember = (): PathVectors => {
    const { A } = scope({
        A: object({
            s: union([
                object({ x: string }),
                refine(ref('B'), notNull as never),
            ]),
        }),
        B: array(ref('A')),
    })
    return { name: 'path_cycle_member', codec: erase(A), paths: [['s', 'x']] }
}

/**
 * **A clause key over an older reader**, beside the pool: the clause vocabulary holds literals
 * only. The older reader reads every attribute, so the stored view of the key is `opaque`, and the
 * precondition of the model at the key is `exists`. The row of the precondition puts the host to
 * the model there.
 */
const legacyClause = (): PathVectors => ({
    name: 'path_clause_legacy',
    codec: erase(
        object({
            u: union([object({ a: string }), object({ b: number })]),
        }),
    ),
    paths: [
        [
            'u',
            {
                narrow: object({
                    a: erase(legacy({ current: string, older: string })),
                }),
            },
            'a',
        ],
    ],
})

/**
 * **A nested clause**, beside the pool: the vocabulary holds literals only. The clause is open at
 * each object, so a clause with an object at a key gives the `M` of the object, then the name of
 * each key, at the path of the object. The rows put the order of the claim to the model at one
 * level and at two.
 */
const nestedClause = (): PathVectors => ({
    name: 'path_clause_nested',
    codec: erase(
        object({
            u: union([
                object({
                    data: object({ n: number, k: string }),
                    tag: string,
                }),
                object({ data: string, tag: string }),
            ]),
            v: union([
                object({
                    a: object({ b: object({ n: number }) }),
                    tag: string,
                }),
                object({ a: string, tag: string }),
            ]),
        }),
    ),
    paths: [
        ['u', { narrow: object({ data: object({ n: number }) }) }, 'tag'],
        ['u', { narrow: object({ data: object({ n: number }) }) }, 'data'],
        [
            'v',
            {
                narrow: object({
                    a: object({ b: object({ n: number }) }),
                }),
            },
            'tag',
        ],
    ],
})

/**
 * **A path below two options that are one codec with a function of a caller**, beside the pool. A
 * structural type holds no identity, so the two options have one type, and the run time tells the
 * functions apart by identity and finds one codec at the path.
 */
const callerClause = (): PathVectors => {
    const h = refine(object({ x: string }), nonEmptyX)
    return {
        name: 'path_clause_caller',
        codec: erase(object({ op: union([h, h]) })),
        paths: [['op', { narrow: object({ x: erase(string) }) }]],
    }
}

/**
 * **The value as the model reads it**: a key that holds `undefined` is an absent key, as
 * `leanValueOf` prints it. `opaque` refuses such a key on a write, so the host value and the
 * printed value must be one value before the host writes it.
 */
const absentUndefined = (value: unknown): unknown =>
    Array.isArray(value)
        ? value.map(absentUndefined)
        : value !== null &&
            typeof value === 'object' &&
            Object.getPrototypeOf(value) === Object.prototype
          ? Object.fromEntries(
                Object.entries(value)
                    .filter(([, x]) => x !== undefined)
                    .map(([k, x]) => [k, absentUndefined(x)]),
            )
          : value

/** The older form of a term: each `legacy` gives its older term. A `legacy` behind a `ref` stays. */
const olderForm = (t: Term): Term =>
    t.kind === 'legacy' ? olderForm(t.from) : mapChildren(t, olderForm)

/**
 * **The meet rows of the pool**: each pair in both orders, with the meet that `src/` builds, and
 * each value that a draw from a factor writes. A read row takes each attribute that a draw from a
 * factor or from its older form writes, where both factors decode the attribute to one value. A
 * `legacy` behind a `ref` stays in its current form, so the read rows reach no older pair below a
 * `ref`. A draw from the meet states nothing: the meet holds
 * the pair, so the row holds wherever each check settles. The draw also reads the spelling of the
 * term, and the meet of a pair of thunks is another spelling of one term. A meet that `src/`
 * refuses states no row. A term with a refinement states no row: the host meets a refinement by its
 * predicate, and the model reads the predicate by name only for the predicates that this library
 * ships, so the refinement is the stated limit of the meet. A term with a cycle states its rows. A
 * term or a pair that the emitter refuses drops by reason.
 */
const meetCoversOf = (
    pairs: readonly Pick<PoolPair, 'name' | 'left' | 'right'>[],
): MeetCover[] => {
    const merge = meet as (a: AnyCodec, b: AnyCodec) => unknown
    const covers: MeetCover[] = []
    const seen = new Set<string>()
    const emits = (f: () => unknown): boolean => {
        try {
            f()
            return true
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`meet: ${error.reason}`)
            return false
        }
    }
    for (const p of pairs) {
        const orders =
            p.left.def === p.right.def
                ? ([[p.left, p.right, 'lr']] as const)
                : ([
                      [p.left, p.right, 'lr'],
                      [p.right, p.left, 'rl'],
                  ] as const)
        for (const [left, right, order] of orders) {
            const name = `${p.name}_${order}`
            let met: AnyCodec
            try {
                met = erase(merge(left, right))
            } catch {
                drop('meet: src/ refuses the meet')
                continue
            }
            const three = [left, right, met]
            if (
                three.some(
                    (c) =>
                        'mark' in c.def ||
                        [...reachable(c.def)].some((t) => t.kind === 'refine'),
                )
            ) {
                drop('meet: a refinement, the stated limit')
                continue
            }
            const printed: string[] = []
            if (
                !emits(() =>
                    three.forEach((c) => printed.push(leanClosedOf(c, name))),
                )
            )
                continue
            const push = (
                leg: MeetCover['leg'],
                value: unknown,
                attribute: AttributeValue,
            ) => {
                let row = ''
                if (
                    !emits(() => {
                        row = `${leanValueOf(value)} ${leanAttrOf(attribute)}`
                    })
                )
                    return
                // a write row keeps the key that it had before the read rows existed
                const key = `${printed.join('|')}|${leg === 'write' ? '' : 'read|'}${row}`
                if (seen.has(key)) return
                seen.add(key)
                covers.push({
                    name: `${name}_${tag(key)}`,
                    leg,
                    left,
                    right,
                    meet: met,
                    value,
                    attribute,
                })
            }
            const writers: AnyCodec[] = [left, right]
            for (const from of [left, right]) {
                // an older form that the judgment refuses has no draw, and states no read row
                try {
                    writers.push(erase(codecOfTerm(olderForm(from.def))))
                } catch {}
            }
            for (const [at, from] of writers.entries())
                for (let k = 1; k <= MEET_SAMPLES; k++) {
                    let value: unknown
                    try {
                        value = absentUndefined(
                            arbitraryOf(from, rngFrom(k), 3),
                        )
                    } catch {
                        continue
                    }
                    const attribute = from.encode(value as never)
                    if (failed(attribute)) continue
                    if (at < 2)
                        push('write', value, attribute as AttributeValue)
                    const [l, r] = [left, right].map((c) =>
                        c.decode(attribute as never),
                    )
                    if (failed(l) || failed(r) || !isDeepStrictEqual(l, r))
                        continue
                    push(
                        'read',
                        absentUndefined(l),
                        attribute as AttributeValue,
                    )
                }
        }
    }
    return covers
}

/** A bound with no function yet: the printer names each closure and each adapter it meets. */
const unbound = () => ({
    closures: new Map<unknown, string>(),
    adapters: new Map<unknown, string>(),
})

/**
 * **The fit rows of the pool**: each pair in both orders, with the verdict of `fits` of the option
 * against the pattern, and the value that a draw from the option writes. A row where `fits` says
 * yes states that the model's opened pattern writes the value, and the sample finds no value that
 * the opened pattern refuses where `fits` says yes: a refusal there is a failure of the row. A row
 * where `fits` says no is a witness only where `src/` itself refuses the value through the opened
 * pattern, so the kernel checks that the model refuses the same value. A term with a refinement
 * states no row, for the reason of {@link meetCoversOf}. A term with a cycle states its rows: the
 * kernel and the `#eval` of the fit module read a cycle within the time of the other modules. A
 * pair with the adapter of a caller states a walk row where `fits` says yes, because the evaluation
 * runs the adapter and the model names none.
 */
const fitRowsOf = (
    pairs: readonly FitPair[],
): { readonly fits: FitRow[]; readonly walks: WalkRow[] } => {
    const rows: FitRow[] = []
    const walks: WalkRow[] = []
    const seen = new Set<string>()
    const emits = (f: () => unknown): boolean => {
        try {
            f()
            return true
        } catch (error) {
            if (!(error instanceof LeanUnemittable)) throw error
            drop(`fit: ${error.reason}`)
            return false
        }
    }
    for (const p of pairs) {
        const orders =
            p.left.def === p.right.def
                ? ([[p.left, p.right, 'lr']] as const)
                : ([
                      [p.left, p.right, 'lr'],
                      [p.right, p.left, 'rl'],
                  ] as const)
        for (const [option, pattern, order] of orders) {
            const name = `${p.name}_${order}`
            const two = [option, pattern]
            if (
                two.some(
                    (c) =>
                        'mark' in c.def ||
                        [...reachable(c.def)].some((t) => t.kind === 'refine'),
                )
            ) {
                drop('fit: a refinement, the stated limit')
                continue
            }
            const opening = opened(termOf(pattern))
            const holds = fits(termOf(option), termOf(pattern))
            // the evaluation of a row runs the adapter of a `held`, and the table of the model
            // names no function for a caller's generator: the pair states the walk alone
            if (
                two.some((c) =>
                    [...reachable(c.def)].some(
                        (t) => t.kind === 'held' && t.via !== 'decimalText',
                    ),
                )
            ) {
                if (!holds) {
                    drop(
                        'fit: a `held` whose adapter the model does not name, refused',
                    )
                } else if (
                    emits(() => {
                        const bound = unbound()
                        leanClosedOf(option, name, bound)
                        leanClosedOfTerm(opening, name, bound)
                    })
                ) {
                    walks.push({
                        name,
                        option: termOf(option),
                        pattern: opening,
                        holds,
                    })
                }
                continue
            }
            // the opened pattern may have no codec: a refusal states no witness
            const refuses = (() => {
                try {
                    return codecOfTerm<unknown, AttributeValue>(opening)
                } catch {
                    return undefined
                }
            })()
            const printed: string[] = []
            if (
                !emits(() => {
                    const bound = unbound()
                    printed.push(leanClosedOf(option, name, bound))
                    printed.push(leanClosedOfTerm(opening, name, bound))
                })
            )
                continue
            for (let k = 1; k <= FIT_SAMPLES; k++) {
                let value: unknown
                try {
                    value = absentUndefined(arbitraryOf(option, rngFrom(k), 3))
                } catch {
                    continue
                }
                const attribute = option.encode(value as never)
                if (failed(attribute)) continue
                if (
                    !holds &&
                    (refuses === undefined ||
                        !failed(refuses.encode(value as never)))
                ) {
                    continue
                }
                let row = ''
                if (
                    !emits(() => {
                        row = `${leanValueOf(value)} ${leanAttrOf(attribute as AttributeValue)} ${holds}`
                    })
                )
                    continue
                const key = `${printed.join('|')}|${row}`
                if (seen.has(key)) continue
                seen.add(key)
                rows.push({
                    name: `${name}_${tag(key)}`,
                    option,
                    pattern: opening,
                    value,
                    attribute: attribute as AttributeValue,
                    holds,
                })
            }
        }
    }
    return { fits: rows, walks }
}

/**
 * **The meets of two older readings, at the top and below a field.** The pool draws an older form
 * as a `held` of `binary` with a constant answer, so two factors seldom read one older pair to one
 * value. Here both factors read `N 1` to "1", which both current forms write, so the read rows
 * reach an older pair. The pairs reach the meet rows only.
 */
const olderMeets: readonly Pick<PoolPair, 'name' | 'left' | 'right'>[] =
    (() => {
        const aged = (current: AnyCodec): AnyCodec =>
            erase(
                (
                    legacy as (o: {
                        current: AnyCodec
                        older: AnyCodec
                    }) => AnyCodec
                )({ current, older: decimal('1') as AnyCodec }),
            )
        const [x, y] = [aged(string('1', 'x')), aged(string('1', 'y'))]
        return [
            { name: 'older_two', left: x, right: y },
            {
                name: 'older_field',
                left: erase(object({ r: x })),
                right: erase(object({ r: y })),
            },
        ]
    })()

/** The files that the gate elaborates, by name, from one build of the pool. */
const poolModules = (
    perSeed: ReturnType<typeof buildPool>,
): readonly (readonly [string, string])[] => [
    [
        '.pool.disjoints.lean',
        leanDisjointRowModule(perSeed.flatMap((one) => one.disjoints)),
    ],
    [
        '.pool.separations.lean',
        leanSeparationRowModule(
            perSeed.flatMap((one) => one.separations),
            'pool',
        ),
    ],
    ...leanSliceModules(
        [...perSeed.flatMap((one) => one.walks), ...fixedSlices()],
        4,
    ).map((text, i) => [`.pool.slices${i}.lean`, text] as const),
    ...leanPathModules(
        [
            ...perSeed.flatMap((one) => one.paths),
            recursiveNarrowing(),
            cycleMember(),
            legacyClause(),
            nestedClause(),
        ],
        4,
    ).map((text, i) => [`.pool.paths${i}.lean`, text] as const),
    [
        '.pool.guards.lean',
        leanFormerGuardModule(perSeed.flatMap((one) => one.guards)),
    ],
    [
        '.pool.fits.lean',
        ((rows) => leanFitModule(rows.fits, rows.walks))(
            fitRowsOf([...perSeed.flatMap((one) => one.pairs), ...splits]),
        ),
    ],
    [
        '.pool.meets.lean',
        leanMeetCoverModule(
            meetCoversOf([
                ...perSeed.flatMap((one) => one.pairs),
                ...olderMeets,
            ]),
        ),
    ],
]

// A spec that computes the vectors of the gate runs where `EMIT_LEAN_REFUSALS` is set: the gate emit and the CI gate set it.
const emitOnly = it.skipIf(!process.env.EMIT_LEAN_REFUSALS)

describe('the generated pool, against the model', () => {
    const perSeed = buildPool()
    const pairs = perSeed.flatMap((one) => one.pairs)
    // The pool is one value, so the files of the pool are one value: each test reads the same files.
    let typed: ReturnType<typeof typeVectorFiles> | undefined
    const typeVectors = () =>
        (typed ??= typeVectorFiles({
            slices: [
                ...perSeed.flatMap((one) => one.slices),
                ...typeOnlySlices,
                presenceAndHolds,
                ...refObjects,
            ],
            paths: [
                ...perSeed.flatMap((one) => one.paths),
                nestedClause(),
                callerClause(),
            ],
            meets: [...pairs, ...typeOnlyMeets],
            foreign: typeOnlyForeign,
            clauses: clauseVocabulary,
        }))
    const typeFiles = () => typeVectors().files

    /**
     * **The item reading and the slice are functions of the term.** The codec that `codecOfTerm`
     * builds from the term of a pool codec, and from a copy of the term, reads each drawn value as
     * the pool codec reads it, and keeps the same term under each clause. A refusal must be the
     * same refusal. The copy shares each `ref`, and a dissection keeps its key set in the builder,
     * so the copy of a dissection is a plain union and the copy check skips it.
     */
    it('reads an item and slices from the term of the codec alone', () => {
        const outcome = (run: () => unknown): unknown => {
            try {
                const out = run()
                return failed(out) ? `refused: ${out.message}` : out
            } catch (error) {
                return `throws: ${error instanceof Error ? error.message : String(error)}`
            }
        }
        const same = (a: unknown, b: unknown): boolean =>
            typeof a === 'string' || typeof b === 'string'
                ? a === b
                : structuralEquals(a, b)
        const copied = new Map<object, unknown>()
        const copy = (t: unknown): unknown => {
            if (typeof t !== 'object' || t === null) return t
            if (
                Object.getPrototypeOf(t) !== Object.prototype &&
                !Array.isArray(t)
            )
                return t
            if ((t as Term).kind === 'ref') return t
            const known = copied.get(t)
            if (known) return known
            const out: Record<string, unknown> = Array.isArray(t)
                ? ([] as unknown as Record<string, unknown>)
                : {}
            copied.set(t, out)
            for (const [k, v] of Object.entries(t)) out[k] = copy(v)
            return out
        }
        const codecs = new Set([
            ...pairs.flatMap((p) => [p.left, p.right]),
            ...perSeed.flatMap((one) => one.slices.map((s) => erase(s.codec))),
        ])
        const rng = rngFrom(20261022)
        const counts = { codecs: 0, copies: 0, values: 0, clauses: 0 }
        const differs: string[] = []
        const compare = (c: AnyCodec, rebuilt: AnyCodec, label: string) => {
            const def = c.def as Term
            const mine = outcome(() => item(c as never))
            const theirs = outcome(() => item(rebuilt as never))
            if (typeof mine === 'string' || typeof theirs === 'string') {
                if (mine !== theirs)
                    differs.push(`${label} reading: ${mine} | ${theirs}`)
                return
            }
            const [a, b] = [mine, theirs] as {
                encode: (v: unknown) => unknown
                decode: (i: unknown) => unknown
            }[]
            for (let k = 0; k < 4; k++) {
                const value = outcome(() => arbitraryOf(c, rng, 2))
                if (typeof value === 'string') continue
                const wa = outcome(() => a?.encode(value))
                const wb = outcome(() => b?.encode(value))
                if (!same(wa, wb)) differs.push(`${label} encode`)
                if (typeof wa === 'string') continue
                if (
                    !same(
                        outcome(() => a?.decode(wa)),
                        outcome(() => b?.decode(wa)),
                    )
                )
                    differs.push(`${label} decode`)
                counts.values++
            }
            const options = def.kind === 'union' ? def.options : [def]
            const keys = new Set(
                options.flatMap((t) =>
                    t.kind === 'object' ? Object.keys(t.body.fields) : [],
                ),
            )
            for (const key of keys) {
                for (const make of clauseVocabulary) {
                    const pattern = object({ [key]: make() })
                    const x = outcome(() =>
                        termOf(extract(c as never, pattern as never)),
                    )
                    const y = outcome(() =>
                        termOf(extract(rebuilt as never, pattern as never)),
                    )
                    const agree =
                        typeof x === 'string' || typeof y === 'string'
                            ? x === y
                            : sameTerm(x as Term, y as Term)
                    if (!agree) differs.push(`${label} slice at ${key}`)
                    counts.clauses++
                }
            }
        }
        for (const c of codecs) {
            const def = c.def
            if (def.kind !== 'object' && def.kind !== 'union') continue
            counts.codecs++
            compare(c, codecOfTerm(termOf(c)) as AnyCodec, 'term')
            const reading = outcome(() => item(c as never))
            if (
                typeof reading === 'object' &&
                reading !== null &&
                'keys' in reading
            )
                continue
            counts.copies++
            compare(c, codecOfTerm(copy(def) as Term) as AnyCodec, 'copy')
        }
        expect(differs).toEqual([])
        expect(counts.values).toBeGreaterThan(0)
        expect(counts.clauses).toBeGreaterThan(0)
        console.log(`term readings: ${JSON.stringify(counts)}`)
    })

    /**
     * **The counts pin the pool, deliberately.** The pool depends on the seed alone, so a count
     * moves only when the draw, a constructor, or the emitter changes. Look at the move.
     *
     * A scope binds no slot of a fragment, so a fragment of a refused scope stays an open term,
     * and the pool drops each pair over such a fragment as an open fragment. At these seeds, three
     * draws of a recursive union put an older reader beside a list that reads the union, and the
     * scope refuses the two options as not shown compatible.
     */
    it('draws a pool that depends on the seed alone', () => {
        expect({
            seeds: perSeed.map((one) => ({
                seed: one.seed,
                pairs: one.pairs.length,
                disjoints: one.disjoints.length,
                separations: one.separations.length,
                slices: one.slices.length,
                clauses: one.slices.reduce((n, s) => n + s.clauses.length, 0),
                assignments: one.slices.filter((s) => s.keys?.length).length,
                guards: one.guards.length,
                codecsPathed: one.paths.length,
                paths: one.paths.reduce(
                    (n, v) => n + v.paths.filter(plainPath).length,
                    0,
                ),
                whenPaths: one.paths.reduce(
                    (n, v) => n + v.paths.filter((p) => !plainPath(p)).length,
                    0,
                ),
                dropPaths: one.paths.reduce(
                    (n, v) => n + (v.drops?.length ?? 0),
                    0,
                ),
            })),
            dropped: Object.fromEntries([...dropped].sort()),
        }).toMatchInlineSnapshot(`
          {
            "dropped": {
              "a constructor refused the draw": 76,
              "path: an open fragment: a thunk names a codec not yet declared, so the term has no scoped form": 63,
              "slice term: an open fragment: a thunk names a codec not yet declared, so the term has no scoped form": 25,
              "slice: the slice narrows an option itself, as an optional field that the clause pins becomes required, and the row states only whole options": 2,
              "term: an open fragment: a thunk names a codec not yet declared, so the term has no scoped form": 484,
            },
            "seeds": [
              {
                "assignments": 18,
                "clauses": 5744,
                "codecsPathed": 234,
                "disjoints": 1102,
                "dropPaths": 5089,
                "guards": 0,
                "pairs": 1102,
                "paths": 2021,
                "seed": 20261004,
                "separations": 1102,
                "slices": 109,
                "whenPaths": 6439,
              },
              {
                "assignments": 25,
                "clauses": 6545,
                "codecsPathed": 179,
                "disjoints": 1133,
                "dropPaths": 4356,
                "guards": 0,
                "pairs": 1133,
                "paths": 1745,
                "seed": 1,
                "separations": 1133,
                "slices": 108,
                "whenPaths": 6215,
              },
              {
                "assignments": 35,
                "clauses": 6885,
                "codecsPathed": 178,
                "disjoints": 1106,
                "dropPaths": 6047,
                "guards": 0,
                "pairs": 1106,
                "paths": 1723,
                "seed": 4,
                "separations": 1106,
                "slices": 117,
                "whenPaths": 7687,
              },
            ],
          }
        `)
    })

    /**
     * **The pool is stable under a refusal.** A refused draw removes the rows that name the draw
     * or hold a pair of it, and moves no other id. Each draw and each slot of a partner read a
     * stream of their own, and each name is a function of the draw and the slot or of the content,
     * so a pass that makes a constructor refuse a codec changes the pool where that codec is, and
     * nowhere else. The law makes six draws refuse in every seed.
     *
     * A slot that lands on a refused draw picks again, so a refusal changes the slots that landed
     * on the draw, and no other slot. The pairs show that. The rows are compared with no second
     * pick, where a slot that lands on a refused draw is empty: each id of the pool with the
     * refusal is an id of the pool without it.
     */
    emitOnly(
        'moves no id outside the draws that refuse, when a draw refuses',
        () => {
            const kernelIds = (
                modules: readonly (readonly [string, string])[],
            ) =>
                new Set(
                    modules.flatMap(([file, text]) =>
                        [
                            ...text.matchAll(
                                /^(?:theorem (\S+)|  \("([^"]+)")/gm,
                            ),
                        ].map(
                            (m) =>
                                // the modules of one split share one name space: a vector moves between files
                                `${file.replace(/\d+\.lean$/, '')}|${m[1] ?? m[2]}`,
                        ),
                    ),
                )
            const typeIds = (
                seeds: ReturnType<typeof buildPool>,
            ): Set<string> => {
                const { files } = typeVectorFiles({
                    slices: [
                        ...seeds.flatMap((one) => one.slices),
                        ...typeOnlySlices,
                        presenceAndHolds,
                        ...refObjects,
                    ],
                    paths: [
                        ...seeds.flatMap((one) => one.paths),
                        nestedClause(),
                        callerClause(),
                    ],
                    meets: [
                        ...seeds.flatMap((one) => one.pairs),
                        ...typeOnlyMeets,
                    ],
                    foreign: typeOnlyForeign,
                    clauses: clauseVocabulary,
                })
                const rows: readonly { readonly id: string }[] = JSON.parse(
                    files.find(([file]) => file === 'rows.json')?.[1] ?? '[]',
                )
                return new Set(rows.map((row) => row.id))
            }
            const idsOf = (seeds: ReturnType<typeof buildPool>) => [
                ...kernelIds(poolModules(seeds)),
                ...typeIds(seeds),
            ]
            const drawn = new Set(pairs.flatMap((pair) => pair.draws))
            // three draws spread over the seed, and draws that declare a union, so that a slice goes too
            const declaring = pairs
                .filter((pair) => pair.name.includes('_d'))
                .flatMap((pair) => pair.draws)
            const refuse = new Set([
                ...[10, 60, 120].map(
                    (from) => [...drawn].find((i) => i >= from) as number,
                ),
                ...[0, 5, 10, 15, 20, 25, 30, 35].map(
                    (at) => declaring[at] as number,
                ),
            ])
            const held = (pair: PoolPair) =>
                pair.draws.some((d) => refuse.has(d))
            const build = (refusing: ReadonlySet<number>, picks: number) => {
                refusedDraws = refusing
                TRIES = picks
                try {
                    return buildPool()
                } finally {
                    refusedDraws = new Set()
                    TRIES = 8
                }
            }
            const plain = [...dropped]
            try {
                // the slots: a pair that changes holds a refused draw, and its slot picked one
                const after = build(refuse, 8).flatMap((one) => one.pairs)
                const named = new Map(after.map((pair) => [pair.name, pair]))
                const slots = { kept: 0, repicked: 0, lost: 0, gained: 0 }
                for (const before of pairs) {
                    const now = named.get(before.name)
                    if (now === undefined) {
                        expect(held(before), before.name).toBe(true)
                        slots.lost++
                    } else if (now.draws.join() === before.draws.join())
                        slots.kept++
                    else {
                        expect(held(before), before.name).toBe(true)
                        expect(
                            now.tried.some((d) => refuse.has(d)),
                            before.name,
                        ).toBe(true)
                        slots.repicked++
                    }
                }
                const known = new Set(pairs.map((pair) => pair.name))
                for (const now of after)
                    if (!known.has(now.name)) {
                        expect(
                            now.tried.some((d) => refuse.has(d)),
                            now.name,
                        ).toBe(true)
                        slots.gained++
                    }
                // the rows, with no second pick
                const baseSeeds = build(new Set(), 1)
                const base = new Set(idsOf(baseSeeds))
                const rest = new Set(idsOf(build(refuse, 1)))
                const moved = [...rest].filter((id) => !base.has(id))
                const removed = [...base].filter((id) => !rest.has(id))
                const byName = new Map(
                    baseSeeds
                        .flatMap((one) => one.pairs)
                        .map((pair) => [pair.name, pair]),
                )
                const pairOf = (id: string) => {
                    const parts = (id.split('|')[1] ?? '').split('_')
                    for (let n = parts.length; n >= 3; n--) {
                        const found = byName.get(parts.slice(0, n).join('_'))
                        if (found !== undefined) return found
                    }
                    return undefined
                }
                const named_ = removed.filter((id) => pairOf(id) !== undefined)
                for (const id of named_) {
                    const pair = pairOf(id)
                    expect(pair !== undefined && held(pair), id).toBe(true)
                }
                // a name that holds a running count shifts under a refusal, and a refusal that
                // removes the last vector leaves every other name in the pool: the form of the name
                // is the witness
                expect(
                    [...base].filter((id) =>
                        /\|(?:(?:slice|row)_\d+_\d{1,5}(?:_.*)?|path_\d{1,5})$/.test(
                            id,
                        ),
                    ),
                ).toEqual([])
                expect(moved).toEqual([])
                expect({
                    slots,
                    removed: removed.length,
                    removedNamedRows: named_.length,
                    removedSlices: removed.filter((id) =>
                        id.startsWith('.pool.slices|'),
                    ).length,
                }).toEqual({
                    slots: { kept: 2952, repicked: 140, lost: 249, gained: 9 },
                    removed: 49709,
                    removedNamedRows: 140,
                    removedSlices: 4764,
                })
            } finally {
                dropped.clear()
                for (const [why, n] of plain) dropped.set(why, n)
            }
        },
    )

    /**
     * **A union that the host accepts has a warrant that the model proves.** A pair reaches the
     * separation emitter only after its terms print, so the emitter refuses a pair for two reasons:
     * the union is an open fragment, which the scope decides, or the host accepted the pair where
     * the model's decision refuses it. The second must not occur.
     */
    it('accepts no pair on a warrant that the model does not prove', () => {
        expect(
            [...dropped.keys()].filter(
                (why) =>
                    why.startsWith('separation: ') &&
                    !why.includes('the host decides the pair at the scope'),
            ),
        ).toEqual([])
    })

    /**
     * **Codecs that print one term get one host verdict.** The emitter prints a thunk that closes no
     * cycle as its body, and the model reads only the printed term, so it gives both codecs one
     * verdict. Each check above compares one codec with the model; this compares two codecs with
     * each other, and needs no kernel.
     */
    it('gives one host verdict to the codecs that print one term', () => {
        const { disagreements, pairGroups, termGroups } =
            samePrintDisagreements(pairs)
        expect(disagreements).toEqual([])
        expect(pairGroups).toBeGreaterThan(0)
        expect(termGroups).toBeGreaterThan(0)
    })

    /**
     * **A leaf or a tag behind a thunk changes no host verdict.** The same seeds build the pool
     * again with each leaf and each tag literal behind a thunk that closes no cycle. Each term prints
     * the same, so each emitted file and each drop must be the same: a difference is a host reader
     * that stops at a thunk where the model reads the term.
     *
     * **The decision of `at` is the same too.** The path rows of the two spellings are compared by
     * decision, and each difference is counted by its two decisions. The model reads one term in
     * both spellings, so a difference is a reader of `at` that stops at a thunk.
     */
    it('builds the same pool when each leaf and tag sits behind a thunk', () => {
        const plain = [...dropped]
        const withoutPaths = (seeds: ReturnType<typeof buildPool>) =>
            poolModules(seeds.map((one) => ({ ...one, paths: [] })))
        const before = withoutPaths(perSeed)
        const decidedBefore = decisionsOf(perSeed)
        dropped.clear()
        thunked = true
        let wrapped: readonly (readonly [string, string])[]
        let wrappedDrops: [string, number][]
        let decidedWrapped: ReadonlyMap<string, string>
        try {
            const seeds = buildPool()
            wrappedDrops = [...dropped]
            wrapped = withoutPaths(seeds)
            decidedWrapped = decisionsOf(seeds)
        } finally {
            thunked = false
            dropped.clear()
            for (const [why, n] of plain) dropped.set(why, n)
        }
        const firstDifference = (a: string, b: string) => {
            const [x, y] = [a.split('\n'), b.split('\n')]
            const at = x.findIndex((line, i) => line !== y[i])
            return at === -1 && x.length === y.length
                ? 'same'
                : `line ${at + 1}: ${x[at]?.slice(0, 160)} / ${y[at]?.slice(0, 160)}`
        }
        expect(
            wrapped.map(([file, text], i) => [
                file,
                firstDifference(before[i]?.[1] ?? '', text),
            ]),
        ).toEqual(before.map(([file]) => [file, 'same']))
        const notPath = ([why]: [string, number]) => !why.startsWith('path: ')
        expect(wrappedDrops.filter(notPath).sort()).toEqual(
            plain.filter(notPath).sort(),
        )
        const changed = new Map<string, number>()
        for (const [key, kind] of decidedBefore) {
            const other = decidedWrapped.get(key)
            if (other === undefined || other === kind) continue
            const move = `${kind} -> ${other}`
            changed.set(move, (changed.get(move) ?? 0) + 1)
        }
        expect(Object.fromEntries([...changed].sort())).toEqual({})
    })

    /**
     * **Narrowing at a recursive union decides each option as at any union.** Each option prints as
     * a closed codec of its own, so the row reads `narrowC` over the options. The run time keeps the
     * option of `leaf` and resolves `v` to `string`, and the row states that frontier, which the
     * kernel checks in the path module.
     */
    it('narrows at a recursive union as at any union, and the row states the decision of the run time', () => {
        const one = recursiveNarrowing()
        expect(unionAt(hostAt(one.codec, ['n']))).toBe(true)
        const [leaf] = one.paths
        const decided = leaf && hostAt(one.codec, leaf)
        expect(
            decided?.kind === 'resolved' && !('mark' in decided.codec.def)
                ? kindName(decided.codec.def)
                : decided?.kind,
        ).toBe('string')
        const printed = leanPath(one)
        expect(printed).toContain('NarrowRowsC')
        expect(printed).toContain('([.name "v"], .resolved')
    })

    /**
     * **A pair over an open fragment states no row**: a scope judges the closed copy of the union,
     * so the host decides nothing on the pair. The scoped print refuses an open fragment, so no such
     * pair enters the pool, and the refusal is asserted on a pair that reads `ref('undeclared')`.
     */
    it('refuses a pair over an open fragment', () => {
        expect(() =>
            separationForm({
                name: 'open',
                left: erase(array(undeclared)),
                right: erase(string),
            }),
        ).toThrow(/no scope binds/)
    })

    emitOnly('emits the kernel vectors for the gate', () => {
        const modules = poolModules(perSeed)
        if (process.env.EMIT_LEAN_REFUSALS) {
            const formal = join(process.cwd(), 'formal')
            for (const [file, text] of modules)
                writeFileSync(join(formal, file), text)
        }
        expect(modules.map(([file]) => file)).toEqual([
            '.pool.disjoints.lean',
            '.pool.separations.lean',
            '.pool.slices0.lean',
            '.pool.slices1.lean',
            '.pool.slices2.lean',
            '.pool.slices3.lean',
            '.pool.paths0.lean',
            '.pool.paths1.lean',
            '.pool.paths2.lean',
            '.pool.paths3.lean',
            '.pool.guards.lean',
            '.pool.fits.lean',
            '.pool.meets.lean',
        ])
    })

    /**
     * **The site of a refused path is the first prefix where the walk gives none.** The model's
     * fold gives none where a segment has no answer, which is the kind `vacant` or `refused`. The
     * row states the column of that hop. A path of the kind `ambiguous` or `someVariants` has a
     * frontier and refuses on use, so the whole tuple is the site. A prefix of those kinds is no
     * site: the path `u.k.z` is ambiguous at `u.k` and gives none at `z`. A clause adds no
     * segment: a clause that keeps no option gives the bottom, and the next segment is the site. The
     * row has no directive, so the one compile of the program gives the verdict and the first error.
     */
    it('puts the error of a refused path at the first prefix where the walk gives none, and at the whole path where the path refuses on use', () => {
        const codec = erase(
            object({
                a: string,
                u: union([
                    object({ k: string('x'), n: string }),
                    object({ k: string('y'), n: string }),
                ]),
            }),
        )
        const paths: (readonly PathStep[])[] = [
            ['a', 'a'],
            ['u', 'k'],
            ['u', 'k', 'z'],
            ['u', { narrow: object({ k: string('z') }) }, 'n'],
        ]
        const { files } = typeVectorFiles({
            slices: [],
            paths: [{ name: 'path_site', codec, paths }],
            meets: [],
            foreign: [],
            clauses: [],
        })
        const text = (name: string) =>
            files.find(([file]) => file === name)?.[1] ?? ''
        const rows: readonly {
            readonly id: string
            readonly file: string
            readonly line: number
            readonly hop?: number
            readonly bare?: boolean
        }[] = JSON.parse(text('rows.json'))
        const sited = rows
            .filter((row) => row.id.startsWith('path|refuse|'))
            .map((row) => {
                const lines = text(row.file).split('\n')
                return {
                    call: row.id
                        .split('|')
                        .slice(3)
                        .join('|')
                        .replace(/C\.\w+/, 'C.w'),
                    site: (lines[row.line - 1] ?? '').slice((row.hop ?? 1) - 1),
                    directive:
                        lines[row.line - 2]?.includes('@ts-expect-error'),
                    bare: row.bare,
                }
            })
        expect(sited).toEqual([
            {
                call: 'at(C.w, ["r", "a", "a"])',
                site: '"a"])',
                directive: false,
                bare: true,
            },
            {
                call: 'at(C.w, ["r", "u", "k"])',
                site: '["r", "u", "k"])',
                directive: false,
                bare: true,
            },
            {
                call: 'at(C.w, ["r", "u", "k", "z"])',
                site: '"z"])',
                directive: false,
                bare: true,
            },
            {
                call: 'at(narrow(at(C.w, ["r", "u"]), object({ k: string("z") })), ["n"])',
                site: '"n"])',
                directive: false,
                bare: true,
            },
        ])
    })

    emitOnly(
        'states a value that a slice keeps as an accept row and a value that it refuses as a refuse row, for a member whose drawn values lie on both sides of the narrowing',
        () => {
            const rows: readonly {
                readonly id: string
                readonly after?: unknown
            }[] = JSON.parse(
                typeFiles().find(([file]) => file === 'rows.json')?.[1] ?? '[]',
            )
            const values = rows.filter((row) => row.id.startsWith('value|'))
            const members = new Set(
                values.map((row) =>
                    row.id
                        .replace(/ value \d+$/, '')
                        .split('|')
                        .slice(2)
                        .join('|'),
                ),
            )
            expect({
                accept: values.filter((row) =>
                    row.id.startsWith('value|accept|'),
                ).length,
                refuse: values.filter((row) =>
                    row.id.startsWith('value|refuse|'),
                ).length,
                members: members.size,
                // the extract of the recursive union entry: the type refuses the value that the run time keeps
                recursiveEntryAccept: values.filter(
                    (row) =>
                        row.id.startsWith('value|accept|') &&
                        row.id.includes(
                            'kids: object({ kind: string("leaf") })',
                        ),
                ).length,
                // each value row reads the call row of its slice
                withoutAfter: values.filter((row) => row.after === undefined)
                    .length,
            }).toEqual({
                accept: 326,
                refuse: 2519,
                members: 149,
                recursiveEntryAccept: 4,
                withoutAfter: 0,
            })
        },
    )

    emitOnly(
        'holds one row for each entry of the defects document that the pool reaches: a recursive union entry, two adapters of one type, an object with a rest, a number tag, and a path below two options with a function of a caller',
        () => {
            const rows: readonly {
                readonly id: string
                readonly after?: string | readonly string[]
            }[] = JSON.parse(
                typeFiles().find(([file]) => file === 'rows.json')?.[1] ?? '[]',
            )
            const ids = rows.map((row) => row.id)
            const dissection = 'declaration|accept|cd0b8f25da|dissection size'
            const holding = (text: string) =>
                ids.filter((id) => id.includes(text)).length
            expect({
                // a union slot of refs below the field of a pattern, with a recursive union entry
                recursiveEntry: holding(
                    'kids: object({ kind: string("leaf") })',
                ),
                // two held parts with distinct functions and one type: the meet that the run time refuses
                meetRefuse: ids.filter((id) => id.startsWith('meet|refuse|'))
                    .length,
                // an object with a rest and a value at an undeclared name
                rest: holding('Decoded of the codec = { a: "x", c: "y" }'),
                // the line of a union with a discriminator at a number tag and a text tag of one text
                numberTag: holding('cd0b8f25da|dissection size'),
                // a row of a root that the type refuses reads the line of the root, so it has no verdict
                readersOfTheNumberTag: rows.filter((row) =>
                    [row.after ?? []].flat(2).includes(dissection),
                ).length,
                // a clause below a union of two options that hold one function of a caller
                callerClause: holding(
                    '["r", "op"]), object({ x: string })), [])',
                ),
            }).toEqual({
                recursiveEntry: 20,
                meetRefuse: 4,
                rest: 1,
                numberTag: 1,
                readersOfTheNumberTag: 648,
                callerClause: 4,
            })
        },
    )

    const writeTypeFiles = (): string => {
        const types = join(process.cwd(), 'formal', '.pool.types')
        // the count of programs follows the pool, and the bridge compiles each program it finds
        rmSync(types, { recursive: true, force: true })
        mkdirSync(types, { recursive: true })
        for (const [file, text] of typeFiles())
            writeFileSync(join(types, file), text)
        return types
    }

    /**
     * **The printed codecs build at run time, as the pool built them.** Each adapter and predicate of
     * a caller prints as the call of `alphabet.ts` that made it, so node builds each codec of the
     * file, a `fill` that writes its value through an adapter included. The run time and the type
     * checker then read one source text.
     *
     * Each constant that node builds is the term that the printer read, by `sameTerm`: each `ref` is
     * its target, so a scope that draws the graph another way spells the same term. A printed
     * function is a new object, so the law reads caller code by a relation. Library code is the same
     * object. Code that `alphabet.ts` made matches code of the same call. Each function matches one
     * function, the same one at each place, so the printed source shares an adapter where the pool
     * shares it. A wrapper holds the root in an item, and an adapter and a sample declare no codec.
     */
    emitOnly(
        'the printed codecs build at run time, as the pool built them',
        async () => {
            const types = writeTypeFiles()
            const built: Record<string, unknown> = await import(
                join(types, 'codecs.ts')
            )
            const pairs = new Map<unknown, unknown>()
            const images = new Set<unknown>()
            const code: SameCode = (pooled, printed) => {
                if (pooled === printed) return true
                if (pooled === undefined || printed === undefined) return false
                const call = callOf(pooled)?.('O', 'I')
                if (call !== callOf(printed)?.('O', 'I')) return false
                const known = pairs.get(pooled)
                if (known !== undefined) return known === printed
                if (images.has(printed)) return false
                pairs.set(pooled, printed)
                images.add(printed)
                return true
            }
            const noCodec = new Set(['wrapper', 'adapter', 'sample'])
            const read = typeVectors().declarations.flatMap((d) =>
                d.term === undefined || noCodec.has(d.kind)
                    ? []
                    : [{ ...d, term: d.term }],
            )
            const differ = read.flatMap((d) => {
                const name = /^export const (\w+) = /.exec(d.line)?.[1]
                const codec = name === undefined ? undefined : built[name]
                const isCodec =
                    (typeof codec === 'object' ||
                        typeof codec === 'function') &&
                    codec !== null &&
                    'def' in codec
                return isCodec && sameTerm(d.term, erase(codec).def, code)
                    ? []
                    : [`${d.kind}: ${d.line}`]
            })
            expect({ read: read.length > 1000, differ }).toEqual({
                read: true,
                differ: [],
            })
        },
    )

    /**
     * **The type of a slice and of a path states the decision of the run time.** Each check is one
     * decision of the run time, put to the type checker. The gate compiles the files and holds the
     * set of disagreements to its list. The printer throws at a root that it cannot print, so no
     * root leaves the check in silence.
     */
    emitOnly('emits the type vectors for the gate', () => {
        const files = typeFiles()
        if (process.env.EMIT_LEAN_REFUSALS) writeTypeFiles()
        // a resolved path row has a `decoded` row, but where the codec draws no value
        const rows: readonly { readonly id: string }[] = JSON.parse(
            files.find(([file]) => file === 'rows.json')?.[1] ?? '[]',
        )
        const rowsOf = (group: string, verdict = 'accept') =>
            rows.filter((row) => row.id.startsWith(`${group}|${verdict}|`))
                .length
        // a foreign value at a path: the decoded type of the codec at the path refuses it
        const pathForeign = rows.filter(
            (row) =>
                row.id.startsWith('decoded|refuse|') &&
                row.id.includes(' foreign '),
        ).length
        // an accepted path row is a resolved path, or the bottom of a clause that keeps no option
        expect({
            acceptedPathRows: rowsOf('path'),
            decodedRows: rowsOf('decoded'),
            foreignRows: rowsOf('decoded', 'refuse') - pathForeign,
            pathForeignRows: pathForeign,
        }).toEqual({
            acceptedPathRows: 36040,
            decodedRows: 21819,
            foreignRows: 7,
            pathForeignRows: 21100,
        })
        // the checker's time grows faster than the size of one program, so each kind of check goes
        // to programs of bounded size, numbered from 0, each with its configuration
        const names = files.map(([file]) => file)
        const programs = names.filter((f) =>
            /^(slices|paths|meets)\d+\.ts$/.test(f),
        )
        const numbered = (kind: string) =>
            programs
                .filter((f) => f.startsWith(kind))
                .map((f) => Number(f.slice(kind.length, -3)))
        expect({
            numbered: ['slices', 'paths', 'meets'].map((kind) =>
                numbered(kind).every((n, i) => n === i),
            ),
            configured: programs.every((f) =>
                names.includes(`tsconfig.${f.slice(0, -3)}.json`),
            ),
            others: names.filter(
                (f) => !programs.includes(f) && !f.startsWith('tsconfig.'),
            ),
            oversized: files
                .filter(([f]) => programs.includes(f))
                .filter(
                    ([, text]) => text.split('\n').length > 2 * PROGRAM_LINES,
                )
                .map(([f]) => f),
        }).toEqual({
            numbered: [true, true, true],
            configured: true,
            others: ['codecs.ts', 'rows.json'],
            oversized: [],
        })
    })
})

/**
 * **Fits is the order of the meet.** Over the pool pairs in both orders, `fits(o, P)` holds exactly
 * where the meet that reads `o` as written and `P` open is `o`. The order needs the written reading
 * of the option: a closed option holds no undeclared name, so it lies below a pattern that declares
 * an optional name that the option lacks. A pair whose meet refuses, or whose equivalence the
 * sample cannot decide, decides nothing.
 */
describe('fits is the order of the meet', () => {
    /**
     * Whether two terms hold one set of values: one term, or two codecs that write and read each
     * sampled value alike. `undefined` where the check cannot decide, as at a value that no side
     * writes. The first term samples first: the option is a pool term, and a recursive meet draws
     * slowly, so a difference that the option shows ends the check early.
     */
    const equivalent = (a: Term, b: Term): boolean | undefined => {
        if (sameTerm(a, b)) return true
        if (holdsNoValue(a) !== holdsNoValue(b)) return false
        const x = codecOfTerm<unknown, AttributeValue>(a)
        const y = codecOfTerm<unknown, AttributeValue>(b)
        for (const [one, other] of [
            [x, y],
            [y, x],
        ]) {
            if (one === undefined || other === undefined) return undefined
            try {
                checkEquivalent(one, other, { count: 20 })
            } catch (error) {
                return error instanceof Disagreement ? false : undefined
            }
        }
        return true
    }

    /**
     * **The stated limits.** A pair can disagree for one of three causes, and the test asserts the
     * cause of each pair that disagrees.
     *
     * - The refinement limit: the pattern holds a refinement, and the option holds no refinement of the
     *   same predicate over an inner term below the inner term of the pattern. The meet refines the
     *   option by the predicate, and the host cannot read the predicate, so `fits` answers no, and the
     *   sample finds no value that the predicate refuses.
     * - The closure limit: the option holds an older reading of a part of the pattern, and the meet
     *   holds that part of the pattern. The older reader of the pool returns a value that the
     *   current form cannot write, so the older reading holds the pairs of the current form and no
     *   other pair. An opaque function decides that, and the order cannot read it, so `fits`
     *   answers no.
     * - The sampler miss: an open option whose block holds a number, against a pattern that holds
     *   the optional name `m` at an object. The meet holds `m` at `never`, and the option holds `m`
     *   at its block. The sample draws no value at `m`, so a decode shows the difference.
     */
    it('holds fits exactly where the meet of the option as written and the pattern open is the option', () => {
        const rows = buildPool().flatMap((one) =>
            one.pairs.flatMap((pair) => [
                { key: `${pair.name} lr`, o: pair.left, p: pair.right },
                { key: `${pair.name} rl`, o: pair.right, p: pair.left },
            ]),
        )
        const disagree: string[] = []
        let decided = 0
        let sampledNo = 0
        for (const { key, o, p } of rows) {
            let kept: boolean | undefined
            let sampled = false
            try {
                const meet = termOf(meetOrdered(o, p))
                kept = equivalent(termOf(o), meet)
                sampled = holdsNoValue(termOf(o)) === holdsNoValue(meet)
            } catch {
                continue
            }
            if (kept === undefined) continue
            decided++
            if (sampled && !kept) sampledNo++
            if (fits(termOf(o), termOf(p)) !== kept) disagree.push(key)
        }
        expect(decided).toBeGreaterThan(rows.length / 2)
        // the sample decides no as well as yes: a check that never sees a disagreement decides no
        // only where one side holds no value
        expect(sampledNo).toBeGreaterThan(0)
        expect(disagree).toEqual([
            'pool_0_19_4 rl',
            'pool_0_19_7 rl',
            'pool_0_21_1 lr',
            'pool_0_34_1 lr',
            'pool_0_39_1 lr',
            'pool_0_60_6 rl',
            'pool_0_64_5 rl',
            'pool_0_78_3 rl',
            'pool_0_84_2 rl',
            'pool_0_90_0 rl',
            'pool_0_90_3 rl',
            'pool_0_94_3 lr',
            'pool_0_94_7 lr',
            'pool_0_133_4 lr',
            'pool_0_136_4 rl',
            'pool_0_m lr',
            'pool_0_d133_2 lr',
            'pool_1_4_1 lr',
            'pool_1_8_7 lr',
            'pool_1_16_6 rl',
            'pool_1_108_5 lr',
            'pool_1_141_7 rl',
            'pool_1_d8_1 lr',
            'pool_1_d142_0 rl',
            'pool_2_14_5 lr',
            'pool_2_34_6 rl',
            'pool_2_60_3 rl',
            'pool_2_126_1 rl',
        ])
        // each disagreement has one of the three stated causes, and a disagreement of a new class
        // fails here. A refinement in the pattern comes first, and a refinement in the option comes after the sampler miss. The sampler miss is a stored row that
        // the option reads and the meet refuses. A legacy in the option is the closure limit
        const holds = (root: unknown, kind: string): boolean => {
            const seen = new WeakSet<object>()
            const walk = (node: unknown): boolean => {
                if (typeof node !== 'object' || node === null) return false
                if (seen.has(node)) return false
                seen.add(node)
                if ((node as { kind?: unknown }).kind === kind) return true
                return Object.values(node).some(walk)
            }
            return walk(root)
        }
        // a row that the option reads where the name `m` is read by the open part of the option: the
        // second row leaves out the name `a`, which an option with a required `a` refuses
        const stored = [
            { M: { a: { N: '1' }, m: { N: '1' } } },
            { M: { m: { N: '1' } } },
            { M: { m: { S: 'a' } } },
            { M: { m: { NULL: true } } },
        ]
        const causeOf = (key: string): string => {
            const row = rows.find((one) => one.key === key)
            if (row === undefined) return 'no row'
            if (holds(termOf(row.p), 'refine')) return 'refinement'
            if (
                stored.some(
                    (one) =>
                        !failed(row.o.decode(one)) &&
                        failed(meetOrdered(row.o, row.p).decode(one)),
                )
            ) {
                return 'sampler miss'
            }
            // a refinement in the option: `fits` reads a refinement as undecidable and answers no.
            // Where the refinement lies over a term that holds no value, the option holds nothing
            // that the pattern lacks, and the meet and the sample agree on that
            if (holds(termOf(row.o), 'refine')) return 'refinement'
            return holds(termOf(row.o), 'legacy') ? 'closure' : 'no cause'
        }
        const causes = disagree.map(causeOf)
        expect(causes.filter((cause) => cause.startsWith('no '))).toEqual([])
        expect(causes.filter((cause) => cause === 'sampler miss')).toHaveLength(
            5,
        )
    })
})

/**
 * **The algebraic laws of `narrow` and of the meet**, over the pool. The model states each operation
 * as a relation of rows and values, and each law is a fact of that relation that the host must keep:
 *
 * - **`narrow` is idempotent**, and keeps what `extract` keeps. `narrow` keeps an option that the
 *   clause does not separate, and `extract` keeps an option that fits the clause, so `narrow` keeps
 *   more. The law is the inclusion.
 * - **The meet commutes.** `meet(a, b)` and `meet(b, a)` write and read one set of rows: one term,
 *   or two terms that agree on a sample.
 * - **The selections keep the laws of their adjoints.** `extract` is the right adjoint along the
 *   option map, so `extract` by the meet of two patterns keeps what both extractions keep, and a chain
 *   of two extractions keeps the same. `exclude` is its complement on the values of the codec. Two
 *   `narrow` steps keep what both steps keep. The join law of `narrow` has no form: a pattern of
 *   `narrow` is an object, and the join of two objects is a union.
 * - **The four selections form a square of opposition.** `drop` keeps the options that `narrow`
 *   drops, so every value lies in one of the two, and `drop` after `narrow` by one pattern keeps no
 *   value. A value that `drop` keeps lies outside the pattern, so `extract` keeps no such value, and
 *   `exclude` keeps each one.
 *
 * A law that skips every case proves nothing, so each asserts the number of cases that it decides
 * and pins the cases that it skips and the cases that it cannot decide. A pool change that moves a
 * count is a change of the draw, and it names itself.
 */
describe('the algebraic laws of narrow and of the meet, over the pool', () => {
    // built at the first law that runs, and not at collection: the draw writes the module state
    // that the first describe of this file reads, so a second build at collection would move it
    let built: ReturnType<typeof buildPool> | undefined
    const poolOf = () => {
        built ??= buildPool()
        return {
            pairs: built.flatMap((one) => one.pairs),
            slices: built.flatMap((one) => one.slices),
            paths: built.flatMap((one) => one.paths),
        }
    }
    const merge = meet as unknown as (a: AnyCodec, b: AnyCodec) => unknown
    /**
     * A term that the laws of the meet read: a term with a refinement states no row of the pool,
     * for the reason of {@link meetCoversOf}. A term with a cycle is out of these laws:
     * `checkEquivalent` samples a cycle, and on two pairs of the pool the sample settles no answer.
     */
    const stated = (c: AnyCodec): boolean =>
        !('mark' in c.def) &&
        ![...reachable(c.def)].some((t) => t.kind === 'refine') &&
        componentsOf([c.def as Term]).length === 0
    const shown = (value: unknown): string =>
        JSON.stringify(value, (_, x) =>
            typeof x === 'bigint' ? `${x}n` : x instanceof Set ? [...x] : x,
        )?.slice(0, 160) ?? 'undefined'
    const drawn = (codec: AnyCodec, seed: number): unknown | undefined => {
        try {
            return arbitraryOf(codec, rngFrom(seed), 3)
        } catch {
            return undefined
        }
    }

    it('narrow is idempotent, and keeps what extract keeps', () => {
        const { slices } = poolOf()
        const count = { slices: 0, unrooted: 0, values: 0, wider: 0 }
        const broken: string[] = []
        for (const s of slices) {
            const c = s.codec as AnyCodec
            let root: unknown
            try {
                root = item(c as never)
            } catch {
                count.unrooted++
                continue
            }
            for (const clause of s.clauses) {
                const pattern = erase(object(clause as never))
                let kept: AnyCodec
                let once: { encode: (v: unknown) => unknown }
                let twice: { encode: (v: unknown) => unknown }
                try {
                    kept = erase(extract(c as never, pattern as never))
                    once = (
                        narrow as never as (
                            l: unknown,
                            p: unknown,
                        ) => typeof once
                    )(
                        (
                            at as never as (
                                c: unknown,
                                p: readonly never[],
                            ) => unknown
                        )(root, []),
                        pattern,
                    )
                    twice = (
                        narrow as never as (
                            l: unknown,
                            p: unknown,
                        ) => typeof twice
                    )(once, pattern)
                } catch {
                    count.unrooted++
                    continue
                }
                count.slices++
                for (let seed = 1; seed <= 6; seed++) {
                    const value = drawn(c, seed)
                    if (value === undefined || failed(c.encode(value as never)))
                        continue
                    count.values++
                    const first = once.encode(value)
                    const second = twice.encode(value)
                    if (
                        failed(first) !== failed(second) ||
                        (!failed(first) && !structuralEquals(first, second))
                    ) {
                        broken.push(`${s.name} idempotent ${shown(value)}`)
                    }
                    const inKept = !failed(kept.encode(value as never))
                    if (inKept && failed(first)) {
                        broken.push(
                            `${s.name} extract keeps ${shown(value)}, narrow refuses`,
                        )
                    }
                    if (!inKept && !failed(first)) count.wider++
                }
            }
        }
        expect(broken).toEqual([])
        expect(count).toEqual({
            slices: 19174,
            unrooted: 0,
            values: 108652,
            wider: 6279,
        })
    })

    it('the meet commutes, as one term or as two terms that agree', () => {
        const { pairs } = poolOf()
        const count = {
            pairs: 0,
            sameTerm: 0,
            sameAccepts: 0,
            undecided: 0,
            bothRefused: 0,
            skipped: 0,
        }
        const broken: string[] = []
        const built = (a: AnyCodec, b: AnyCodec): AnyCodec | undefined => {
            try {
                return erase(merge(a, b))
            } catch {
                return undefined
            }
        }
        for (const p of pairs) {
            const ab = built(p.left, p.right)
            const ba = built(p.right, p.left)
            if (ab === undefined && ba === undefined) {
                count.bothRefused++
                continue
            }
            if (ab === undefined || ba === undefined) {
                broken.push(`${p.name} refused in one order only`)
                continue
            }
            if (!stated(ab) || !stated(ba)) {
                count.skipped++
                continue
            }
            count.pairs++
            if (sameTerm(termOf(ab), termOf(ba))) {
                count.sameTerm++
                continue
            }
            try {
                checkEquivalent(ab as never, ba as never, { count: 20 })
                count.sameAccepts++
            } catch (error) {
                if (error instanceof Disagreement) {
                    broken.push(
                        `${p.name} ${(error as Error).message.slice(0, 160)}`,
                    )
                } else count.undecided++
            }
        }
        expect(broken).toEqual([])
        expect(count).toEqual({
            pairs: 2726,
            sameTerm: 2720,
            sameAccepts: 6,
            undecided: 0,
            bothRefused: 15,
            skipped: 600,
        })
    })

    /**
     * **The meet of three factors is one intersection**, so each order of the factors gives one
     * answer: one refusal, or one term, or two terms that agree on a sample. A triple holds a pair
     * that the meet refuses in the cases that the law is about, because a refusal of one pair
     * decides nothing where another pair holds no common value. The triples are the pairs that
     * refuse, each with drawn third factors, and drawn triples of the pool. The law pins the number
     * of triples with a pair that refuses, so a run that draws none fails.
     */
    it('the meet of three factors gives one answer in each order, where a pair of them refuses', () => {
        const { pairs } = poolOf()
        const all = [...new Set(pairs.flatMap((p) => [p.left, p.right]))]
        const meetAll = meet as unknown as (...factors: AnyCodec[]) => unknown
        const built = (factors: readonly AnyCodec[]): AnyCodec | undefined => {
            try {
                return erase(meetAll(...factors))
            } catch (error) {
                if (error instanceof CodecError) return undefined
                throw error
            }
        }
        const orders = (factors: readonly AnyCodec[]): AnyCodec[][] =>
            factors.length < 2
                ? [[...factors]]
                : factors.flatMap((one, at) =>
                      orders([
                          ...factors.slice(0, at),
                          ...factors.slice(at + 1),
                      ]).map((rest) => [one, ...rest]),
                  )
        const draw = rngFrom(20261204)
        const third = (): AnyCodec | undefined =>
            all[Math.floor(draw() * all.length)]
        const triples: [AnyCodec, AnyCodec, AnyCodec][] = []
        const addTriple = (
            a: AnyCodec,
            b: AnyCodec,
            c: AnyCodec | undefined,
        ) => (c === undefined ? undefined : triples.push([a, b, c]))
        for (const p of pairs) {
            if (built([p.left, p.right]) !== undefined) continue
            for (let i = 0; i < 40; i++) addTriple(p.left, p.right, third())
        }
        for (let i = 0; i < 300; i++) {
            const [a, b] = [third(), third()]
            if (a !== undefined && b !== undefined) addTriple(a, b, third())
        }
        const count = {
            triples: 0,
            pairRefused: 0,
            allRefused: 0,
            sameTerm: 0,
            sameAccepts: 0,
            undecided: 0,
            skipped: 0,
        }
        const broken: string[] = []
        for (const [at, [a, b, c]] of triples.entries()) {
            count.triples++
            if (
                built([a, b]) === undefined ||
                built([a, c]) === undefined ||
                built([b, c]) === undefined
            )
                count.pairRefused++
            const answers = orders([a, b, c]).map(built)
            const [head, ...rest] = answers
            if (head === undefined) {
                if (rest.some((one) => one !== undefined))
                    broken.push(`triple ${at} refused in one order only`)
                else count.allRefused++
                continue
            }
            if (rest.some((one) => one === undefined)) {
                broken.push(`triple ${at} refused in one order only`)
                continue
            }
            if (!stated(head)) {
                count.skipped++
                continue
            }
            if (
                rest.every(
                    (one) =>
                        one !== undefined &&
                        sameTerm(termOf(head), termOf(one)),
                )
            ) {
                count.sameTerm++
                continue
            }
            try {
                for (const one of rest)
                    if (one !== undefined)
                        checkEquivalent(head as never, one as never, {
                            count: 20,
                        })
                count.sameAccepts++
            } catch (error) {
                if (error instanceof Disagreement) {
                    broken.push(
                        `triple ${at} ${(error as Error).message.slice(0, 160)}`,
                    )
                } else count.undecided++
            }
        }
        expect(count.pairRefused).toBeGreaterThan(0)
        expect(broken).toEqual([])
        // the triple that refused in one order only, while the meet refused two older readings that
        // agree on the write: it builds in each order
        expect(
            orders([all[670], all[638], all[584]] as AnyCodec[]).map(
                (one) => built(one) !== undefined,
            ),
        ).toEqual([true, true, true, true, true, true])
        expect(count).toEqual({
            triples: 900,
            pairRefused: 600,
            allRefused: 101,
            sameTerm: 746,
            sameAccepts: 0,
            undecided: 0,
            skipped: 53,
        })
    })

    it('extract keeps meets, exclude is its complement, two narrow steps keep what both keep, narrow by a union keeps what either keeps, and drop completes the square', () => {
        const { slices } = poolOf()
        type Accepts = { encode: (v: unknown) => unknown }
        const select = (op: unknown, c: unknown, p: AnyCodec): Accepts =>
            (op as (c: unknown, p: AnyCodec) => Accepts)(c, p)
        const locate = (root: unknown): unknown =>
            (at as never as (c: unknown, p: readonly never[]) => unknown)(
                root,
                [],
            )
        const accepts = (c: Accepts, v: unknown): boolean =>
            !failed(c.encode(v))
        const count = {
            slices: 0,
            values: 0,
            pairs: 0,
            meets: 0,
            joins: 0,
            either: 0,
            kept: 0,
            separated: 0,
            skipped: 0,
            squares: 0,
            dropped: 0,
            between: 0,
            unsquared: 0,
        }
        const broken: string[] = []
        for (const s of slices) {
            const c = s.codec as AnyCodec
            let root: unknown
            try {
                root = item(c as never)
            } catch {
                continue
            }
            count.slices++
            const values: unknown[] = []
            for (let seed = 1; seed <= 6; seed++) {
                const value = drawn(c, seed)
                if (value !== undefined && !failed(c.encode(value as never)))
                    values.push(value)
            }
            count.values += values.length
            // ten clauses bound the pairs of a slice, and keep the law inside the time of the suite. The pool
            // puts its clauses key by key, so the ten clauses take each key in turn, and a meet names two keys
            const byKey = new Map<
                string,
                Readonly<Record<string, AnyCodec>>[]
            >()
            for (const one of s.clauses) {
                const key = Object.keys(one)[0] ?? ''
                byKey.set(key, [...(byKey.get(key) ?? []), one])
            }
            const clauses = [...byKey.values()]
                .flatMap((list) => list.map((one, at) => ({ one, at })))
                .sort((a, b) => a.at - b.at)
                .map(({ one }) => one)
                .slice(0, 10)
            const patterns = clauses.map((one) => erase(object(one as never)))
            for (const [i, P] of patterns.entries()) {
                let kept: Accepts
                let rest: Accepts
                try {
                    kept = select(extract, c, P)
                    rest = select(exclude, c, P)
                } catch {
                    count.skipped++
                    continue
                }
                for (const v of values) {
                    if (accepts(kept, v) === accepts(rest, v)) {
                        broken.push(
                            `${s.name} ${i} exclude is no complement ${shown(v)}`,
                        )
                    }
                }
                let square:
                    | { apart: Accepts; some: Accepts; none: Accepts }
                    | undefined
                try {
                    const some = select(narrow, locate(root), P)
                    square = {
                        apart: select(dropApart, c, P),
                        some,
                        none: select(dropApart, some, P),
                    }
                    count.squares++
                } catch {
                    count.unsquared++
                }
                // `square` is `undefined` where `narrow` refuses the pattern
                if (square !== undefined) {
                    const { apart, some, none } = square
                    for (const v of values) {
                        const out = accepts(apart, v)
                        if (out) count.dropped++
                        if (accepts(rest, v) && !out) count.between++
                        if (out && accepts(kept, v))
                            broken.push(
                                `${s.name} ${i} extract and drop share ${shown(v)}`,
                            )
                        if (out && !accepts(rest, v))
                            broken.push(
                                `${s.name} ${i} drop lies outside exclude ${shown(v)}`,
                            )
                        if (!out && !accepts(some, v))
                            broken.push(
                                `${s.name} ${i} neither narrow nor drop ${shown(v)}`,
                            )
                        if (accepts(none, v))
                            broken.push(
                                `${s.name} ${i} drop after narrow keeps ${shown(v)}`,
                            )
                    }
                }
                for (const [j, Q] of patterns.slice(0, i).entries()) {
                    let both: Accepts
                    let chain: Accepts
                    let first: Accepts
                    let second: Accepts
                    let narrowed: Accepts
                    try {
                        both = select(extract, c, Q)
                        chain = select(extract, kept, Q)
                        first = select(narrow, locate(root), P)
                        second = select(narrow, locate(root), Q)
                        narrowed = select(narrow, first, Q)
                    } catch {
                        count.skipped++
                        continue
                    }
                    count.pairs++
                    // the meet of two clauses on two names is one pattern that names both
                    const keys =
                        Object.keys(clauses[i] ?? {})[0] !==
                        Object.keys(clauses[j] ?? {})[0]
                    let meetOf: Accepts | undefined
                    if (keys) {
                        try {
                            meetOf = select(
                                extract,
                                c,
                                erase(
                                    object({
                                        ...clauses[i],
                                        ...clauses[j],
                                    } as never),
                                ),
                            )
                            count.meets++
                        } catch {
                            count.skipped++
                        }
                    }
                    // narrowing is a left adjoint, so it keeps joins: a union pattern keeps each option that
                    // one of its options keeps
                    let joined: Accepts | undefined
                    try {
                        joined = select(
                            narrow,
                            locate(root),
                            erase(union([P, Q] as never)),
                        )
                        count.joins++
                    } catch {
                        count.skipped++
                    }
                    for (const v of values) {
                        const inBoth = accepts(kept, v) && accepts(both, v)
                        if (
                            joined !== undefined &&
                            accepts(first, v) !== accepts(second, v)
                        )
                            count.either++
                        if (
                            joined !== undefined &&
                            accepts(joined, v) !==
                                (accepts(first, v) || accepts(second, v))
                        ) {
                            broken.push(
                                `${s.name} ${i},${j} narrow by a union ${shown(v)}`,
                            )
                        }
                        if (inBoth) count.kept++
                        if (accepts(kept, v) !== accepts(both, v))
                            count.separated++
                        if (accepts(chain, v) !== inBoth) {
                            broken.push(
                                `${s.name} ${i},${j} a chain of extract ${shown(v)}`,
                            )
                        }
                        if (
                            meetOf !== undefined &&
                            accepts(meetOf, v) !== inBoth
                        ) {
                            broken.push(
                                `${s.name} ${i},${j} extract by the meet ${shown(v)}`,
                            )
                        }
                        if (
                            accepts(narrowed, v) !==
                            (accepts(first, v) && accepts(second, v))
                        ) {
                            broken.push(
                                `${s.name} ${i},${j} a chain of narrow ${shown(v)}`,
                            )
                        }
                    }
                }
            }
        }
        expect(broken).toEqual([])
        expect(count).toEqual({
            slices: 334,
            values: 1898,
            pairs: 14988,
            meets: 11027,
            joins: 14988,
            // a value that one pattern of the pair keeps and the other drops, so the join law separates
            either: 20644,
            kept: 46,
            separated: 11264,
            skipped: 8,
            squares: 3332,
            dropped: 15992,
            // a value of an option that the clause meets in part lies in `exclude` and outside `drop`
            between: 1678,
            unsquared: 0,
        })
    })

    /**
     * **At a place, `drop` keeps the options that `narrow` does not keep.** The kernel checks the
     * options that the located `narrow` keeps at each place of the path pool (`NarrowRowsC`), and
     * the `drop` of the model is the complement of `narrowC`. This law closes the square at the
     * same places: each value of the place lies in `narrow` or in `drop`, `drop` after `narrow`
     * keeps no value, `narrow` after `narrow` keeps what `narrow` keeps, and each value that `drop`
     * keeps lies outside `extract` and inside `exclude`.
     */
    it('at a place that a path reaches, drop keeps each option that narrow does not keep, and no value of the pattern', () => {
        const { paths } = poolOf()
        type Accepts = { encode: (v: unknown) => unknown }
        const select = (op: unknown, c: unknown, p: AnyCodec): Accepts =>
            (op as (c: unknown, p: AnyCodec) => Accepts)(c, p)
        const accepts = (c: Accepts, v: unknown): boolean =>
            !failed(c.encode(v))
        const count = {
            cases: 0,
            values: 0,
            narrowed: 0,
            dropped: 0,
            outside: 0,
            unselected: 0,
            undrawn: 0,
        }
        const broken: string[] = []
        for (const v of paths) {
            for (const path of v.paths) {
                const step = path[path.length - 1]
                // a path that ends at its clause states one place and one clause, once
                if (typeof step !== 'object' || !('narrow' in step)) continue
                const decided = hostAt(v.codec, path.slice(0, -1))
                if (decided.kind !== 'resolved') continue
                const place = decided.codec
                const P = step.narrow
                const some = select(narrow, place, P)
                const apart = select(dropApart, place, P)
                const none = select(dropApart, some, P)
                const twice = select(narrow, some, P)
                count.cases++
                // `extract` and `exclude` refuse a pattern that splits a member of a dissection
                let sides: { kept: Accepts; rest: Accepts } | undefined
                try {
                    sides = {
                        kept: select(extract, place, P),
                        rest: select(exclude, place, P),
                    }
                } catch {
                    count.unselected++
                }
                const values: unknown[] = []
                for (let seed = 1; seed <= 6; seed++) {
                    const value = drawn(place, seed)
                    if (
                        value !== undefined &&
                        !failed(place.encode(value as never))
                    )
                        values.push(value)
                }
                if (values.length === 0) count.undrawn++
                const at = `${v.name} ${shown(path.slice(0, -1))} ${shown(termOf(P))}`
                for (const value of values) {
                    count.values++
                    const kept = accepts(some, value)
                    const out = accepts(apart, value)
                    if (kept) count.narrowed++
                    if (out) count.dropped++
                    if (!kept && !out)
                        broken.push(
                            `${at} located neither narrow nor drop ${shown(value)}`,
                        )
                    if (accepts(none, value))
                        broken.push(
                            `${at} located drop after narrow keeps ${shown(value)}`,
                        )
                    if (accepts(twice, value) !== kept)
                        broken.push(
                            `${at} located narrow is not idempotent ${shown(value)}`,
                        )
                    if (sides === undefined || !out) continue
                    count.outside++
                    if (accepts(sides.kept, value))
                        broken.push(
                            `${at} located extract and drop share ${shown(value)}`,
                        )
                    if (!accepts(sides.rest, value))
                        broken.push(
                            `${at} located drop lies outside exclude ${shown(value)}`,
                        )
                }
            }
        }
        expect(broken).toEqual([])
        expect(count).toEqual({
            cases: 15492,
            values: 91010,
            narrowed: 7258,
            dropped: 84656,
            outside: 84656,
            unselected: 0,
            // a place whose six draws give no value that the place accepts
            undrawn: 257,
        })
    })

    it('at a place that a path reaches, an item that meets the guard of a selection holds a value that the selection keeps', () => {
        const { paths } = poolOf()
        type Accepts = { encode: (v: unknown) => unknown }
        const select = (op: unknown, c: unknown, p: AnyCodec): Accepts =>
            (op as (c: unknown, p: AnyCodec) => Accepts)(c, p)
        const accepts = (c: Accepts, v: unknown): boolean =>
            !failed(c.encode(v))
        /** What a condition expression answers on a stored item: each precondition holds at its path. */
        const holds = (
            item: Readonly<Record<string, AttributeValue>>,
            preconditions: readonly Precondition[],
        ): boolean =>
            preconditions.every((precondition): boolean => {
                // a condition expression is two valued: an atom at an absent path is false, and `NOT` negates it
                if ('not' in precondition)
                    return !holds(item, [precondition.not])
                if ('or' in precondition)
                    return precondition.or.some((one) => holds(item, [one]))
                if ('and' in precondition) return holds(item, precondition.and)
                let at: AttributeValue | undefined
                for (const segment of precondition.segments) {
                    at =
                        at === undefined
                            ? item[segment]
                            : 'M' in at && at.M !== undefined
                              ? at.M[segment]
                              : 'L' in at &&
                                  at.L !== undefined &&
                                  typeof segment === 'number'
                                ? at.L[segment]
                                : undefined
                    if (at === undefined) return false
                }
                if ('in' in precondition) {
                    return precondition.in.some(
                        (one) => JSON.stringify(one) === JSON.stringify(at),
                    )
                }
                if ('type' in precondition)
                    return at !== undefined && precondition.type in at
                return at !== undefined
            })
        const ops = { narrow, extract, exclude, drop: dropApart }
        const count = {
            cases: 0,
            guarded: 0,
            refused: 0,
            items: 0,
            met: 0,
            // an item that the selection keeps and the guard refuses
            keptUnmet: { narrow: 0, extract: 0, exclude: 0, drop: 0 },
        }
        const broken: string[] = []
        for (const v of paths) {
            const wrapper = item(object({ r: optional(v.codec) }))
            for (const path of v.paths) {
                const step = path[path.length - 1]
                if (typeof step !== 'object' || !('narrow' in step)) continue
                const prefix = path.slice(0, -1)
                // the place value is read from the drawn value along plain segments
                if (prefix.some((one) => typeof one === 'object')) continue
                const decided = hostAt(v.codec, prefix)
                if (decided.kind !== 'resolved') continue
                const place = decided.codec
                const P = step.narrow
                count.cases++
                const values: unknown[] = []
                for (let seed = 1; seed <= 6; seed++) {
                    const value = drawn(v.codec, seed)
                    if (value !== undefined) values.push(value)
                }
                for (const [name, op] of Object.entries(ops)) {
                    let chosen: Accepts
                    try {
                        chosen = select(op, place, P)
                    } catch {
                        continue
                    }
                    const guard = preconditions(chosen as never)
                    if (guard instanceof CodecError) {
                        count.refused++
                        continue
                    }
                    count.guarded++
                    for (const value of values) {
                        let at: unknown = value
                        for (const segment of prefix)
                            at =
                                at !== null && typeof at === 'object'
                                    ? (at as Record<string | number, unknown>)[
                                          segment as string | number
                                      ]
                                    : undefined
                        if (
                            at === undefined ||
                            failed(place.encode(at as never))
                        )
                            continue
                        const stored = wrapper.encode({ r: value } as never)
                        if (failed(stored)) continue
                        count.items++
                        const met = holds(
                            stored as Record<string, AttributeValue>,
                            guard,
                        )
                        const kept = accepts(chosen, at)
                        if (met) count.met++
                        if (kept && !met)
                            count.keptUnmet[name as keyof typeof ops]++
                        if (met && !kept)
                            broken.push(
                                `${v.name} ${shown(prefix)} ${shown(termOf(P))} ${name} guard ${shown(guard)} admits ${shown(at)}`,
                            )
                    }
                }
            }
        }
        expect(broken.slice(0, 20)).toEqual([])
        expect(count).toEqual({
            cases: 15492,
            guarded: 61643,
            // a pair of a kept and a dropped option that no atom tells apart, or a pattern with no
            // exact precondition
            refused: 325,
            items: 238286,
            met: 119578,
            // the guard is exact: an item of a kept option meets it
            keptUnmet: { narrow: 0, extract: 0, exclude: 0, drop: 0 },
        })
    })
})

/**
 * **A refusal of `encode` and of `decode` is a value, never a throw.** A codec is typed to its own
 * held set, and a value outside that set arrives from outside the type. The law feeds each codec of
 * the pool each value that each other codec of the pool draws, and the values that break a carrier,
 * and asks that no call throws. The pinned counts keep the run from being vacuous.
 *
 * One input is outside the law. A value whose getter throws is caller code that `encode` reads, so
 * `encode` throws what the getter throws. A boundary that receives a caller value keeps its catch.
 */
describe('encode and decode give a refusal as a value, for every value that arrives', () => {
    const cyclic: Record<string, unknown> = {}
    cyclic.self = cyclic
    const carriers: readonly unknown[] = [
        null,
        undefined,
        Number.NaN,
        -0,
        '',
        [],
        {},
        Object.create(null),
        cyclic,
        10n,
        Symbol('carrier'),
        () => 1,
    ]
    const malformed: readonly unknown[] = [
        { S: 5 },
        { N: 'x' },
        { N: null },
        { L: null },
        { L: [null] },
        { M: 5 },
        { M: { a: null } },
        { SS: 'x' },
        { B: 5 },
        { BOOL: 'x' },
        { NULL: false },
        { S: 'a', N: '1' },
    ]

    it('never throws, over the cross-fed values and the carriers', () => {
        const codecs = [
            ...new Set(
                buildPool().flatMap((one) =>
                    one.pairs.flatMap((p) => [p.left, p.right]),
                ),
            ),
        ]
        const threw: string[] = []
        const attempt = <T>(label: string, run: () => T): T | undefined => {
            try {
                return run()
            } catch (error) {
                threw.push(`${label}: ${String(error).slice(0, 80)}`)
                return undefined
            }
        }
        const drawn = codecs.flatMap((codec) => {
            try {
                return [arbitraryOf(codec, rngFrom(1), 2)]
            } catch (error) {
                if (error instanceof CodecError || error instanceof RangeError)
                    return []
                throw error
            }
        })
        const values = [...carriers, ...drawn]
        let encodes = 0
        let refusedEncodes = 0
        let decodes = 0
        let refusedDecodes = 0
        const written: unknown[] = []
        codecs.forEach((codec, c) => {
            for (const value of values) {
                encodes++
                const out = attempt(`codec ${c} encode`, () =>
                    codec.encode(value as never),
                )
                if (failed(out)) refusedEncodes++
                else if (out !== undefined) written.push(out)
            }
        })
        // each tenth attribute that a codec wrote for a value of the pool: the reads see what the writes give
        const attributes = [
            ...carriers,
            ...malformed,
            ...written.filter((_, i) => i % 10 === 0),
        ]
        codecs.forEach((codec, c) => {
            for (const attribute of attributes) {
                decodes++
                const out = attempt(`codec ${c} decode`, () =>
                    codec.decode(attribute as never),
                )
                if (failed(out)) refusedDecodes++
            }
        })
        console.log(
            'P289',
            codecs.length,
            values.length,
            attributes.length,
            encodes,
            refusedEncodes,
            decodes,
            refusedDecodes,
        )
        expect(threw.slice(0, 10)).toEqual([])
        // the run is no vacuous run: most pairs refuse, and each count pins the draw
        expect({
            codecs: codecs.length,
            encodes,
            refusedEncodes,
            decodes,
            refusedDecodes,
        }).toEqual({
            codecs: 883,
            encodes: 754082,
            refusedEncodes: 727458,
            decodes: 2372621,
            refusedDecodes: 2199765,
        })
    })

    it('throws what a getter throws, so a caller value keeps its catch', () => {
        const hostile = {
            get a(): never {
                throw new Error('getter')
            },
        }
        expect(() => object({ a: string }).encode(hostile as never)).toThrow(
            'getter',
        )
    })
})

/**
 * **A codec that holds no finite value has no draw, and the draw never overflows the stack.** The
 * term of a recursive codec can hold no finite value where each cycle needs a required part: a
 * 1-tuple of the entry that holds it. The construction does not refuse such a codec, and a draw
 * that took a position of it recursed without end. `holdsNoValue` reads the cycle, and `draw` skips
 * each position that holds none. The law runs over every codec that the pool builds, and over the
 * shapes that reach an empty cycle through a choice point of the draw.
 */
describe('arbitraryOf refuses a recursive codec that holds no finite value, and does not overflow', () => {
    const shapes = (): readonly (readonly [string, AnyCodec])[] => {
        const leaf = erase(object({ k: string('leaf') }))
        return [
            ['never', erase(never)],
            [
                'a union of a leaf and never',
                erase(union([leaf, never] as never)),
            ],
            [
                'an optional field of never',
                erase(object({ n: optional(never as never) })),
            ],
            ['an array of never', erase(array(never as never))],
            [
                'a field that is an array of never',
                erase(object({ xs: array(never as never) })),
            ],
            ['never or null', erase(nullable(never as never))],
            [
                'a refinement over never',
                erase(refine(never as never, notZz as never)),
            ],
        ]
    }
    const sourcesOf = () => {
        const sources = new Map<AnyCodec, string>()
        const add = (c: AnyCodec, why: string) => {
            if (!sources.has(c)) sources.set(c, why)
        }
        for (const one of buildPool()) {
            for (const p of one.pairs) {
                add(p.left, 'pair')
                add(p.right, 'pair')
                try {
                    add(erase(meet(p.left, p.right)), 'meet')
                } catch {
                    // a refused meet builds no codec
                }
            }
            for (const s of one.slices) {
                add(erase(s.codec), 'slice')
                for (const o of optionsOf(termOf(erase(s.codec))))
                    add(codecOfTerm(o), 'slice option')
            }
        }
        for (const s of [...typeOnlySlices, presenceAndHolds, ...refObjects]) {
            add(erase(s.codec), 'type-only')
            for (const o of optionsOf(termOf(erase(s.codec))))
                add(codecOfTerm(o), 'type-only option')
        }
        for (const [label, codec] of shapes()) add(codec, label)
        return sources
    }

    it('reads each node that holds no value as a bottom form, over the pool and the shapes', () => {
        const bottom = (t: Term): boolean => {
            const at = nodeOf(t)
            switch (at.kind) {
                case 'never':
                    return true
                case 'union':
                    return at.options.every(bottom)
                case 'held':
                case 'refine':
                case 'legacy':
                    return bottom(at.inner)
                default:
                    return false
            }
        }
        let terms = 0
        let empty = 0
        for (const codec of sourcesOf().keys())
            for (const t of reachable(codec.def)) {
                terms++
                if (holdsNoValue(t)) {
                    empty++
                    expect(bottom(t)).toBe(true)
                }
            }
        // the pin keeps the run from being vacuous: the one level of the type reads each such node
        expect({ terms, empty }).toEqual({ terms: 24053, empty: 199 })
    })

    it('draws a value where the codec holds one, and refuses where it holds none, over the pool and the shapes', () => {
        const classes = { empty: 0, drawn: 0, refused: 0 }
        let codecs = 0
        for (const codec of sourcesOf().keys()) {
            codecs++
            let drew = 0
            for (const size of [2, 3])
                for (let seed = 1; seed <= 40; seed++) {
                    try {
                        arbitraryOf(codec, rngFrom(seed), size)
                        drew++
                    } catch (error) {
                        // a RangeError is no refusal: it fails the run here
                        if (!(error instanceof CodecError)) throw error
                    }
                }
            if (holdsNoValue(codec.def)) {
                expect(drew).toBe(0)
                classes.empty++
            } else if (drew > 0) classes.drawn++
            else classes.refused++
        }
        expect({ codecs, ...classes }).toEqual({
            codecs: 2019,
            empty: 3,
            drawn: 1940,
            refused: 76,
        })
    })
})

describe('a choice point of the draw that holds no finite value is skipped', () => {
    const Mother = erase(never)
    const leaf = erase(object({ k: string('leaf') }))
    const draws = (codec: AnyCodec) => {
        let drew = 0
        for (const size of [2, 3])
            for (let seed = 1; seed <= 40; seed++) {
                // a RangeError fails the run: it is no CodecError
                try {
                    arbitraryOf(codec, rngFrom(seed), size)
                    drew++
                } catch (error) {
                    if (!(error instanceof CodecError)) throw error
                }
            }
        return drew
    }

    it.each([
        ['a union option', erase(union([leaf, Mother] as never))],
        ['an optional field', erase(object({ n: optional(Mother as never) }))],
        ['the spread of a list', erase(array(Mother as never))],
        ['a nullable codec', erase(nullable(Mother as never))],
    ] as const)('draws a value where %s holds none', (_, codec) => {
        expect(draws(codec)).toBe(80)
    })

    it('refuses the root where the root holds none', () => {
        expect(draws(Mother)).toBe(0)
        expect(() => arbitraryOf(Mother, rngFrom(1), 2)).toThrow(CodecError)
    })
})
