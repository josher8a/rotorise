/**
 * The laws of the codecs, as tests. The main entry does not import this file, so no production code reaches the harness.
 *
 * The arbitraries stay on the codecs, because `arbitrary` and `shrink` describe what a codec carries.
 * This file drives them.
 *
 * A codec is an embedding-projection pair. `decode ∘ encode = id` is checked by checkRoundTrip.
 * `encode ∘ decode ⊑ id` is checked by checkStable, modulo the equivalence that a canonizer induces.
 *
 * The second law is not an equality. `set` sorts its members, so the bytes differ while the entity stays equal.
 * checkIso checks the equality, because a held adapter claims a true isomorphism.
 */
import type { AttributeMap, AttributeValue } from './attribute'
import { DynamoNumber, memberOf } from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    ItemCodec,
    ObjectSlot,
    opaque,
    Rng,
    Segment,
} from './codec'
import {
    at,
    CodecError,
    codecOfTerm,
    encodeAny,
    failed,
    orThrow,
    partial,
} from './codec'
import { accepts, holds, termOf } from './denote'
import { asPath, Disagreement, setOwn } from './result'
import type { GroundKind, Term } from './term'
import {
    alwaysWritten,
    holdsNoValue,
    isOpaqueSugar,
    nodeOf,
    onCycle,
    member as termMember,
    usedTargetOf,
} from './term'

/** Deterministic: the same seed gives the same sequence. The generator is mulberry32. It is not cryptographic. */
export const rngFrom = (seed: number): Rng => {
    let a = seed >>> 0
    return () => {
        a = (a + 0x6d2b79f5) >>> 0
        let t = Math.imul(a ^ (a >>> 15), 1 | a)
        t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
        return ((t ^ (t >>> 14)) >>> 0) / 4294967296
    }
}

/** Returns the round-tripped value. It does not compare the value with the input. */
export const roundTrip = <T>(
    itemCodec_: {
        unsafeEncode: (item: T) => AttributeMap
        unsafeDecode: (item: AttributeMap) => T
    },
    value: T,
): T => itemCodec_.unsafeDecode(itemCodec_.unsafeEncode(value))

export type Checkable<T> = {
    unsafeEncode: (item: T) => AttributeMap
    unsafeDecode: (item: AttributeMap) => T
    /** The Term that arbitraryOf generates from. A field has no Term, so the type refuses one. */
    def?: Term
}

/** A shrink candidate must fail the same way. A different failure is a different bug. */
type Failure =
    | { readonly kind: 'mismatch'; readonly returned: unknown }
    | { readonly kind: 'threw'; readonly message: string }

/** A mismatch compares by kind alone. Shrinking changes the returned value, so it cannot stay the same. */
const sameFailure = (a: Failure, b: Failure) =>
    a.kind === b.kind &&
    (a.kind !== 'threw' || a.message === (b as { message: string }).message)

const failureOf = <T>(
    subject: Pick<Checkable<T>, 'unsafeEncode' | 'unsafeDecode'>,
    value: T,
    equals: (a: unknown, b: unknown) => boolean,
): Failure | undefined => {
    let returned: T
    try {
        returned = subject.unsafeDecode(subject.unsafeEncode(value))
    } catch (cause) {
        return { kind: 'threw', message: String(cause) }
    }
    return equals(returned, value) ? undefined : { kind: 'mismatch', returned }
}

/**
 * Greedy: takes the first candidate that still fails, and restarts from it.
 * `budget` caps the candidates, because a deeply nested value offers very many.
 */
const shrinkCounterexample = <T>(
    subject: Pick<Checkable<T>, 'unsafeEncode' | 'unsafeDecode' | 'def'>,
    value: T,
    failure: Failure,
    equals: (a: unknown, b: unknown) => boolean,
    refine: (value: T) => T,
    filter: (value: T) => boolean,
    budget = 2000,
): { value: T; steps: number } => {
    // shrinkOf reads a Term, and a field has none
    if (!subject.def) return { value, steps: 0 }
    let best = value
    let steps = 0
    let spent = 0

    for (let progress = true; progress && spent < budget; ) {
        progress = false
        for (const raw of shrinkOf(
            subject as unknown as AnyCodec,
            best,
        ) as readonly T[]) {
            if (spent++ >= budget) break
            const candidate = refine(raw)
            // refinement can undo a reduction; a candidate equal to what we have is not progress
            if (!filter(candidate) || equals(candidate, best)) continue
            const candidateFailure = failureOf(subject, candidate, equals)
            if (candidateFailure && sameFailure(failure, candidateFailure)) {
                best = candidate
                steps++
                progress = true
                break
            }
        }
    }
    return { value: best, steps }
}

type CheckOptions<T = unknown> = {
    count?: number
    /** Reported with a counterexample, so the run can reproduce it. */
    seed?: number
    /** Bounds recursion depth in nested structures. */
    size?: number
    /**
     * Defaults to structuralEquals. Node's `isDeepStrictEqual` is more thorough, but this file
     * imports no `node:` module, because the package has no dependencies.
     */
    equals?: (a: unknown, b: unknown) => boolean
    /**
     * Repairs an invariant between attributes. Generated values and shrink candidates both pass through it.
     *
     * Attributes are generated independently. A repair costs one pass, where a filter costs unbounded retries.
     */
    refine?: (value: T) => T
    /**
     * A precondition. Prefer CheckOptions.refine where the invariant can be repaired.
     * A filter that rejects most values wastes the search.
     */
    filter?: (value: T) => boolean
}

const MIN_DISCARDS = 100
const DISCARDS_PER_CASE = 10

/**
 * A run that discards too many values is reported, not spun on. A count is a positive integer,
 * because a check that runs no case is no green run.
 */
const resolved = <T>({
    count = 100,
    seed = 0x5eed,
    size = 4,
    equals = structuralEquals,
    refine = (value: T) => value,
    filter = () => true,
}: CheckOptions<T> = {}) => {
    if (!(Number.isInteger(count) && count >= 1)) {
        throw new CodecError(
            `a count of ${count} is not a whole number of one or more cases; give a count of one or more whole cases`,
        )
    }
    const rng = rngFrom(seed)
    const maxDiscards = Math.max(MIN_DISCARDS, count * DISCARDS_PER_CASE)
    let discards = 0
    const discard = (why: string): void => {
        if (++discards > maxDiscards) {
            throw new CodecError(
                `${why} for ${discards} values with seed ${seed}, so the check has nothing to test; narrow the filter, or repair with refine`,
            )
        }
    }
    // the pool reads the term of its codec, so it takes the erased `AnyCodec`. Each check casts its typed subject once.
    const next = (subject: AnyCodec) => {
        for (;;) {
            const drawn = generated<T>(subject, rng, size, refine)
            if (filter(drawn.value)) return drawn
            discard('the filter rejected the value')
        }
    }
    return { count, seed, size, equals, refine, filter, rng, discard, next }
}

/** The refusal for (C): a codec must write back each value that its own read produced. */
const unwritable = (
    who: string,
    value: unknown,
    seed: number,
    why: unknown,
    at = '',
): CodecError =>
    new CodecError(
        `(C) fails: ${who} cannot write ${show(value)}, a value its own read produced, with seed ${seed}${at}: ${why}`,
    )

/**
 * Generates entities from the codec, not from the TypeScript type. A type-driven value can be one
 * that DynamoDB rejects, and the codec would take the blame. The same seed reproduces a counterexample.
 */
export const checkRoundTrip = <T>(
    subject: Checkable<T>,
    options: CheckOptions<T> = {},
): void => {
    const { count, seed, equals, refine, filter, next } = resolved(options)

    for (let i = 0; i < count; i++) {
        const { value } = next(subject as unknown as AnyCodec)
        const failure = failureOf(subject, value, equals)
        if (!failure) continue

        const { value: minimal, steps } = shrinkCounterexample(
            subject,
            value,
            failure,
            equals,
            refine,
            filter,
        )
        // the shrunk value fails by construction, so the fallback only narrows the type
        const minimalFailure = failureOf(subject, minimal, equals) ?? failure
        const reduced =
            steps === 0
                ? ''
                : `\n  (shrunk in ${steps} step${steps === 1 ? '' : 's'} from ${JSON.stringify(value)})`

        throw new CodecError(
            minimalFailure.kind === 'threw'
                ? `unsafeDecode(unsafeEncode(x)) threw at case ${i} with seed ${seed}: ${minimalFailure.message}\n  x = ${JSON.stringify(minimal)}${reduced}`
                : `unsafeDecode(unsafeEncode(x)) !== x at case ${i} with seed ${seed}\n  x        = ${JSON.stringify(minimal)}\n  returned = ${JSON.stringify(minimalFailure.returned)}${reduced}`,
        )
    }
}

/**
 * `decode ∘ encode ∘ decode = decode`. DynamoDB reorders set members, so the law of a round trip fails
 * for a set. One pass through storage reaches a fixed point. Assert this law for a table whose rows
 * predate the codec.
 *
 * An empty list is a refusal: a check that tests nothing is no green run.
 */
export const checkStable = <T>(
    subject: Pick<Checkable<T>, 'unsafeEncode' | 'unsafeDecode'>,
    items: readonly AttributeMap[],
    equals: (a: unknown, b: unknown) => boolean = structuralEquals,
): void => {
    if (items.length === 0) {
        throw new CodecError(
            'checkStable was given no item, so the check has nothing to test; give it the items of a table',
        )
    }
    for (const [i, item] of items.entries()) {
        const once = subject.unsafeDecode(item)
        const twice = subject.unsafeDecode(subject.unsafeEncode(once))
        if (!equals(twice, once)) {
            throw new CodecError(
                `unsafeDecode(unsafeEncode(unsafeDecode(item))) !== unsafeDecode(item) at item ${i}\n  once  = ${JSON.stringify(once)}\n  twice = ${JSON.stringify(twice)}`,
            )
        }
    }
}

/**
 * (C): whatever a codec reads, it can write back. The other checks round-trip generated values, so
 * `decode` only sees attributes that `encode` made. This check reads attributes that `encode` never makes.
 *
 * The corpus is each encoded item, with one named mutation at a time at each position. A counterexample
 * names its mutation, and each name is a class of defect.
 *
 * A `CodecError` from a mutated attribute is never reported, because a refusal is a value. A mutation
 * that decodes must be writable, and must keep the shape of its row through `encode(decode(x))`.
 */
export const checkDecodesAreWritable = <T>(
    subject: Checkable<T>,
    options: CheckOptions<T> = {},
): void => {
    const { count, seed, discard, next } = resolved(options)
    for (let i = 0; i < count; i++) {
        const { value, throughRead } = next(subject as never)

        let encoded: AttributeMap
        try {
            encoded = subject.unsafeEncode(value)
        } catch (error) {
            // a value the pair's own read produced is one (C) says it can write back
            if (throughRead) {
                throw unwritable(
                    'the codec',
                    value,
                    seed,
                    messageOf(error),
                    `, case ${i}`,
                )
            }
            // any other value the codec declines to write says nothing about (C)
            discard('the codec declined to write the value')
            i--
            continue
        }

        for (const { what, item } of mutations(encoded)) {
            let read: T
            try {
                read = subject.unsafeDecode(item)
            } catch (error) {
                // refusing it is the correct answer, and the common one. A refusal is a value, so
                // any other throw is a boundary that read a payload before it checked it
                if (error instanceof CodecError) continue
                throw new CodecError(
                    'a refusal is not a value: decode threw an error that is no CodecError.\n' +
                        `  mutation = ${what}\n` +
                        `  seed     = ${seed}, case ${i}\n` +
                        `  item     = ${JSON.stringify(item)}\n` +
                        `  threw    = ${error instanceof Error ? `${error.constructor.name}: ${error.message}` : 'a value that is no Error'}`,
                )
            }
            let rewritten: AttributeMap
            try {
                rewritten = subject.unsafeEncode(read)
            } catch (error) {
                throw new CodecError(
                    '(C) fails: this attribute decodes and the value it yields cannot be encoded.\n' +
                        `  mutation = ${what}\n` +
                        `  seed     = ${seed}, case ${i}\n` +
                        `  item     = ${JSON.stringify(item)}\n` +
                        `  decoded  = ${JSON.stringify(read)}\n` +
                        `  encoding it again said: ${messageOf(error)}`,
                )
            }
            const changed = shapeChange(
                subject.def,
                { M: item },
                { M: rewritten },
                '',
            )
            if (changed !== undefined) {
                throw new CodecError(
                    'a read keeps the shape of the row: encode(decode(x)) differs from x.\n' +
                        `  mutation = ${what}\n` +
                        `  seed     = ${seed}, case ${i}\n` +
                        `  item     = ${JSON.stringify(item)}\n` +
                        `  written  = ${JSON.stringify(rewritten)}\n` +
                        `  ${changed}`,
                )
            }
        }
    }
}

const shapeOfAttribute = (value: AttributeValue | undefined): unknown => {
    if (value === undefined) return 'absent'
    const m = memberOf(value)
    if (m === 'SS' || m === 'NS' || m === 'BS') {
        return [m, (value[m] ?? []).length]
    }
    if (m === 'L') return ['L', (value.L ?? []).length]
    if (m === 'M') return ['M', Object.keys(value.M ?? {}).sort()]
    return m
}

/**
 * The term below a `ref`, a `held` and a `refine`. `undefined` for a name that no scope binds.
 * The walk follows only wrapper links, so it cannot loop.
 */
const storedTerm = (t: Term): Term | undefined => {
    let at = nodeOf(t)
    while (at.kind === 'held' || at.kind === 'refine') at = nodeOf(at.inner)
    return at.kind === 'ref' ? undefined : at
}

const elementTerm = (
    t: Term | undefined,
    at: number,
    length: number,
): Term | undefined => {
    if (t?.kind !== 'list') return undefined
    if (at < t.pre.length) return t.pre[at]
    const fromEnd = at - (length - t.suf.length)
    return fromEnd >= 0 ? t.suf[fromEnd] : t.spread
}

/**
 * Returns where a read changed the shape of a row, or `undefined`. `encode(decode(x))` keeps the shape
 * of `x` at every depth. A set that loses a member changes what the row holds.
 *
 * The walk reads the term and the two rows together. The term states each allowed change: a `fill`
 * name that the row lacks is written with its fill value. A `legacy` position is not compared, because
 * the older form is written in the current form. A union passes where one option passes.
 * Where the term cannot be read below a position, the comparison is strict there, which can report a lawful read.
 */
const shapeChange = (
    t: Term | undefined,
    before: AttributeValue | undefined,
    after: AttributeValue | undefined,
    path: string,
): string | undefined => {
    const term = t === undefined ? undefined : storedTerm(t)
    if (term?.kind === 'legacy') return undefined
    if (term?.kind === 'union') {
        const each = term.options.map((o) =>
            shapeChange(o, before, after, path),
        )
        return each.some((one) => one === undefined) ? undefined : each[0]
    }
    const was = JSON.stringify(shapeOfAttribute(before))
    const now = JSON.stringify(shapeOfAttribute(after))
    const differs = `${path === '' ? 'the row' : path} was ${was} and is ${now}`
    if (before === undefined || after === undefined) {
        return was === now ? undefined : differs
    }
    const m = memberOf(before)
    if (m === 'L' && memberOf(after) === 'L') {
        const [one, other] = [before.L ?? [], after.L ?? []]
        if (one.length !== other.length) return differs
        for (const [at, child] of one.entries()) {
            const found = shapeChange(
                elementTerm(term, at, one.length),
                child,
                other[at],
                `${path}[${at}]`,
            )
            if (found !== undefined) return found
        }
        return undefined
    }
    if (m === 'M' && memberOf(after) === 'M') {
        const [one, other] = [before.M ?? {}, after.M ?? {}]
        for (const name of new Set([
            ...Object.keys(one),
            ...Object.keys(other),
        ])) {
            const declared =
                term?.kind === 'object' && Object.hasOwn(term.body.fields, name)
                    ? term.body.fields[name]
                    : undefined
            if (one[name] === undefined && declared?.mark === 'fill') continue
            const found = shapeChange(
                declared?.def ??
                    (term?.kind === 'object' ? term.body.rest : undefined),
                one[name],
                other[name],
                `${path === '' ? '' : `${path}.`}'${name}'`,
            )
            if (found !== undefined) return found
        }
        return undefined
    }
    return was === now ? undefined : differs
}

type Mutation = { readonly what: string; readonly item: AttributeMap }

/**
 * Each shape is applied alone, at one position. Nothing here is a shape that DynamoDB produces:
 * a decoder must be suspicious of an item from elsewhere.
 */
const SHAPES: readonly {
    readonly what: string
    readonly to: (
        value: AttributeValue,
    ) => { readonly value: unknown } | undefined
}[] = [
    {
        // DynamoDB stores no empty set, so a decode that returns one is a read that cannot be written back
        what: 'an empty set',
        to: (v) => {
            const m = memberOf(v)
            if (m === 'SS') return { value: { SS: [] } }
            if (m === 'NS') return { value: { NS: [] } }
            if (m === 'BS') return { value: { BS: [] } }
            return undefined
        },
    },
    {
        // the form that DynamoDB normalises away, so a decode that returns it is a read that cannot be written back
        what: 'a denormalised N',
        to: (v) =>
            memberOf(v) === 'N' ? { value: { N: `${v.N}0` } } : undefined,
    },
    {
        what: 'an N with a leading zero',
        to: (v) =>
            memberOf(v) === 'N' ? { value: { N: `0${v.N}` } } : undefined,
    },
    {
        what: 'an N past the magnitude DynamoDB stores',
        to: (v) =>
            memberOf(v) === 'N' ? { value: { N: '1e126' } } : undefined,
    },
    {
        what: 'an N that is not a number at all',
        to: (v) => (memberOf(v) === 'N' ? { value: { N: 'NaN' } } : undefined),
    },
    {
        what: 'an empty list',
        to: (v) => (memberOf(v) === 'L' ? { value: { L: [] } } : undefined),
    },
    {
        what: 'an empty map',
        to: (v) => (memberOf(v) === 'M' ? { value: { M: {} } } : undefined),
    },
    {
        what: 'a string where a number was stored',
        to: (v) => (memberOf(v) === 'N' ? { value: { S: v.N } } : undefined),
    },
    {
        // two numerals that read to one value are two members that a set holds as one
        what: 'a duplicate member in two numeral forms',
        to: (v) => {
            const first = memberOf(v) === 'NS' ? v.NS?.[0] : undefined
            return first === undefined
                ? undefined
                : {
                      value: {
                          NS: [
                              first,
                              `${first}${first.includes('.') ? '' : '.'}00000000000000001`,
                          ],
                      },
                  }
        },
    },
    {
        // `String` of it throws, so a reader that renders a payload in a message throws with it
        what: 'a null-prototype object as the payload',
        to: (v) => {
            const m = memberOf(v)
            return m === 'S' || m === 'N'
                ? { value: { [m]: Object.create(null) } }
                : undefined
        },
    },
    {
        what: 'a null list entry',
        to: (v) => (memberOf(v) === 'L' ? { value: { L: [null] } } : undefined),
    },
    {
        what: 'an undefined list entry',
        to: (v) =>
            memberOf(v) === 'L' ? { value: { L: [undefined] } } : undefined,
    },
    {
        what: 'a NULL that is false',
        to: (v) =>
            memberOf(v) === 'NULL' ? { value: { NULL: false } } : undefined,
    },
]

/** Every position in an attribute, as a function that rebuilds the whole with one replaced. */
const positions = (
    value: AttributeValue,
): readonly {
    readonly at: AttributeValue
    readonly rebuild: (replacement: AttributeValue) => AttributeValue
}[] => {
    const here = [{ at: value, rebuild: (r: AttributeValue) => r }]
    const member = memberOf(value)
    if (member === 'L') {
        const items = value.L ?? []
        return here.concat(
            items.flatMap((child, index) =>
                positions(child).map(({ at, rebuild }) => ({
                    at,
                    rebuild: (r: AttributeValue) => ({
                        L: items.map((x, j) => (j === index ? rebuild(r) : x)),
                    }),
                })),
            ),
        )
    }
    if (member === 'M') {
        const entries = Object.entries(value.M ?? {})
        return here.concat(
            entries.flatMap(([key, child]) =>
                positions(child).map(({ at, rebuild }) => ({
                    at,
                    rebuild: (r: AttributeValue) => ({
                        M: Object.fromEntries(
                            entries.map(([k, x]) => [
                                k,
                                k === key ? rebuild(r) : x,
                            ]),
                        ),
                    }),
                })),
            ),
        )
    }
    return here
}

/** The one cast of the pool. DynamoDB produces no such shape, and the check feeds it to `decode` on purpose. */
const malformed = (value: unknown): never => value as never

const mutations = (item: AttributeMap): readonly Mutation[] => {
    // the row itself is no map, which a caller of `decode` can hand it past the type
    const out: Mutation[] = [
        { what: 'the row is undefined', item: malformed(undefined) },
        { what: 'the row is null', item: malformed(null) },
    ]
    for (const [key, attribute] of Object.entries(item)) {
        for (const { at, rebuild } of positions(attribute)) {
            for (const { what, to } of SHAPES) {
                const replaced = to(at)
                if (!replaced) continue
                out.push({
                    what: `${what}, at '${key}'`,
                    item: {
                        ...item,
                        [key]: rebuild(malformed(replaced.value)),
                    },
                })
            }
        }
        // and the attribute missing altogether, which `optional` and `fill` must survive
        const { [key]: _dropped, ...without } = item
        out.push({ what: `'${key}' absent`, item: without })
    }
    return out
}

const membersOf = (value: AttributeValue): unknown => {
    const member = memberOf(value)
    if (member === 'M') {
        return {
            M: Object.fromEntries(
                Object.entries(value.M ?? {}).map(([k, v]) => [
                    k,
                    membersOf(v),
                ]),
            ),
        }
    }
    if (member === 'L') return { L: (value.L ?? []).map(membersOf) }
    return member
}

/**
 * `encode`, the write of `partial(subject)` and `at(...).encode` must agree. `partial` reads the
 * spec, `at` walks the term, and `encode` writes the term, so nothing structural forces the agreement. A divergence makes
 * a row read back differently after a patch. Each path round-trips alone, so a round-trip check cannot see it.
 *
 * `partial` writes each field through one body, so the patch of a complete entity covers the patch of each name.
 */
export const checkEncodePaths = <
    T,
    Spec extends Readonly<Record<string, ObjectSlot>>,
>(
    subject: ItemCodec<T, Spec>,
    options: CheckOptions<T> = {},
): void => {
    const { count, seed, equals, next } = resolved(options)
    // the names exist only at run time, so the patch reads the spec as a record of slots
    const spec: Readonly<Record<string, ObjectSlot>> = subject.spec
    const patchCodec = partial({ spec, rest: subject.rest })
    const patch = (value: unknown): AttributeMap => {
        const written = orThrow(encodeAny(patchCodec, value))
        if (!('M' in written)) {
            throw new CodecError('an object codec wrote no map')
        }
        return written.M
    }
    const fail = (what: string, i: number, a: unknown, b: unknown) => {
        throw new CodecError(
            `${what} at case ${i} with seed ${seed}\n  ${JSON.stringify(a)}\n  ${JSON.stringify(b)}`,
        )
    }

    for (let i = 0; i < count; i++) {
        const { value } = next(subject as unknown as AnyCodec)
        const full = subject.unsafeEncode(value)

        if (!equals(subject.unsafeEncode(value), full)) {
            fail(
                'unsafeEncode is not deterministic',
                i,
                full,
                subject.unsafeEncode(value),
            )
        }
        if (!equals(patch(value), full)) {
            fail(
                'the patch of a complete entity differs from unsafeEncode',
                i,
                patch(value),
                full,
            )
        }

        // read wide on purpose: an item codec types each attribute, but the names here exist only at run time
        const written = full as AttributeMap

        for (const name of Object.keys(value as Record<string, unknown>)) {
            const attribute = written[name]
            if (attribute === undefined) continue
            const one = (value as Record<string, unknown>)[name]

            // the path segment is a run time name, not a tuple element of the spec
            const named: readonly Segment[] = [name]
            const viaField = orThrow(encodeAny(at(subject, named), one))
            if (!equals(viaField, attribute)) {
                fail(
                    `at(item, ['${name}']).unsafeEncode differs from unsafeEncode`,
                    i,
                    viaField,
                    attribute,
                )
            }
        }
    }
}

/**
 * A read-modify-write leaves each attribute in its member. An `N` that comes back as `S` changes what
 * queries do, and nothing throws. The round-trip checks compare decoded values, so they cannot see it.
 *
 * An empty list is a refusal: a check that tests nothing is no green run.
 */
export const checkMembersStable = <T>(
    subject: Pick<Checkable<T>, 'unsafeEncode' | 'unsafeDecode'>,
    items: readonly AttributeMap[],
    equals: (a: unknown, b: unknown) => boolean = structuralEquals,
): void => {
    if (items.length === 0) {
        throw new CodecError(
            'checkMembersStable was given no item, so the check has nothing to test; give it the items of a table',
        )
    }
    for (const [i, item] of items.entries()) {
        const rewritten = subject.unsafeEncode(subject.unsafeDecode(item))
        for (const [name, attribute] of Object.entries(item)) {
            const after = rewritten[name]
            if (after === undefined) {
                throw new CodecError(
                    `'${name}' is absent after a read-modify-write at item ${i}`,
                )
            }
            const before = membersOf(attribute)
            if (!equals(membersOf(after), before)) {
                throw new CodecError(
                    `'${name}' changed member on a read-modify-write at item ${i}: ${JSON.stringify(before)} became ${JSON.stringify(membersOf(after))}`,
                )
            }
        }
    }
}

/**
 * Compares decoded entities: `Set`, `Uint8Array`, `Date`, `Map`, arrays and plain objects.
 * A `Set` has no own keys, so a key walk would call every two `Set`s equal.
 */
export const structuralEquals = (a: unknown, b: unknown): boolean => {
    if (Object.is(a, b)) return true

    if (a instanceof Uint8Array || b instanceof Uint8Array) {
        return (
            a instanceof Uint8Array &&
            b instanceof Uint8Array &&
            a.length === b.length &&
            a.every((x, i) => x === b[i])
        )
    }

    if (a instanceof Date || b instanceof Date) {
        return (
            a instanceof Date &&
            b instanceof Date &&
            a.getTime() === b.getTime()
        )
    }

    if (a instanceof Set || b instanceof Set) {
        if (!(a instanceof Set) || !(b instanceof Set) || a.size !== b.size) {
            return false
        }
        const remaining = [...b]
        return [...a].every((x) => {
            const at = remaining.findIndex((y) => structuralEquals(x, y))
            if (at < 0) return false
            remaining.splice(at, 1)
            return true
        })
    }

    if (a instanceof Map || b instanceof Map) {
        if (!(a instanceof Map) || !(b instanceof Map) || a.size !== b.size) {
            return false
        }
        return [...a].every(
            ([k, v]) => b.has(k) && structuralEquals(v, b.get(k)),
        )
    }

    if (Array.isArray(a) || Array.isArray(b)) {
        return (
            Array.isArray(a) &&
            Array.isArray(b) &&
            a.length === b.length &&
            a.every((x, i) => structuralEquals(x, b[i]))
        )
    }

    if (
        typeof a === 'object' &&
        typeof b === 'object' &&
        a !== null &&
        b !== null
    ) {
        const ka = Object.keys(a)
        const kb = Object.keys(b)
        return (
            ka.length === kb.length &&
            ka.every(
                (k) =>
                    Object.hasOwn(b, k) &&
                    structuralEquals(
                        (a as Record<string, unknown>)[k],
                        (b as Record<string, unknown>)[k],
                    ),
            )
        )
    }

    return false
}

const shrinkString = (value: string): readonly string[] => {
    if (value === '') return []
    const out = ['', value.slice(0, Math.floor(value.length / 2))]
    if (value.length > 1) out.push(value.slice(1), value.slice(0, -1))
    if (value !== value.toLowerCase()) out.push(value.toLowerCase())
    return [...new Set(out)].filter((x) => x !== value)
}

const shrinkNumber = (value: number): readonly number[] =>
    [0, Math.trunc(value / 2), Math.trunc(value)].filter(
        (x) => Number.isFinite(x) && Math.abs(x) < Math.abs(value),
    )

const shrinkDecimal = (value: string): readonly string[] => {
    const n = Number(value)
    if (!Number.isFinite(n) || n === 0) return value === '0' ? [] : ['0']
    const candidates = ['0', '1', String(Math.trunc(n))]
    return [...new Set(candidates)].filter(
        (x) => x !== value && Math.abs(Number(x)) <= Math.abs(n),
    )
}

const shrinkSequence = <T>(
    value: readonly T[],
    element: ((x: T) => readonly T[]) | undefined,
    min: number,
): readonly (readonly T[])[] => {
    const out: (readonly T[])[] = []
    if (value.length > min) {
        // straight to the minimum first, since that is the biggest reduction on offer
        out.push(value.slice(0, min))
        for (let i = 0; i < value.length; i++) {
            out.push([...value.slice(0, i), ...value.slice(i + 1)])
        }
    }
    if (element) {
        for (const [i, held] of value.entries()) {
            for (const smaller of element(held)) {
                out.push([...value.slice(0, i), smaller, ...value.slice(i + 1)])
            }
        }
    }
    return out
}

const shrinkThrough = (
    mapped: unknown,
    shrink: (inner: unknown) => readonly unknown[],
): readonly unknown[] => (failed(mapped) ? [] : shrink(mapped))

const noValueToGenerate =
    '`never` admits no value, so there is nothing to generate'

/** Choices for the length of a drawn collection. A list holds zero to two members, a set one to three. */
const DRAWN_LENGTHS = 3
const BINARY_LENGTHS = 4

// the index exists where `values` holds a member (TS2322). An empty list returns `undefined`, so the caller owns the length.
const pickFrom = <T>(rng: Rng, values: readonly T[]): T =>
    values[Math.floor(rng() * values.length)] as T

const someString = (rng: Rng) =>
    pickFrom(rng, ['', 'a', 'xy', 'a#b', '0', 'n', 'a b', '-1'])

/** Already in DynamoDB's normal form, so no digits are trimmed on the way through. */
const someDecimal = (rng: Rng) =>
    pickFrom(rng, [
        '0',
        '1',
        '-1',
        '1.5',
        '0.1',
        '-0.25',
        '12345678901234567890',
    ])

const someUnknown = (
    rng: Rng,
    size: number,
    /** `exact` is the canonical `opaque`, which holds a number as a `DynamoNumber`. */
    numbers: opaque.Numbers | 'exact',
): unknown => {
    const scalars: unknown[] = [
        null,
        someString(rng),
        rng() < 0.5,
        Uint8Array.from([Math.floor(rng() * 256)]),
    ]
    // a number is in the domain only once the caller has said what to do with `N`.
    // `refuse` draws no number, because the policy refuses every `N`.
    if (numbers === 'lossy') {
        scalars.push(pickFrom(rng, [0, 1, -1, 1.5, 0.1, -0.25, 1e20, 1e21]))
    }
    if (numbers === 'exact') {
        scalars.push(orThrow(DynamoNumber.from(someDecimal(rng))))
    }
    const scalar = () => pickFrom(rng, scalars)
    if (size <= 0) return scalar()
    return pickFrom(rng, [
        scalar(),
        Array.from({ length: Math.floor(rng() * DRAWN_LENGTHS) }, () =>
            someUnknown(rng, size - 1, numbers),
        ),
        Object.fromEntries(
            Array.from(
                { length: Math.floor(rng() * DRAWN_LENGTHS) },
                (_, i) => [`k${i}`, someUnknown(rng, size - 1, numbers)],
            ),
        ),
        numbers === 'exact' && rng() < 0.5
            ? new Set([orThrow(DynamoNumber.from(someDecimal(rng)))])
            : new Set([someString(rng), someString(rng)].sort()),
    ])
}

const shrinkUnknown = (value: unknown): readonly unknown[] => {
    if (value === null) return []
    if (typeof value === 'string') return [null, ...shrinkString(value)]
    if (typeof value === 'number') return [null, ...shrinkNumber(value)]
    if (value instanceof DynamoNumber) return [null]
    if (typeof value === 'boolean') return value ? [null, false] : [null]
    if (value instanceof Uint8Array) {
        return value.length === 0 ? [null] : [null, new Uint8Array(0)]
    }
    if (Array.isArray(value)) {
        return [null, ...shrinkSequence(value, shrinkUnknown, 0)]
    }
    if (value instanceof Set) {
        // never to empty: DynamoDB refuses an empty set, so it is not a smaller counterexample
        return [
            null,
            ...shrinkSequence([...value], undefined, 1).map((x) => new Set(x)),
        ]
    }
    if (typeof value === 'object') {
        return [
            null,
            ...Object.keys(value).map((k) => {
                const { [k]: _dropped, ...rest } = value as Record<
                    string,
                    unknown
                >
                return rest
            }),
        ]
    }
    return [null]
}

const SAMPLE_LIMIT = 200

/** Below this keep-rate, a property run is quietly smaller than it looks. */
const THIN_SEARCH = 0.5
const MIN_ACCEPTED_FOR_RATE = 20

/**
 * Draws from a wider codec until the predicate accepts. A predicate that rejects most draws does not
 * fail. It silently shrinks the search, so the sampler warns once, or calls `onThinSearch`.
 */
const bySampling = <Wide, Narrow extends Wide, Context>(
    draw: (rng: Rng, size: number, context: Context) => Wide,
    is: (value: Wide) => value is Narrow,
    what: string,
    onThinSearch?: (what: string, rate: number) => void,
): ((rng: Rng, size: number, context: Context) => Narrow) => {
    let attempts = 0
    let accepted = 0
    let warned = false

    return (rng, size, context) => {
        for (let i = 0; i < SAMPLE_LIMIT; i++) {
            attempts++
            const candidate = draw(rng, size, context)
            if (!is(candidate)) continue

            accepted++
            if (
                !warned &&
                accepted >= MIN_ACCEPTED_FOR_RATE &&
                accepted / attempts < THIN_SEARCH
            ) {
                warned = true
                const rate = accepted / attempts
                if (onThinSearch) {
                    onThinSearch(what, rate)
                } else {
                    console.warn(
                        `[rotorise] generating ${what} keeps ${Math.round(rate * 100)}% of what it tries, so a property run is smaller than it looks. Pass \`arbitrary\` to refine(...) to say what one looks like.`,
                    )
                }
            }
            return candidate
        }
        throw new CodecError(
            `could not generate a value matching ${what} in ${SAMPLE_LIMIT} tries; pass \`arbitrary\` to say what one looks like`,
        )
    }
}

/**
 * One sampler per refinement, not per call. A fresh sampler forgets its keep-rate, so a thin search
 * would never be reported. Keyed by the def, the codec's identity here.
 */
const samplers = new WeakMap<
    object,
    (rng: Rng, size: number, drew: Draws) => unknown
>()

/**
 * What one generation drew: the count of values that came through a `held` read. A codec that declines
 * to write such a value fails (C), because the pair produced that value.
 */
type Draws = { reads: number }

/**
 * A value of the codec, and whether it came through the read of the pair. A value that `refine`
 * repaired is a stranger, so only an unrepaired raw draw counts as read.
 */
const generated = <T>(
    subject: AnyCodec,
    rng: Rng,
    size: number,
    refine?: (raw: T) => T,
): { readonly value: T; readonly throughRead: boolean } => {
    const drew: Draws = { reads: 0 }
    const raw = draw(subject, rng, size, drew) as T
    const value = refine ? refine(raw) : raw
    return { value, throughRead: drew.reads > 0 && value === raw }
}

/**
 * A value the codec can carry. The arbitraries live here, not on the codecs: an arbitrary baked into a
 * codec ships to production, and no bundler removes it. `size` bounds recursion.
 */
export const arbitraryOf = (codec: AnyCodec, rng: Rng, size: number): unknown =>
    draw(codec, rng, size, { reads: 0 })

const drawBase = (base: GroundKind, rng: Rng): unknown => {
    switch (base) {
        case 'string':
            return someString(rng)
        // the base's carrier is a `DynamoNumber`, and `someDecimal` already generates the
        // stored spellings the constructor normalises to
        case 'number':
            return orThrow(DynamoNumber.from(someDecimal(rng)))
        case 'boolean':
            return rng() < 0.5
        case 'null':
            return null
        case 'binary':
            return Uint8Array.from(
                Array.from({ length: Math.floor(rng() * BINARY_LENGTHS) }, () =>
                    Math.floor(rng() * 256),
                ),
            )
    }
}

const draw = (
    codec: AnyCodec,
    rng: Rng,
    size: number,
    drew: Draws,
): unknown => {
    const def = termOf(codec)
    switch (def.kind) {
        case 'prim':
            // one value, so there is nothing to pick between; several alternatives are a union of
            // literals and the union row picks the option
            return def.v !== undefined ? def.v : drawBase(def.base, rng)
        case 'opaq':
            return someUnknown(rng, size, 'exact')
        case 'held':
            /**
             * Without a stated `arbitrary`, draws from the inner codec and reads the draw, so the pair
             * produced the value. An arbitrary for the outer type could invent a value that `encode`
             * never makes.
             *
             * The conversion is called raw. The input is correct by construction, so a throw is an adapter bug.
             */
            if (def.arbitrary) return def.arbitrary(rng, size)
            // a numeric policy of `opaque` generates the JS values it holds. The derived arbitrary
            // would hand it an `NS` read, which the policy refuses
            if (def.via === 'opaqueLossy')
                return someUnknown(rng, size, 'lossy')
            if (def.via === 'opaqueRefuse')
                return someUnknown(rng, size, 'refuse')
            // the derived rule: the read of the pair, over a value of the inner codec. A read that
            // refuses the value is a partial `g`, so the draw is made again
            for (let tries = 0; tries < SAMPLE_LIMIT; tries++) {
                // `g` takes the held type of the inner codec, and `draw` answers `unknown`
                const read = def.g(
                    draw(codecOfTerm(def.inner), rng, size, drew) as never,
                )
                if (failed(read)) continue
                drew.reads++
                return read
            }
            throw new CodecError(
                `the read of this adapter refused ${SAMPLE_LIMIT} values of its inner codec, so a value of it cannot be generated; pass \`arbitrary\` to say what one looks like`,
            )
        case 'set': {
            const element = codecOfTerm(def.elem)
            return someSet(rng, element, () => draw(element, rng, size, drew))
        }
        case 'list': {
            const one = (element: Term) =>
                draw(codecOfTerm(element), rng, Math.max(0, size - 1), drew)
            const spread = def.spread
            // the declared positions have an arity to hit; the spread has none, so its length is
            // generated the way a list's always was
            // the length is drawn before the bound is read, so a draw at the bound leaves the
            // stream of the others as it was. At `size <= 0` the spread is empty, which stops a
            // recursion through a list
            const length = spread ? Math.floor(rng() * DRAWN_LENGTHS) : 0
            const middle =
                spread === undefined
                    ? []
                    : Array.from(
                          {
                              length:
                                  size <= 0 || holdsNoValue(spread)
                                      ? 0
                                      : length,
                          },
                          () => one(spread),
                      )
            return [...def.pre.map(one), ...middle, ...def.suf.map(one)]
        }
        case 'object': {
            const { fields, rest } = def.body
            const out: Record<string, unknown> = {}
            // generated first, so a declared name wins a collision: the spec is the authority on its names
            // only an open block puts undeclared names in the entity; a closed body leaves
            // nothing to generate
            const restCodec = rest && codecOfTerm(rest)
            if (restCodec) {
                for (
                    let extra = Math.floor(rng() * DRAWN_LENGTHS);
                    extra > 0;
                    extra--
                ) {
                    out[`rest${extra}`] = draw(
                        restCodec,
                        rng,
                        Math.max(0, size - 1),
                        drew,
                    )
                }
            }
            for (const name in fields) {
                const field = fields[name]
                if (field === undefined) continue
                // a term with no value leaves no draw: the field is always sparse
                const sparse =
                    size <= 0 || rng() < 0.5 || holdsNoValue(field.def)
                if (field.mark === 'optional' && sparse) continue
                // the key is always emitted; what varies is whether it holds a value
                if (field.mark === 'undefinable' && sparse) {
                    setOwn(out, name, undefined)
                    continue
                }
                setOwn(out, name, draw(codecOfTerm(field.def), rng, size, drew))
            }
            return out
        }
        case 'union': {
            // an option that holds no value is skipped, because a field with no value is sparse; a
            // union of no inhabited option draws through its options, and the `never` row refuses
            const inhabited = def.options.filter(
                (option) => !holdsNoValue(option),
            )
            const pool = inhabited.length > 0 ? inhabited : def.options
            // a union of no option admits no value, as `never` does, and `pickFrom` reads a list with a member
            if (pool.length === 0) throw new CodecError(noValueToGenerate)
            return draw(codecOfTerm(pickFrom(rng, pool)), rng, size, drew)
        }
        case 'refine': {
            const q = def.q
            if (q.arbitrary) return q.arbitrary(rng, size)
            let sample = samplers.get(def)
            if (!sample) {
                sample = bySampling(
                    (r: Rng, sz: number, context: Draws) =>
                        draw(codecOfTerm(def.inner), r, sz, context),
                    q.is as (value: unknown) => value is unknown,
                    q.what,
                    q.onThinSearch,
                )
                samplers.set(def, sample)
            }
            return sample(rng, size, drew)
        }
        case 'legacy':
            return draw(codecOfTerm(def.inner), rng, size, drew)
        case 'ref':
            // a `ref` that closes a cycle goes one level shallower each time, which is what stops a
            // recursive entity generating forever: the optional attribute that recurses is dropped
            // once the budget runs out. Any other `ref` spells its target in place, so it draws as
            // its target draws
            return draw(
                codecOfTerm(usedTargetOf(def)),
                rng,
                onCycle(def) ? size - 1 : size,
                drew,
            )
        // the one term with no inhabitant, so a property quantified over it has no input. A throw
        // and not a value: the switch's return type admits `undefined`, and falling through would
        // hand `undefined` to a round trip as though it were a value of this codec
        case 'never':
            throw new CodecError(noValueToGenerate)
        // a kind left out would draw `undefined`. This arm is the build error for it
        default:
            return def satisfies never
    }
}

/**
 * Deduplicates by the stored form, as the codec does. Two values that write one member would make a
 * set that the codec cannot carry back. The stored form is the map key, computed once per value:
 * an encode in the comparator ran O(n log n) times.
 */
const someSet = (
    rng: Rng,
    element: AnyCodec,
    one: () => unknown,
): ReadonlySet<unknown> => {
    const member = termMember(element.def)
    const count = 1 + Math.floor(rng() * DRAWN_LENGTHS)
    const byStored = new Map<string, unknown>()
    for (let i = 0; i < count; i++) {
        const value = one()
        const written = orThrow(encodeAny(element, value))
        byStored.set(String(member ? written[member] : written), value)
    }
    return new Set([...byStored.keys()].sort().map((key) => byStored.get(key)))
}

/** The shrinks of a value of a ground base. */
const shrinkBase = (base: GroundKind, value: unknown): readonly unknown[] => {
    switch (base) {
        case 'string':
            return shrinkString(value as string)
        case 'number':
            return shrinkDecimal((value as DynamoNumber).toString()).map(
                (digits) => orThrow(DynamoNumber.from(digits)),
            )
        case 'boolean':
            return value ? [false] : []
        case 'null':
            return []
        case 'binary': {
            const bytes = value as Uint8Array
            return bytes.length === 0
                ? []
                : [new Uint8Array(0), bytes.slice(0, bytes.length - 1)]
        }
    }
}

/** Values simpler than this one, cheapest reduction first. */
export const shrinkOf = (
    codec: AnyCodec,
    value: unknown,
): readonly unknown[] => {
    const def = termOf(codec)
    const shrinkAt = (inner: AnyCodec) => (x: unknown) => shrinkOf(inner, x)

    switch (def.kind) {
        /**
         * Towards the first alternative, the smallest one the schema names. A value outside the literals
         * shrinks to nothing.
         */
        case 'prim':
            // one value, so nothing smaller is admissible; a set of alternatives is a union, and
            // the union row shrinks towards its first option
            return def.v !== undefined ? [] : shrinkBase(def.base, value)
        case 'opaq':
            return shrinkUnknown(value)
        case 'held':
            // shrunk on the inner side, then handed back out. A caller who stated a shrink owns the answer,
            // because a partial pair cannot be shrunk through: the inner side would hand back values the conversion refuses.
            // `shrink`, `f` and `g` take the held type of the inner codec, which the term does not carry, so each call casts to `never`
            if (def.shrink) return def.shrink(value as never)
            if (isOpaqueSugar(def.via)) return shrinkUnknown(value)
            // `f` and `g` are partial maps: a value that `f` refuses has no shrink through the
            // inner codec, and a candidate that `g` refuses is no candidate
            return shrinkThrough(def.f(value as never), (inner) =>
                shrinkOf(codecOfTerm(def.inner), inner),
            ).flatMap((shrunk) => {
                const back = def.g(shrunk as never)
                return failed(back) ? [] : [back]
            })
        case 'set':
            // a minimum of one: DynamoDB refuses an empty set, so a shrink never empties it
            return shrinkSequence(
                [...(value as ReadonlySet<unknown>)],
                shrinkAt(codecOfTerm(def.elem)),
                1,
            ).map((shrunk) => new Set(shrunk))
        case 'list':
            if (def.pre.length === 0 && def.suf.length === 0 && def.spread)
                return shrinkSequence(
                    value as readonly unknown[],
                    shrinkAt(codecOfTerm(def.spread)),
                    0,
                )
            // a declared arity cannot shrink, so only the declared positions do. A spread could also
            // shorten, and does not: dropping an element changes the length that the declared part fixes.
            return [
                ...def.pre.map((element, i) => [element, i] as const),
                // the suffix aligns from the right, so its positions are counted back from the end
                ...def.suf.map(
                    (element, i) =>
                        [
                            element,
                            (value as readonly unknown[]).length -
                                def.suf.length +
                                i,
                        ] as const,
                ),
            ].flatMap(([element, i]) =>
                shrinkOf(
                    codecOfTerm(element),
                    (value as readonly unknown[])[i],
                ).map((smaller) => {
                    const copy = [...(value as readonly unknown[])]
                    copy[i] = smaller
                    return copy
                }),
            )
        case 'object': {
            const { fields, rest } = def.body
            const held = value as Record<string, unknown>
            const out: Record<string, unknown>[] = []
            // a name the open block holds is optional, so it drops and it shrinks through the block
            const open = Object.keys(held).filter(
                (name) => !Object.hasOwn(fields, name),
            )
            const restCodec = rest && codecOfTerm(rest)
            // dropping a whole attribute is the bigger reduction, so try it first
            if (restCodec) {
                for (const name of open) {
                    const { [name]: _dropped, ...kept } = held
                    out.push(kept)
                }
            }
            for (const name in fields) {
                const field = fields[name]
                if (field === undefined || alwaysWritten(field)) continue
                const { mark } = field
                if (!Object.hasOwn(held, name)) continue
                if (mark === 'undefinable') {
                    if (held[name] === undefined) continue
                    out.push({ ...held, [name]: undefined })
                    continue
                }
                const { [name]: _dropped, ...rest } = held
                out.push(rest)
            }
            for (const name in fields) {
                const field = fields[name]
                if (field === undefined || !Object.hasOwn(held, name)) continue
                for (const smaller of shrinkOf(
                    codecOfTerm(field.def),
                    held[name],
                )) {
                    out.push({ ...held, [name]: smaller })
                }
            }
            if (restCodec) {
                for (const name of open) {
                    for (const smaller of shrinkOf(restCodec, held[name])) {
                        out.push({ ...held, [name]: smaller })
                    }
                }
            }
            return out
        }
        case 'union': {
            // The option to shrink through is the one that admits the value, by the first match that
            // the union's own encode makes. An option behind a `ref`, a `held` or a `refine` admits
            // as an option written directly, which a match on the names of an object did not see
            const only = def.options.find((option) =>
                accepts(codecOfTerm(option), value),
            )
            return only ? shrinkOf(codecOfTerm(only), value) : []
        }
        case 'refine':
            return shrinkOf(codecOfTerm(def.inner), value).filter(holds(def.q))
        case 'legacy':
            return shrinkOf(codecOfTerm(def.inner), value)
        case 'ref':
            return shrinkOf(codecOfTerm(usedTargetOf(def)), value)
        case 'never':
            return []
        // a kind left out would never shrink and raise no error. This arm is the build error
        default:
            return def satisfies never
    }
}

type Difference = {
    readonly path: readonly (string | number)[]
    readonly ours: unknown
    readonly theirs: unknown
}

/**
 * The first place two values differ, depth first. It reports a path, not a whole-object diff,
 * because a migration needs the attribute that changes.
 */
export const firstDifference = (
    ours: unknown,
    theirs: unknown,
    path: readonly (string | number)[] = [],
): Difference | undefined => {
    if (structuralEquals(ours, theirs)) return undefined

    if (Array.isArray(ours) && Array.isArray(theirs)) {
        if (ours.length !== theirs.length) return { path, ours, theirs }
        // the arrays differ and hold one length, so one element differs
        const at = ours.findIndex((x, i) => !structuralEquals(x, theirs[i]))
        return firstDifference(ours[at], theirs[at], [...path, at])
    }

    const bothPlain =
        typeof ours === 'object' &&
        ours !== null &&
        !Array.isArray(ours) &&
        typeof theirs === 'object' &&
        theirs !== null &&
        !Array.isArray(theirs) &&
        !(ours instanceof Set) &&
        !(theirs instanceof Set) &&
        !(ours instanceof Uint8Array) &&
        !(theirs instanceof Uint8Array)

    if (bothPlain) {
        const left = ours as Record<string, unknown>
        const right = theirs as Record<string, unknown>
        for (const key of new Set([
            ...Object.keys(left),
            ...Object.keys(right),
        ])) {
            const deeper = firstDifference(left[key], right[key], [
                ...path,
                key,
            ])
            if (deeper) return deeper
        }
    }

    return { path, ours, theirs }
}

export type Reference<T> = {
    readonly marshall: (entity: T) => AttributeMap
    /** Only read parity uses it. */
    readonly unmarshall?: (item: AttributeMap) => unknown
}

/**
 * Checks a codec against the marshaller that wrote the table, over generated entities. Two halves:
 *
 * - **write parity**: the codec stores what the marshaller stored.
 * - **read parity**: the codec reads the rows that the marshaller wrote. A codec can write every new row
 *   correctly and still be unable to read the old rows.
 *
 * A divergence is reported as a path, such as `at breed.coat`.
 */
export const checkAgainst = <T>(
    subject: Checkable<T>,
    reference: Reference<T>,
    options: Pick<
        CheckOptions<T>,
        'count' | 'seed' | 'size' | 'refine' | 'filter'
    > = {},
): void => {
    const { count, seed, discard, next } = resolved(options)
    for (let i = 0; i < count; i++) {
        const { value: entity, throughRead } = next(
            subject as unknown as AnyCodec,
        )

        // Refusals are part of the comparison. Two marshallers that store the same bytes but refuse
        // different values are different marshallers. So neither side's failure ends the run; both are outcomes to compare.
        const ours = attempt(() => subject.unsafeEncode(entity))
        const theirs = attempt(() => reference.marshall(entity))

        if (ours.refused !== theirs.refused) {
            throw new CodecError(
                `write parity: ${ours.refused ? 'the codec refuses what the reference stores' : 'the codec stores what the reference refuses'}\n  entity  = ${show(entity)}\n  ours    = ${ours.refused ? `refused: ${ours.why}` : show(ours.value)}\n  theirs  = ${theirs.refused ? `refused: ${theirs.why}` : show(theirs.value)}`,
            )
        }
        if (ours.refused) {
            // both refuse a value the codec's own read produced: (C) fails for the codec
            if (throughRead) {
                throw unwritable('the codec', entity, seed, ours.why)
            }
            // a value that both sides refuse compares nothing, so the case is discarded
            discard('the codec and the reference both refused the value')
            i--
            continue
        }

        const written = firstDifference(ours.value, theirs.value)
        if (written) {
            throw new CodecError(
                `write parity: the codec and the reference store this differently${where(written)}\n  entity  = ${show(entity)}\n  ours    = ${show(written.ours)}\n  theirs  = ${show(written.theirs)}`,
            )
        }

        if (!reference.unmarshall) continue
        const row = theirs.value as AttributeMap
        const oursRead = attempt(() => subject.unsafeDecode(row))
        const theirsRead = attempt(() => reference.unmarshall?.(row))

        if (oursRead.refused !== theirsRead.refused) {
            throw new CodecError(
                `read parity: ${oursRead.refused ? 'the codec refuses a row the reference reads' : 'the codec reads a row the reference refuses'}\n  row     = ${show(row)}\n  ours    = ${oursRead.refused ? `refused: ${oursRead.why}` : show(oursRead.value)}\n  theirs  = ${theirsRead.refused ? `refused: ${theirsRead.why}` : show(theirsRead.value)}`,
            )
        }
        if (oursRead.refused) continue

        const read = firstDifference(oursRead.value, theirsRead.value)
        if (read) {
            throw new CodecError(
                `read parity: the codec and the reference read this row differently${where(read)}\n  row     = ${show(row)}\n  ours    = ${show(read.ours)}\n  theirs  = ${show(read.theirs)}`,
            )
        }
    }
}

/** A reference throws where a codec returns a `CodecError`. The comparison branches on `refused` alone. */
const attempt = (
    run: () => unknown,
): {
    readonly refused: boolean
    readonly value?: unknown
    readonly why?: string
} => {
    try {
        const value = run()
        return failed(value)
            ? { refused: true, why: value.message }
            : { refused: false, value }
    } catch (error) {
        return {
            refused: true,
            why: error instanceof Error ? error.message : String(error),
        }
    }
}

const where = (difference: Difference): string =>
    difference.path.length === 0 ? '' : ` at ${asPath(difference.path)}`

/**
 * The text of a thrown value. `show` throws on a cyclic object or a `BigInt`, and `String` throws on
 * an object with no prototype. A printer that throws would replace the reported failure, so each
 * throw falls to the next printer, and the last one never throws.
 */
const messageOf = (thrown: unknown): string => {
    if (thrown instanceof Error) return thrown.message
    try {
        return show(thrown)
    } catch {
        try {
            return String(thrown)
        } catch {
            return Object.prototype.toString.call(thrown)
        }
    }
}

const show = (value: unknown): string =>
    value instanceof Set
        ? `Set(${JSON.stringify([...value])})`
        : value instanceof Uint8Array
          ? `Uint8Array(${JSON.stringify([...value])})`
          : (JSON.stringify(value) ?? String(value))

/**
 * Two codecs that no caller can tell apart. The check compares the writes, the reads, and the refusals.
 * Two codecs that agree on each value but refuse different values are not the same codec.
 *
 * Values come from `a`. The check asks whether `b` is a faithful replacement for `a`.
 */
export const checkEquivalent = <T>(
    a: AttributeCodec<T>,
    b: AttributeCodec<T>,
    options: Pick<CheckOptions<T>, 'count' | 'seed' | 'size' | 'equals'> = {},
): void => {
    const { count, seed, equals, discard, next } = resolved<T>(options)
    for (let i = 0; i < count; i++) {
        const { value, throughRead } = next(a)

        const written = a.encode(value)
        const alsoWritten = b.encode(value)
        if (failed(written) !== failed(alsoWritten)) {
            throw new Disagreement(
                `these codecs disagree about whether ${show(value)} can be written, with seed ${seed}: ${
                    failed(written) ? `the first refused it (${written})` : ''
                }${failed(alsoWritten) ? `the second refused it (${alsoWritten})` : ''}`,
            )
        }
        if (failed(written) || failed(alsoWritten)) {
            // both refuse a value the first codec's own read produced: (C) fails for it
            if (throughRead) {
                throw unwritable('the first codec', value, seed, written)
            }
            // a value that both codecs refuse compares nothing, so the case is discarded
            discard('both codecs refused the value')
            i--
            continue
        }
        if (!equals(written, alsoWritten)) {
            throw new Disagreement(
                `these codecs write ${show(value)} differently, with seed ${seed}: ${show(written)} against ${show(alsoWritten)}`,
            )
        }

        const read = a.decode(written)
        const alsoRead = b.decode(written)
        if (failed(read) !== failed(alsoRead)) {
            throw new Disagreement(
                `these codecs disagree about whether ${show(written)} can be read, with seed ${seed}`,
            )
        }
        if (failed(read) || failed(alsoRead)) continue
        if (!equals(read, alsoRead)) {
            throw new Disagreement(
                `these codecs read ${show(written)} differently, with seed ${seed}: ${show(read)} against ${show(alsoRead)}`,
            )
        }
    }
}

/**
 * Checks that a held adapter inverts on the inner side: `encode(decode(i))` equals `i`.
 * An adapter that loses information on the way back in writes a different row on a read-modify-write.
 *
 * The other direction is not reachable. Without a stated `arbitrary`, `decode` is the only source of
 * held values, so each value the check makes is already in the image.
 */
export const checkIso = <C extends AnyCodec, T>(
    inner: C,
    adapt: {
        readonly encode: (value: T) => unknown
        readonly decode: (held: never) => T
    },
    options: Pick<CheckOptions<T>, 'count' | 'seed' | 'size' | 'equals'> = {},
): void => {
    const { count, seed, equals, next } = resolved<T>(options)
    for (let i = 0; i < count; i++) {
        const { value: held } = next(inner)
        // the adapter takes the held type of its codec, and `next` answers the erased value
        const back = adapt.encode(adapt.decode(held as never))
        if (!equals(back, held)) {
            throw new CodecError(
                `this adapter is not an isomorphism, with seed ${seed}: ${show(held)} came back as ${show(back)}`,
            )
        }
    }
}
