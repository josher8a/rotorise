import type { ErrorMessage } from '../utils'
import type {
    AttributeMap,
    AttributeName,
    AttributeValue,
    StoredItem,
} from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    AttributeOf,
    Closed,
    Decoded,
    Marks,
} from './build'
import { codecOfTerm } from './capabilities'
import type { Clause } from './clause'
import { clauseOf, opened } from './clause'
import { codecAtLevel, termOf } from './denote'
import type { IsUnion } from './derivedItem'
import type {
    Cycles,
    DecodeFrames,
    ElementOf,
    Formula,
    GuardStep,
    ItemFrontier,
    Member,
    Narrowed,
    PathTerminal,
    Reached,
    Refused,
    Restriction,
    Segment,
    Selection,
    Spoken,
    Step,
    StoredText,
    TermPathEncoded,
    TermPathValue,
    UnionKeys,
    ValueAt,
    Wide,
    Within,
    WrittenMembers,
} from './frontier'
import {
    admitsNothing,
    asIndex,
    including,
    nothing,
    refusedAt,
    segmentsIn,
} from './frontier'
import type {
    HoldsFree,
    KindOfFrames,
    MembersKept,
    NarrowFrames,
    Norm,
    OffersAt,
    StepFrames,
} from './pathModel'
import { type LibraryInner, never } from './prisms'
import type { Result } from './result'
import {
    asPath,
    CodecError,
    emptyNameReason,
    failed,
    isEmptyName,
    orThrow,
} from './result'
import type { Marked } from './scope'
import { itemMark } from './scope'
import type { Precondition } from './scoped'
import {
    agrees,
    callerApart,
    childAt,
    flatOf,
    guardAt,
    sideOf,
    storedApart,
} from './scoped'
import { below } from './separation'
import { item } from './sums'
import type {
    IndexMark,
    itemOfMarker,
    itemTermMarker,
    locatedFrom,
    ObjectTermOf,
    OfParts,
    OptionsMark,
    Term,
    TermOf,
} from './term'
import {
    locatedSlot,
    member as memberOf,
    nodeOf,
    openRefusal,
    sameTerm,
    targetOf,
    usedTargetOf,
} from './term'
import { own } from './value'

/** A segment never throws, so the option order of a union never decides whether the answer is a value or a refusal. */
export const codecsAtSegment = (
    codec: AnyCodec,
    segment: string | number,
    cycles: Cycles,
): readonly AnyCodec[] | CodecError => {
    const def = codec.def
    const container = typeof segment === 'number' ? 'L' : 'M'
    let stored = memberOf(def)
    if (def.kind === 'held' || def.kind === 'refine')
        stored = memberOf(def.inner, printedNode(cycles))
    // a `legacy` reads its stored term as well, so it stores the member that the two terms agree on
    if (def.kind === 'legacy') stored = memberOf(def, printedNode(cycles))
    // A member stored in another container leaves the frontier: the store refuses the segment.
    const apart = stored !== undefined && stored !== container
    switch (def.kind) {
        // a name the body does not declare falls in the open block, where there is one
        case 'object': {
            if (apart) return []
            const { fields, rest } = def.body
            const field = own(fields, String(segment))
            return [
                field
                    ? codecOfTerm(field.def)
                    : rest
                      ? codecOfTerm(rest)
                      : never,
            ]
        }
        case 'list': {
            if (apart || typeof segment !== 'number') return []
            const at = def.pre[segment]
            if (at) return [codecOfTerm(at)]
            if (def.suf.length > 0) {
                return new CodecError(
                    `a path cannot go to position ${segment} of a list with a suffix: the codec at a position past the prefix depends on the length of the value, and a path carries no length. Address a position in the prefix, or the list itself`,
                )
            }
            return [def.spread ? codecOfTerm(def.spread) : never]
        }
        case 'union':
            return acrossVariants(
                def.options.map((option) => codecOfTerm(option)),
                segment,
                cycles,
            )
        case 'refine':
            if (apart) return []
            return new CodecError(
                `a path cannot go into \`refine\` at '${segment}': the predicate reads the whole value, and a write at the path writes one part of the value without the predicate. Address the refined attribute itself`,
            )
        case 'legacy':
            if (apart) return []
            return new CodecError(
                `a path cannot go into \`legacy\` at '${segment}': an older encoding of the attribute has another shape, and a path addresses the current shape only. Address the attribute itself`,
            )
        case 'held':
            if (apart) return []
            return new CodecError(
                `a path cannot go into an adapter at '${segment}': the adapter converts the whole value, and a write at the path writes one part of the stored value without the conversion. Address the attribute itself`,
            )
        case 'ref':
            return codecsAtSegment(
                codecOfTerm(usedTargetOf(def)),
                segment,
                cycles,
            )
        // `opaque` admits every value, so the codec at each segment is `opaque` again
        case 'opaq':
            return [codec]
        // A set is unordered, so no document path addresses a member of one.
        case 'prim':
        case 'set':
        case 'never':
            return []
        // A kind with no row fails the build here, so a new container cannot enter a segment in silence.
        default:
            return def satisfies never
    }
}

/** The leaf that the printed graph shows at an entry of a cycle: a `ref` that no scope binds. */
const entryLeaf: Term = { kind: 'ref', slot: { name: 'entry' } }

/**
 * Follows the targets of the `ref` terms. A term in `cycles` answers `entryLeaf`, and a `ref` with
 * no target answers itself.
 */
const printedNode =
    (cycles: Cycles) =>
    (t: Term): Term => {
        let at = t
        for (;;) {
            if (cycles.has(at)) return entryLeaf
            if (at.kind !== 'ref') return at
            const target = targetOf(at)
            if (target === undefined) return at
            at = target
        }
    }

/**
 * Codecs of one term count once, and the first declared one stays. A variant that refuses refuses
 * the whole answer, because the reach of that variant is unknown.
 */
const acrossVariants = (
    variants: readonly AnyCodec[],
    segment: string | number,
    cycles: Cycles,
): readonly AnyCodec[] | CodecError => {
    let reached: readonly AnyCodec[] = []
    for (const variant of variants) {
        const children = codecsAtSegment(variant, segment, cycles)
        if (children instanceof CodecError) return children
        for (const child of children) reached = including(reached, child)
    }
    return reached
}

/**
 * The head of a codec of the frontier, through its `ref`s. `narrow`, the selections and their guards
 * read the options of a codec here, so a codec at a recursive place splits into the options of its
 * union for each of them, and `narrow` and `drop` stay complements there.
 */
export const headOf = (codec: { readonly def: Term }): Term => {
    let t = codec.def
    while (t.kind === 'ref') t = usedTargetOf(t)
    return t
}

/**
 * The test reads the caller views: an option is dropped where the apartness test shows that it
 * writes no value that the clause writes. The test is sound and not complete, so the kept options
 * contain `∃_π` on the values (`narrowV`), on the leg that `extract` reads, so one option map serves
 * both. A test on the stored views keeps an option that shares only an attribute with the
 * clause: `number(1)` and `decimal('1')` store `N "1"`, and write `1` and `'1'`
 * (`pattern_reading_off_compat`).
 */
const narrowAcross = (
    frontier: readonly AnyCodec[],
    clause: Term,
): readonly AnyCodec[] => {
    const apart = (t: Term) => callerApart(clause, t)
    let kept: readonly AnyCodec[] = []
    for (const one of frontier) {
        const t = headOf(one)
        if (t.kind !== 'union') {
            if (!apart(t)) kept = including(kept, one)
            continue
        }
        // A narrow keeps one codec of the place: the union of the kept options, with its keys. A write
        // at the place replaces the value, so the kept options are one codec, and a later selection
        // reads the tag of the union. One kept option keeps the union too: an option that is a union
        // stays one option, so a second narrow by the same clause keeps the same options
        const options = t.options.filter((option) => !apart(option))
        if (options.length === 0) continue
        kept = including(
            kept,
            codecOfTerm(
                t.keys
                    ? { kind: 'union', options, keys: t.keys }
                    : { kind: 'union', options },
            ),
        )
    }
    // A narrow that keeps no option leaves the bottom of the place, as `extract` of nothing gives
    return kept.length > 0 ? kept : [never]
}

/**
 * The conjunction of the guard steps makes a write at the path safe. An item that meets it holds a
 * value that the located codec keeps.
 */
export const preconditionsOf = (
    steps: readonly GuardStep[],
): Result<readonly Precondition[]> => {
    const preconditions: Precondition[] = []
    const prefix: (string | number)[] = []
    for (const one of steps) {
        if (typeof one !== 'object') {
            prefix.push(one)
            continue
        }
        const read = formulaAt(one, [...prefix])
        if (read instanceof CodecError) return read
        preconditions.push(...read)
    }
    return preconditions.map(chunked)
}

/** DynamoDB refuses an `IN` of more than 100 operands in a condition expression. */
const inOperands = 100

/** A longer list of literals is an `or` of lists that DynamoDB accepts, with the same meaning. */
const chunked = (one: Precondition): Precondition => {
    if ('not' in one) return { not: chunked(one.not) }
    if ('or' in one) return { or: one.or.map(chunked) }
    if ('and' in one) return { and: one.and.map(chunked) }
    if (!('in' in one) || one.in.length <= inOperands) return one
    const lists: Precondition[] = []
    for (let i = 0; i < one.in.length; i += inOperands) {
        const [first, ...rest] = one.in.slice(i, i + inOperands)
        if (first !== undefined)
            lists.push({ segments: one.segments, in: [first, ...rest] })
    }
    return { or: lists }
}

/** One precondition for a conjunction: the conjunct itself where the conjunction has one. */
const allOf = (conjuncts: readonly Precondition[]): Precondition => {
    const [only, ...more] = conjuncts
    return only !== undefined && more.length === 0 ? only : { and: conjuncts }
}

/** The conjuncts of a formula of the guard at a place. */
const formulaAt = (
    one: Formula,
    prefix: readonly (string | number)[],
): Result<readonly Precondition[]> => {
    if (one.kind === 'and' || one.kind === 'or') {
        const parts: (readonly Precondition[])[] = []
        for (const part of one.of) {
            const read = formulaAt(part, prefix)
            if (read instanceof CodecError) return read
            parts.push(read)
        }
        return one.kind === 'and' ? parts.flat() : [{ or: parts.map(allOf) }]
    }
    if (one.kind === 'not') {
        const read = formulaAt(one.of, prefix)
        return read instanceof CodecError ? read : [{ not: allOf(read) }]
    }
    if (one.kind === 'at') return formulaAt(one.of, [...prefix, one.name])
    if (one.kind === 'type')
        return prefix.length === 0
            ? new CodecError(
                  'the item is a map, so no precondition states another type at the root',
              )
            : [{ segments: prefix, type: one.type }]
    const read =
        one.kind === 'within'
            ? withinClauses(one, prefix)
            : [{ step: one, prefix }]
    if (read instanceof CodecError) return read
    const preconditions: Precondition[] = []
    for (const { step, prefix } of read) {
        const fields = Object.entries(step.body.fields)
        const side = sideOf(step, 'raw')
        // A flat scope is refused for an unguarded cycle of refs or a wall. Then no path records the clause.
        if (side === undefined && fields.length > 0) {
            return new CodecError(
                `the clause at '${asPath(prefix)}' has no scoped form, so no precondition reads it`,
            )
        }
        for (const [key, field] of fields) {
            if (side === undefined) break
            // `in`, `type` and `exists` each hold only where the attribute exists
            if (field.mark !== 'req') {
                return new CodecError(
                    `'${asPath([...prefix, key])}' gives no exact precondition: the clause does not require the key, and a condition on the path would refuse an item that holds no attribute there`,
                )
            }
            const at = guardAt(
                side,
                childAt(side, field.def, false),
                [...prefix, key],
                side.bodies.length + 1,
            )
            if (at.inexact) {
                return new CodecError(
                    `'${asPath(at.inexact.segments)}' gives no exact precondition: the clause stores ${at.inexact.what} there, and a condition on the path would admit more than the clause`,
                )
            }
            preconditions.push(...at.conjuncts)
        }
    }
    return preconditions
}

/**
 * The guard of a restriction: each factor at the place, as a clause one level up. At the root, a
 * factor is the clause itself. A clause names keys only, so a restriction at an element of a list
 * states no precondition.
 */
const withinClauses = (
    within: Within,
    prefix: readonly (string | number)[],
):
    | readonly { step: Clause; prefix: readonly (string | number)[] }[]
    | CodecError => {
    const last = prefix.at(-1)
    const read: { step: Clause; prefix: readonly (string | number)[] }[] = []
    for (const factor of within.factors) {
        const def = opened(factor)
        if (last === undefined) {
            if (def.kind !== 'object') {
                return new CodecError(
                    'the value at the root lies in a factor that is no object, so no clause states it',
                )
            }
            read.push({ step: def, prefix })
            continue
        }
        if (typeof last === 'number') {
            return new CodecError(
                `the place '${asPath(prefix)}' is an element of a list, and a clause names keys only`,
            )
        }
        read.push({
            step: {
                kind: 'object',
                body: {
                    fields: { [last]: { kind: 'field', mark: 'req', def } },
                    rest: { kind: 'opaq' },
                },
            },
            prefix: prefix.slice(0, -1),
        })
    }
    return read
}

/**
 * A path that several variants declare differently. Its codec is `never`, so a write refuses and no
 * attribute is read. A `partial` path holds a codec that admits nothing, so a write would leave an
 * item of another variant unreadable.
 */
const unresolvedAt = (path: string, partial: boolean): AnyCodec =>
    refusedAt(
        new CodecError(
            partial
                ? `'${path}' is declared by some variants only, so a write at this path would leave an item of another variant that no variant reads. Call \`narrow(object({...}))\` to keep the variants that declare it.`
                : `'${path}' is declared differently in different variants, so this path cannot say which codec to encode with. Call \`narrow(object({...}))\` to keep the variants that agree, for example \`narrow(object({ type: string('A') }))\` where \`type\` is the discriminator.`,
            partial ? 'someVariants' : 'ambiguous',
        ),
    )

/**
 * An attribute path. Optionality is stripped at every level, so a path to an optional value is well
 * formed whether or not the value exists.
 *
 * A map offers `at(key)` and no bracket hop, because a hop in digits is a position.
 */
export type PathOf<T, F = unknown> = PathTerminal<T> &
    PathBody<NonNullable<T>, F>

type PathBody<T, F> = [T] extends [readonly unknown[]]
    ? // a list with no value offers no position, because the walk answers a position of it as vacant
      [T[number]] extends [never]
        ? Record<never, never>
        : PathList<T[number]>
    : [T] extends [object]
      ? {
            readonly [K in HopNames<Unlisted<T>>]: PathOf<
                ValueAt<T, K>,
                ChildAt<F, K>
            >
        } & PathRecord<Unlisted<T>> &
            PathNarrowing<T, F>
      : Record<never, never>

/** The members of a place that are no list. A list offers positions and no name. */
type Unlisted<T> = Exclude<T, readonly unknown[]>

type MembersOf<C> = C extends OptionsMark<
    infer Options extends readonly unknown[]
>
    ? C extends IndexMark<infer Ix>
        ? Ix extends readonly ['keys', readonly string[]]
            ? WholeMembers<MembersOf<Options[number]>>
            : MembersOf<Options[number]>
        : MembersOf<Options[number]>
    : C extends {
            readonly spec: infer Spec
            readonly rest: infer Rest
        }
      ? { readonly spec: Spec; readonly rest: Rest; readonly t: Decoded<C> }
      : unknown

/**
 * The members of a dissection: the tag table maps each literal to one member whole, so a selection
 * keeps or drops each member whole, as the run time slices each codec of the frontier alone.
 */
type WholeMembers<M> = M extends { readonly spec: unknown }
    ? M & { readonly whole: true }
    : M

export type CodecAt<M, K> = M extends Spoken
    ? K extends keyof M['spec']
        ? Marks<M['spec'][K]>
        : M['rest'] extends AnyCodec
          ? M['rest']
          : never
    : unknown

export type ChildAt<F, K> = unknown extends F
    ? unknown
    : MembersOf<CodecAt<F, K>> extends infer Next
      ? [Next] extends [never]
          ? unknown
          : Next
      : unknown

/**
 * Merging every member's keys fails where the members disagree about kind, so a clause picks the
 * members first. `narrow` adds no segment to the path.
 */
type PathNarrowing<T, F> = IsUnion<T> extends true
    ? {
          /**
           * Narrows to the members that the clause does not separate. Below a list, an adapter, a `ref`,
           * or in a `tableEntry`, the type separates the decoded types only, so it is coarser.
           */
          narrow<const P extends AnyCodec>(
              pattern: P,
          ): unknown extends F
              ? PathOf<NarrowedBy<T, P>>
              : PathOf<KeptByMeet<F, P>['t'], KeptByMeet<F, P>>
      }
    : unknown

/**
 * The decoded types state the clause of an object pattern key by key. A pattern of another kind
 * separates a member where the member shares no value with an object of the pattern, so the type is
 * coarser there. Each member at a place that narrows is an object, and TypeScript keeps an object
 * type beside `string`, so the test reads the objects of the pattern alone.
 */
export type NarrowedBy<T, P> = P extends { readonly spec: infer C }
    ? Narrowed<T, C>
    : T extends unknown
      ? [T & Extract<Decoded<P>, object>] extends [never]
          ? never
          : T
      : never
type KeptByMeet<F, P> = P extends { readonly spec: infer C }
    ? Kept<F, C>
    : F extends Member
      ? [F['t'] & Extract<Decoded<P>, object>] extends [never]
          ? never
          : F
      : never

export type Kept<F, C> = F extends Member
    ? ClauseApart<F, C> extends true
        ? never
        : F
    : never

/** Whether a clause separates an object, on the stored side. An object with no codec at a clause key is apart. */
type ClauseApart<X, C> = true extends {
    [K in keyof C]: [CodecAt<X, K>] extends [never]
        ? true
        : StoredApart<CodecAt<X, K>, C[K]>
}[keyof C]
    ? true
    : false

/**
 * Whether two codecs store attributes that cannot meet. Coarser than the walk of `at`: two lists are
 * never apart here, and a caller's adapter over a literal pins nothing here.
 */
type StoredApart<X, Y> = [
    WrittenMembers<AttributeOf<X>> & WrittenMembers<AttributeOf<Y>>,
] extends [never]
    ? true
    : [X, Y] extends [Spoken, { readonly spec: infer Spec }]
      ? ClauseApart<X, Spec>
      : [StoredPin<X>] extends [never]
        ? false
        : [StoredPin<Y>] extends [never]
          ? false
          : [StoredPin<X> & StoredPin<Y>] extends [never]
            ? true
            : false

/** The stored texts that the term of a codec pins, or `never` where the term pins no literal. */
export type StoredPin<C> = StoredPinAt<TermOf<C>, []>
type StoredPinAt<T, Env> = Norm<T, Env> extends [infer N, infer E]
    ? StoredPinOf<N, E>
    : never
type StoredPinOf<N, E> = N extends ['prim', ['literal', unknown, infer V]]
    ? StoredText<V>
    : // a union pins a text only where every option pins one, so no option escapes a clause
      N extends ['union', infer Os extends unknown[]]
      ? true extends {
            [I in keyof Os]: [StoredPinAt<Os[I], E>] extends [never]
                ? true
                : false
        }[number]
          ? never
          : { [I in keyof Os]: StoredPinAt<Os[I], E> }[number]
      : N extends ['refine', infer I, ...unknown[]]
        ? StoredPinAt<I, E>
        : [LibraryInner<N>] extends [never]
          ? never
          : StoredPinAt<LibraryInner<N>, E>

/** The names that a path offers as a hop on an object. An index signature and a name in digits give no hop. */
type HopNames<T> = T extends unknown
    ? keyof { [K in keyof T as HopName<K>]: unknown }
    : never
/** `Record<never, never>` is no subtype of `Record<K, unknown>`, because a declared name is a required property. */
type HopName<K> = K extends number
    ? never
    : K extends string
      ? Record<never, never> extends Record<K, unknown>
          ? never
          : K extends `${number}`
            ? never
            : K
      : K

type MapKeys<T> = T extends unknown
    ? keyof { [K in keyof T as MapKey<K>]: unknown }
    : never
/** The complement of `HopName`: an index key is a map key, not a hop. */
type MapKey<K> = K extends string
    ? Record<never, never> extends Record<K, unknown>
        ? K
        : never
    : never

/**
 * A map of keys that are not known ahead of time. Its only access is `at(key)`, because a hop in digits
 * is a list position.
 */
type PathRecord<T> = [MapKeys<T>] extends [never]
    ? unknown
    : { at(key: MapKeys<T>): PathOf<ValueAt<T, MapKeys<T>>> }

/**
 * A list, indexed by `at`. Not a mapped tuple: `Array.prototype.at` returns `| undefined` and would
 * shadow this one.
 */
type PathList<Element> = {
    readonly [index: number]: PathOf<Element>
    at(index: number): PathOf<Element>
}
type StepAt<H, S> = H extends ['term', infer Fs, infer T, infer F, unknown]
    ? StepTerm<Fs, NonNullable<T>, F, OffersAt<Fs>, S>
    : H extends ['path', infer T, infer F]
      ? StepPath<NonNullable<T>, F, S>
      : Refused
type StepTerm<Fs, T, F, O, S> = S extends string
    ? string extends S
        ? [Extract<O, ['open']>] extends [never]
            ? Refused
            : ['path', ValueAt<T, string>, unknown]
        : [S] extends [Extract<O, ['name', unknown]>[1]]
          ? [
                'term',
                StepFrames<['name', S], Fs>,
                ValueAt<T, S>,
                ChildAt<F, S>,
                false,
            ]
          : [Extract<O, ['open']>] extends [never]
            ? Refused
            : [
                  'term',
                  StepFrames<['name', S], Fs>,
                  ValueAt<T, S>,
                  ChildAt<F, S>,
                  false,
              ]
    : S extends number
      ? [Extract<O, ['pos']>] extends [never]
          ? Refused
          : number extends S
            ? ['path', ElementOf<T>, unknown]
            : ['term', StepFrames<['pos', S], Fs>, ElementOf<T>, unknown, false]
      : Refused
type StepPath<T, F, S> = [T] extends [readonly unknown[]]
    ? [T[number]] extends [never]
        ? Refused
        : S extends number
          ? ['path', T[number], unknown]
          : Refused
    : [T] extends [object]
      ? S extends string
          ? [S] extends [UnionKeys<T>]
              ? ['path', ValueAt<T, S>, ChildAt<F, S>]
              : Refused
          : Refused
      : Refused

type OfferedAt<H> = H extends ['term', infer Fs, unknown, unknown, unknown]
    ? OffersAt<Fs> extends infer O
        ?
              | Extract<O, ['name', unknown]>[1]
              | ([Extract<O, ['open']>] extends [never] ? never : string)
              | ([Extract<O, ['pos']>] extends [never] ? never : number)
        : never
    : H extends ['path', infer T, unknown]
      ? [NonNullable<T>] extends [readonly unknown[]]
          ? number
          : [NonNullable<T>] extends [object]
            ? UnionKeys<NonNullable<T>> & string
            : never
      : never

type WalkAt<H, S> = H extends Wide
    ? Wide
    : S extends readonly [infer Head, ...infer Tail]
      ? WalkAt<StepAt<H, Head>, Tail>
      : S extends readonly []
        ? H
        : Wide

type ResolvesAt<H> = H extends ['term', infer Fs, unknown, unknown, unknown]
    ? [KindOfFrames<Fs>] extends ['resolved']
        ? unknown
        : ErrorMessage<`[at] the path is ${KindOfFrames<Fs> & string}: no one codec stands at the path`>
    : H extends ['path', unknown, unknown]
      ? unknown
      : ErrorMessage<'[at] no codec stands at the path'>

type NoSegment<O> = ErrorMessage<'[at] the place offers no such segment'> & {
    readonly '[at] the place offers': O
}

/**
 * A literal with a `-`, a `.` or an `e` is no position. The run time decides a wide `number`, and
 * refuses `NaN`, `Infinity` and an unsafe integer.
 */
type NoPosition<N> = [N] extends [number]
    ? number extends N
        ? false
        : `${N}` extends `${string}${'-' | '.' | 'e'}${string}`
          ? true
          : false
    : false

/**
 * The check of a tuple path, an intersection with the parameter, so a refusal lands on the segment
 * that the place does not offer.
 */
type CheckPath<H, S, Done extends readonly unknown[] = []> = H extends
    | Wide
    | Refused
    ? unknown
    : S extends readonly [infer Head, ...infer Tail]
      ? [Head] extends ['']
          ? readonly [
                ...Done,
                Head &
                    ErrorMessage<`[at] a name has a character, because ${typeof emptyNameReason}`>,
                ...Tail,
            ]
          : NoPosition<Head> extends true
            ? readonly [
                  ...Done,
                  Head &
                      ErrorMessage<'[at] a position is a non-negative safe integer, because DynamoDB reads no other position'>,
                  ...Tail,
              ]
            : StepAt<H, Head> extends infer N
              ? N extends Refused
                  ? readonly [...Done, Head & NoSegment<OfferedAt<H>>, ...Tail]
                  : N extends ['term', infer Fs, unknown, unknown, unknown]
                    ? [KindOfFrames<Fs>] extends ['vacant' | 'refused']
                        ? readonly [
                              ...Done,
                              Head &
                                  ErrorMessage<`[at] the path is ${KindOfFrames<Fs> & string} from this segment: no one codec stands at the path`>,
                              ...Tail,
                          ]
                        : CheckPath<N, Tail, [...Done, Head]>
                    : CheckPath<N, Tail, [...Done, Head]>
              : never
      : S extends readonly []
        ? ResolvesAt<H>
        : unknown

/**
 * Completes a segment without accepting a path that the check refuses. The editor blocks inference
 * at the element it completes, so that element infers as `unknown`.
 */
export type CompleteAt<H, S> = S extends readonly unknown[]
    ? unknown extends S[number]
        ? CompletePath<H, S>
        : never
    : never
type CompletePath<H, S, Done extends readonly unknown[] = []> = H extends
    | Wide
    | Refused
    ? never
    : S extends readonly [infer Head, ...infer Tail]
      ? unknown extends Head
          ? 0 extends 1 & Head
              ? never
              : readonly [...Done, OfferedAt<H>, ...Tail]
          : CompletePath<StepAt<H, Head>, Tail, [...Done, Head]>
      : never
/** An item starts at its root, which writes a row. Any other codec starts at its own term. */
export type StartOf<C> = C extends {
    readonly [locatedFrom]?: [infer H, RootKind]
}
    ? unknown extends H
        ? StartOfCodec<C>
        : H
    : StartOfCodec<C>
type StartOfCodec<C> = C extends { readonly [itemOfMarker]?: [infer U] }
    ? unknown extends U
        ? StartOfItem<C>
        : ['term', [[TermOf<U>, []]], Decoded<U>, MembersOf<U>, true]
    : StartOfItem<C>
type StartOfItem<C> = C extends {
    readonly [itemMark]: true
    readonly spec: infer Spec
    readonly rest: infer Rest
    readonly unsafeDecode: (this: Closed, item: StoredItem) => infer T
}
    ? [
          'term',
          [
              [
                  C extends { readonly [itemTermMarker]?: [infer Tm] }
                      ? [Tm] extends [OfParts]
                          ? ObjectTermOf<Spec, Rest>
                          : Tm
                      : ObjectTermOf<Spec, Rest>,
                  [],
              ],
          ],
          T,
          ItemFrontier<T, Spec, Rest>,
          true,
      ]
    : ['term', [[TermOf<C>, []]], Decoded<C>, MembersOf<C>, false]

/**
 * The codec at a place. The root of an item writes and reads a row. A place that holds no one codec
 * refuses each value on use, so a `narrow` that keeps several options can continue.
 */
export type FocusAt<H, R extends RootKind> = H extends Wide
    ? AnyCodec & { readonly [locatedFrom]?: [Wide, R] }
    : H extends ['term', infer Fs, unknown, unknown, infer Root]
      ? Root extends true
          ? LocatedRow<
                [KindOfFrames<Fs>] extends ['resolved']
                    ? Exclude<TermPathValue<Fs>, undefined>
                    : unknown,
                H,
                R
            >
          : TermPathEncoded<Fs> extends infer A extends AttributeValue
            ? [KindOfFrames<Fs>] extends ['resolved']
                ? LocatedCodec<Exclude<TermPathValue<Fs>, undefined>, A, H, R>
                : LocatedCodec<unknown, AttributeValue, H, R>
            : never
      : H extends ['path', infer T, unknown]
        ? LocatedCodec<Exclude<T, undefined>, AttributeValue, H, R>
        : // a refused place follows a refusal of the type, and keeps the codec usable after it
          LocatedCodec<unknown, AttributeValue, Refused, R>

type NarrowAt<H, C> = H extends Wide
    ? Wide
    : H extends ['term', infer Fs, infer T, infer F, infer Root]
      ? HoldsFree<Fs> extends true
          ? NarrowPath<NonNullable<T>, F, C>
          : NarrowFrames<Fs, TermOf<C>> extends infer K
            ? K extends []
                ? // a clause that keeps no option leaves the bottom, as at run time
                  ['path', never, never]
                : [
                      'term',
                      K,
                      DecodeFrames<K>,
                      MembersKept<F, TermOf<C>, true>,
                      Root,
                  ]
            : never
      : H extends ['path', infer T, infer F]
        ? NarrowPath<NonNullable<T>, F, C>
        : Refused
type NarrowPath<T, F, C> = [T] extends [never]
    ? // a narrow of the bottom keeps no option, as at run time
      ['path', never, never]
    : [T] extends [readonly unknown[]]
      ? Refused
      : [T] extends [object]
        ? IsUnion<T> extends true
            ? unknown extends F
                ? ['path', NarrowedBy<T, C>, unknown]
                : ['path', KeptByMeet<F, C>['t'], KeptByMeet<F, C>]
            : Refused
        : Refused

type CheckNarrow<H, C> = H extends Wide
    ? unknown
    : H extends ['term', infer Fs, infer T, infer F, unknown]
      ? HoldsFree<Fs> extends true
          ? CheckNarrowPath<NonNullable<T>, F, C>
          : unknown
      : H extends ['path', infer T, infer F]
        ? CheckNarrowPath<NonNullable<T>, F, C>
        : ErrorMessage<'[narrow] no codec stands at the path'>
type CheckNarrowPath<T, F, C> = NarrowPath<T, F, C> extends Refused
    ? ErrorMessage<'[narrow] the codec at the path is no union'>
    : unknown

export type LocatedCodec<
    T,
    A extends AttributeValue = AttributeValue,
    P = unknown,
    R extends RootKind = RootKind,
> = AttributeCodec<T, A> & {
    readonly [locatedFrom]?: [P, R]
}

type LocatedRow<T, P, R extends RootKind> = {
    readonly encode: (this: Closed, value: T) => Result<AttributeMap>
    readonly decode: (this: Closed, item: StoredItem) => Result<T>
    readonly unsafeEncode: (this: Closed, value: T) => AttributeMap
    readonly unsafeDecode: (this: Closed, item: StoredItem) => T
    readonly def: Term
    readonly [locatedFrom]?: [P, R]
}

export type RootKind = 'item' | 'relative'

/** An object codec holds a `spec` too, so only the item mark tests an item. */
export type RootOf<C> = C extends {
    readonly [locatedFrom]?: [unknown, infer R extends RootKind]
}
    ? RootKind extends R
        ? KindOfRoot<C>
        : R
    : KindOfRoot<C>
type KindOfRoot<C> = C extends Marked ? 'item' : 'relative'

/**
 * The codec at a path, with the path. Both come from one expression, so the path and the codec agree.
 *
 * At a `legacy`, only a write of the whole attribute is safe until every row holds `current`. A set
 * of a `legacy` element also reads after an `ADD`, and a `DELETE` there still misses an older member.
 *
 * The `Closed` parameter refuses a codec that reads an unbound name, at the call.
 */
export function at<C, const S extends readonly Segment[]>(
    codec: Closed & C & { readonly def: Term },
    path: (S & CheckPath<StartOf<C>, S>) | NoInfer<CompleteAt<StartOf<C>, S>>,
): FocusAt<WalkAt<StartOf<C>, S>, RootOf<C>>
export function at(
    codec: { readonly def: Term },
    path: readonly Segment[],
): unknown {
    return orThrow(atResult(codec, path))
}

/**
 * The refusal of a path that holds an empty name or a bad position. Both forms of `at` read it, so
 * each form refuses the same segment with the same message.
 */
const refusedSegment = (path: readonly Segment[]): CodecError | undefined => {
    // the tuple carries each name as it is, so the empty name is refused here
    const empty = path.findIndex(
        (segment) => typeof segment === 'string' && isEmptyName(segment),
    )
    if (empty >= 0) {
        return new CodecError(
            `the segment ${empty} of the path is no name: a name has a character, because ${emptyNameReason}`,
        )
    }
    const position = path.findIndex(
        (segment) =>
            typeof segment === 'number' &&
            !(Number.isSafeInteger(segment) && segment >= 0),
    )
    if (position >= 0) {
        return new CodecError(
            `the segment ${position} of the path is no position: a position is a non-negative safe integer, because DynamoDB reads no other position`,
        )
    }
    return undefined
}

/** `at` as a value: a caller inside the boundary reads the refusal with no catch. */
export const atResult = (
    codec: { readonly def: Term },
    path: readonly Segment[],
): Result<WalkedCodec> => {
    // The slot is a symbol property, not a registry entry, so a spread copy keeps the location.
    const prior = locatedOf(codec)
    const { root } = prior
    const refusal = refusedSegment(path)
    if (refusal !== undefined) return refusal
    return locateResult(root, [...prior.steps, ...path], prior, true)
}

/**
 * Narrows a located codec to the options that a pattern does not separate. The pattern is a codec of
 * any kind, and a union pattern keeps each option that one of its options keeps. The test reads the
 * values, so `number(1)` keeps no option tagged `decimal('1')`: the two write `1` and `'1'`. A
 * pattern that separates every option gives `never`, as `extract` of nothing does.
 */
export function narrow<L, const P extends AnyCodec>(
    located: Closed & L & { readonly def: Term },
    pattern: P & CheckNarrow<StartOf<L>, P>,
): FocusAt<NarrowAt<StartOf<L>, P>, RootOf<L>>
export function narrow(
    located: { readonly def: Term },
    pattern: { readonly def: Term },
): unknown {
    return orThrow(narrowResult(located, pattern))
}

/** A selection step on a located codec. A bare codec is located at itself, with no step. */
export const selectResult = (
    located: { readonly def: Term },
    step: Selection,
): Result<WalkedCodec> => {
    const prior = locatedOf(located)
    // `extract` of an open codec throws at the call, so the refusal of the root is a value here, and
    // no codec that refuses each use stands in for it
    const open = prior.reached ? undefined : openRefusal(termOf(prior.root))
    if (open) return open
    // a selection keeps the place of its codec: a bare codec stays a codec with no place, as its type says
    return locateResult(prior.root, [...prior.steps, step], prior, prior.placed)
}

/** A restriction step on a located codec: the meet of `meet.ts` at the place. */
export const restrictResult = (
    located: { readonly def: Term },
    step: Restriction,
): Result<WalkedCodec> => {
    const prior = locatedOf(located)
    return locateResult(prior.root, [...prior.steps, step], prior, prior.placed)
}

/** A codec that `at` or `narrow` gave a place, as the type of a located codec states. */
export const isLocated = (carrier: object): boolean =>
    slotOf(carrier)?.placed === true

/** `narrow` as a value. A field mark is no codec, so the term walk throws it: a defect of the program text. */
export const narrowResult = (
    located: { readonly def: Term },
    pattern: { readonly def: Term },
): Result<WalkedCodec> => {
    const prior = locatedOf(located)
    return locateResult(
        prior.root,
        [...prior.steps, clauseOf(pattern)],
        prior,
        true,
    )
}

/** A name that a DynamoDB expression reads as one name: a letter, then letters, digits and `_`. */
const expressionName = /^[A-Za-z][A-Za-z0-9_]*$/

/**
 * The string of the segments, in DynamoDB expression syntax. A name that needs a placeholder of
 * `ExpressionAttributeNames` has no string, because a string cannot carry one. The message gives a
 * position, not a name, because a key is data. The list of reserved words belongs to DynamoDB, so
 * this package holds no copy.
 */
// Throws, because `path` returns a string and has no channel for a refusal.
export const expressionPath = (segments: readonly Segment[]): string => {
    let out = ''
    segments.forEach((segment, at) => {
        if (typeof segment === 'number') {
            if (!Number.isSafeInteger(segment) || segment < 0) {
                throw new CodecError(
                    `the position at segment ${at} of the path is no non-negative integer, so the path has no expression string`,
                )
            }
            out += `[${segment}]`
            return
        }
        if (!expressionName.test(segment)) {
            throw new CodecError(
                `the name at segment ${at} of the path is not a letter, then letters, digits and '_': an expression does not read it as one name, so the name needs a placeholder of ExpressionAttributeNames and the path has no expression string`,
            )
        }
        out += out === '' ? segment : `.${segment}`
    })
    return out
}

const isItemReading = (codec: object): boolean => itemMark in codec

const noAttribute = (located: string): CodecError =>
    new CodecError(`no attribute is declared at '${located}'`, 'vacant')

/** `unguarded` is the refusal of the guard of a clause on the path, whatever the walk reaches after it. */
type Walked = {
    readonly unguarded: CodecError | undefined
    readonly guards: readonly GuardStep[]
} & (
    | { readonly kind: 'reached'; readonly reached: Reached }
    | { readonly kind: 'refused'; readonly error: CodecError }
    | { readonly kind: 'vacant'; readonly error: CodecError }
)

const walkSteps = (
    root: AnyCodec,
    steps: readonly Step[],
    prior: Located,
    located: string,
): Walked => {
    let unguarded = prior.unguarded
    // a walk with no cached frontier walks every step again from the root, so it records each step again
    const guards: GuardStep[] = prior.reached ? [...prior.guards] : []
    const refused = (error: CodecError): Walked => ({
        kind: 'refused',
        error,
        unguarded,
        guards,
    })
    const from: Reached | undefined = prior.reached
    let frontier: readonly AnyCodec[] = from?.frontier ?? [root]
    let cycles = from?.cycles
    if (cycles === undefined) {
        const itemDef = termOf(root)
        const open = openRefusal(itemDef)
        if (open) return refused(open)
        const flat = flatOf(itemDef)
        // `openRefusal` refused an open item above, and `scope` refuses an unguarded cycle of refs
        // (RecursionRefused), so a closed item has a flat scope
        if (flat.kind === 'refused') return refused(new CodecError(flat.reason))
        cycles = flat.cycles
    }
    // the cached frontier already holds the prior steps, so only the new steps walk
    for (const step of from ? steps.slice(prior.steps.length) : steps) {
        if (typeof step === 'object' && step.kind === 'meet') {
            const met = restrictedAcross(frontier, step)
            if (met instanceof CodecError) return refused(met)
            unguarded ??= unagreedAt(frontier, step, located)
            guards.push({ kind: 'within', factors: step.factors })
            frontier = met
            continue
        }
        if (typeof step === 'object' && step.kind === 'slice') {
            const parts = slicedAcross(frontier, step)
            const guard = selectionGuard(frontier, parts, step)
            if (guard instanceof CodecError) unguarded ??= guard
            else guards.push(...guard)
            frontier = parts
            continue
        }
        // A clause keeps options and adds no segment, so a clause that keeps no option leaves the
        // bottom, and no path is vacant by a clause
        if (typeof step === 'object') {
            const next = narrowAcross(frontier, step)
            const guard = narrowGuard(frontier, next)
            if (guard instanceof CodecError) unguarded ??= guard
            else guards.push(...guard)
            frontier = next
            continue
        }
        const next = acrossVariants(frontier, step, cycles)
        guards.push(step)
        if (next instanceof CodecError) return refused(next)
        if (next.every(admitsNothing)) {
            return {
                kind: 'vacant',
                error: noAttribute(located),
                unguarded,
                guards,
            }
        }
        frontier = next
    }
    return {
        kind: 'reached',
        reached: { frontier, cycles },
        unguarded,
        guards,
    }
}

/**
 * Each codec of the frontier meets the factors alone. A restriction that keeps no value leaves the
 * `never` codec, as `meet` of codecs that share no value gives.
 */
const restrictedAcross = (
    frontier: readonly AnyCodec[],
    step: Restriction,
): readonly AnyCodec[] | CodecError => {
    const parts: AnyCodec[] = []
    for (const one of frontier) {
        const met = step.meet(one)
        if (met instanceof CodecError) return met
        parts.push(met)
    }
    const kept = parts.filter((part) => !admitsNothing(part))
    return kept.length > 0 ? kept : parts.slice(0, 1)
}

/**
 * The guard of a restriction reads each factor on the stored side. A stored value that a codec of the
 * frontier and a factor read as two values admits an item outside the restriction, so the guard is
 * exact only where each codec agrees with each factor, or stores no value that the factor stores.
 */
const unagreedAt = (
    frontier: readonly AnyCodec[],
    step: Restriction,
    located: string,
): CodecError | undefined => {
    const apart = frontier.every((one) =>
        step.factors.every(
            (factor) => agrees(one.def, factor) || storedApart(one.def, factor),
        ),
    )
    return apart
        ? undefined
        : new CodecError(
              `a codec at '${located}' and a factor of the meet read one stored value as two values, so no precondition states the restriction`,
          )
}

/**
 * Each codec of the frontier slices alone, so an option goes or stays as it would in `extract` of the
 * codec. A selection that keeps nothing leaves the `never` codec, as `extract` of one codec gives.
 */
const slicedAcross = (
    frontier: readonly AnyCodec[],
    step: Selection,
): readonly AnyCodec[] => {
    const parts = frontier.map(step.slice)
    const kept = parts.filter((part) => !admitsNothing(part))
    return kept.length > 0 ? kept : parts.slice(0, 1)
}

/** The options of a codec of the frontier, as the slice reads them. */
const optionsOf = (codec: AnyCodec): readonly Term[] => {
    const t = headOf(codec)
    return t.kind === 'union' ? t.options : [t]
}

/** The term of an option at a tag, through its `ref`s. */
const tagAt = (option: Term, key: string): Term | undefined => {
    let t = option
    while (t.kind === 'ref') t = usedTargetOf(t)
    return t.kind === 'object' ? t.body.fields[key]?.def : undefined
}

/** The keys of the union that every codec of the frontier names, in the order of the first codec. */
const keysOf = (frontier: readonly AnyCodec[]): readonly string[] => {
    const named = (codec: AnyCodec) => {
        const t = headOf(codec)
        return t.kind === 'union' ? (t.keys ?? []) : []
    }
    const [first] = frontier
    return (first === undefined ? [] : named(first)).filter((key) =>
        frontier.every((one) => named(one).includes(key)),
    )
}

/**
 * The members that the stored view of a term can write, or `undefined` where the term does not
 * determine them: `opaq` and a free `ref` write any member. A `legacy` stores both terms, and a union
 * stores each option. `member` reads each other term.
 */
const storedMembersOf = (term: Term): readonly AttributeName[] | undefined => {
    const t = nodeOf(term)
    const all = (terms: readonly Term[]) => {
        const out: AttributeName[] = []
        for (const one of terms) {
            const members = storedMembersOf(one)
            if (members === undefined) return undefined
            out.push(...members)
        }
        return [...new Set(out)]
    }
    if (t.kind === 'never') return []
    if (t.kind === 'union') return all(t.options)
    if (t.kind === 'legacy') return all([t.inner, t.from])
    const one = memberOf(t)
    return one === undefined ? undefined : [one]
}

/** The clause that a name exists. */
const named = (name: string): Clause => ({
    kind: 'object',
    body: {
        fields: {
            [name]: { kind: 'field', mark: 'req', def: { kind: 'opaq' } },
        },
        rest: { kind: 'opaq' },
    },
})

/**
 * **An atom that holds on each item of the option `o` and on no item of the option `p`**, with a key
 * that names the atom, or `undefined`. The atom is a tag of `o` at a key of the union where `p` holds
 * another tag. Else the atom is a name that `o` requires and that `p` does not store: a closed object
 * stores only the names that it declares. Else the atom is the absence of a name that `p` requires
 * and that `o` does not store. Else the atom is the stored type of `o`, where `p` writes no member
 * that `o` writes, or the negation of the stored type of `p`.
 */
const apartBy = (
    o: Term,
    p: Term,
    keys: readonly string[],
    seen: readonly (readonly [Term, Term])[] = [],
): { readonly key: string; readonly atom: Formula } | undefined => {
    for (const key of keys) {
        const [a, b] = [tagAt(o, key), tagAt(p, key)]
        if (a !== undefined && b !== undefined && !sameTerm(a, b))
            return { key: `tag ${key}`, atom: byTag(key, [a]) }
    }
    if (literalOf(o) && literalOf(p) && storedApart(o, p))
        return { key: 'in', atom: { kind: 'within', factors: [o] } }
    const objectOf = (option: Term) => {
        let t = option
        while (t.kind === 'ref') t = usedTargetOf(t)
        return t.kind === 'object' ? t : undefined
    }
    const [x, y] = [objectOf(o), objectOf(p)]
    // a literal below a name that both options require reads as the tag does
    const below = (name: string, literals: boolean) => {
        const [a, b] = [x?.body.fields[name], y?.body.fields[name]]
        if (a?.mark !== 'req' || b?.mark !== 'req' || sameTerm(a.def, b.def))
            return undefined
        if (literals && !(literalOf(a.def) && literalOf(b.def)))
            return undefined
        if (seen.some(([u, v]) => u === a.def && v === b.def)) return undefined
        const atom = apartBy(a.def, b.def, [], [...seen, [a.def, b.def]])
        return atom === undefined
            ? undefined
            : {
                  key: `at ${name}\n${atom.key}`,
                  atom: { kind: 'at', name, of: atom.atom } as const,
              }
    }
    for (const name of Object.keys(x?.body.fields ?? {})) {
        const atom = below(name, true)
        if (atom !== undefined) return atom
    }
    if (x !== undefined && y !== undefined) {
        const stores = (one: typeof x, name: string) =>
            one.body.rest !== undefined || one.body.fields[name] !== undefined
        const present = Object.keys(x.body.fields).find(
            (name) => x.body.fields[name]?.mark === 'req' && !stores(y, name),
        )
        if (present !== undefined)
            return { key: `name ${present}`, atom: named(present) }
        const absent = Object.keys(y.body.fields).find(
            (name) => y.body.fields[name]?.mark === 'req' && !stores(x, name),
        )
        if (absent !== undefined)
            return {
                key: `absent ${absent}`,
                atom: { kind: 'not', of: named(absent) },
            }
        // a closed `p` whose names `o` does not store shares with `o` at most the empty map, and `o`
        // holds the empty map: a name that `o` requires and `p` does not store is the atom above. The
        // absence of each name of `p` holds on each item of `o`, and fails on each other item of `p`
        const names = Object.keys(y.body.fields)
        if (
            y.body.rest === undefined &&
            names.length > 0 &&
            names.every((name) => !stores(x, name))
        ) {
            const absences = names.map(
                (name): Formula => ({ kind: 'not', of: named(name) }),
            )
            const [only, ...more] = absences
            return {
                key: `absent ${names.join(',')}`,
                atom:
                    only !== undefined && more.length === 0
                        ? only
                        : { kind: 'and', of: absences },
            }
        }
    }
    // a stored type that only one option writes. Where `o` writes several types, the type of `p` is
    // the atom, under a `not`
    const [s, t] = [storedMembersOf(o), storedMembersOf(p)]
    if (
        s !== undefined &&
        t !== undefined &&
        !s.some((one) => t.includes(one))
    ) {
        const [first, ...more] = s
        if (first !== undefined && more.length === 0)
            return { key: `type ${first}`, atom: { kind: 'type', type: first } }
        const [only, ...others] = t
        if (only !== undefined && others.length === 0)
            return {
                key: `not type ${only}`,
                atom: { kind: 'not', of: { kind: 'type', type: only } },
            }
    }
    // a name that both options require holds an item of each below it, so an atom below the name
    // that tells the two terms apart tells the options apart. A pair of terms that the descent meets
    // again names a cycle, and gives no atom.
    for (const name of Object.keys(x?.body.fields ?? {})) {
        const atom = below(name, false)
        if (atom !== undefined) return atom
    }
    return undefined
}

/** Whether the stored view of a term is one literal: a literal, or a literal below an adapter. */
const literalOf = (term: Term): boolean => {
    let t = term
    while (t.kind === 'ref' || t.kind === 'held')
        t = t.kind === 'ref' ? usedTargetOf(t) : t.inner
    return t.kind === 'prim' && 'v' in t
}

/**
 * The members of an option whose items the guard tells apart: a union holds the items of its
 * members, and an option that admits nothing holds no item.
 */
const membersOf = (option: Term): readonly Term[] => {
    let t = option
    while (t.kind === 'ref') t = usedTargetOf(t)
    if (t.kind === 'never') return []
    return t.kind === 'union' ? t.options.flatMap(membersOf) : [option]
}

/**
 * **The guard of a selection that keeps whole options**: the items of the kept options, among the
 * items of the union. Each kept option meets the conjunction of one atom against each dropped option,
 * and the guard is the disjunction of those conjunctions. An item of a kept option meets its
 * conjunction, and an item of a dropped option meets no conjunction. A selection that keeps each
 * option needs no guard, and a selection that keeps no option has the empty disjunction. Where one
 * key of the union tells each kept option from each dropped option, the guard is `in` at that key
 * over the tags of the kept options. A dropped option that a kept option holds whole needs no atom,
 * as `Closed.belowAt` gives in the certificate. A kept option and a dropped option that no atom tells
 * apart refuse the guard.
 */
const guardOf = (
    frontier: readonly AnyCodec[],
    kept: readonly Term[],
): readonly GuardStep[] | CodecError => {
    const options = frontier.flatMap(optionsOf).flatMap(membersOf)
    const keptMembers = kept.flatMap(membersOf)
    // a dropped option whose items a kept option holds needs no atom: its items are in the guard
    const dropped = options.filter(
        (o) =>
            !keptMembers.some((k) => sameTerm(k, o) || below(o, k, 'relation')),
    )
    if (dropped.length === 0) return []
    if (keptMembers.length === 0) return [{ kind: 'or', of: [] }]
    const keys = keysOf(frontier)
    const tag = keys.find((key) =>
        keptMembers.every((o) =>
            dropped.every((p) => {
                const [a, b] = [tagAt(o, key), tagAt(p, key)]
                return a !== undefined && b !== undefined && !sameTerm(a, b)
            }),
        ),
    )
    if (tag !== undefined) {
        const tagsOf = (members: readonly Term[]): readonly Term[] =>
            members.flatMap((o) => {
                const at = tagAt(o, tag)
                return at === undefined ? [] : [at]
            })
        const [keptTags, droppedTags] = [tagsOf(keptMembers), tagsOf(dropped)]
        // A kept list past the operands of one `IN` becomes several lists, so the guard states the
        // dropped tags where they are fewer. The negation is exact, because the dissection refuses an
        // option whose tag may be absent: each item of the union holds the tag.
        const negated =
            distinctCount(keptTags) > inOperands &&
            distinctCount(droppedTags) < distinctCount(keptTags)
        return [
            negated
                ? { kind: 'not', of: byTag(tag, droppedTags) }
                : byTag(tag, keptTags),
        ]
    }
    const conjunctions: Formula[] = []
    const seen = new Set<string>()
    for (const o of keptMembers) {
        const atoms = new Map<string, Formula>()
        for (const p of dropped) {
            const apart = apartBy(o, p, keys)
            if (apart === undefined)
                return new CodecError(
                    'the selection keeps an option that no precondition tells apart from a dropped option',
                )
            atoms.set(apart.key, apart.atom)
        }
        const key = [...atoms.keys()].join('\n')
        if (seen.has(key)) continue
        seen.add(key)
        const [only, ...more] = [...atoms.values()]
        if (only !== undefined)
            conjunctions.push(
                more.length === 0 ? only : { kind: 'and', of: [only, ...more] },
            )
    }
    const [only, ...more] = conjunctions
    return [
        more.length === 0 && only !== undefined
            ? only
            : { kind: 'or', of: conjunctions },
    ]
}

/**
 * The guard of a selection is the set of the items of the kept options (`guardOf`). A dissection
 * keeps its members whole, so only a union with no tag splits an option. An extract that splits an
 * option keeps the items of the options that the pattern meets, on which the pattern holds. An
 * exclude that splits an option keeps the items of the options that the pattern does not hold whole,
 * on which the pattern does not hold. A drop keeps no part of an option, so a drop splits nothing.
 */
const selectionGuard = (
    frontier: readonly AnyCodec[],
    parts: readonly AnyCodec[],
    step: Selection,
): readonly GuardStep[] | CodecError => {
    const which = step.name
    const options = frontier.flatMap(optionsOf)
    const kept = parts.filter((part) => !admitsNothing(part)).flatMap(optionsOf)
    const split = kept.some((k) => !options.some((o) => sameTerm(k, o)))
    if (!split) return guardOf(frontier, kept)
    const pattern = step.pattern
    if (which === 'drop' || pattern.kind !== 'object')
        return new CodecError(
            `the ${which} splits an option, and no precondition states the items of the part outside the pattern`,
        )
    if (which === 'extract') {
        const met = guardOf(
            frontier,
            options.filter((o) => !callerApart(pattern, o)),
        )
        return met instanceof CodecError ? met : [...met, pattern]
    }
    const unheld = guardOf(
        frontier,
        options.filter((o) => !admitsNothing(step.slice(codecOfTerm(o)))),
    )
    return unheld instanceof CodecError
        ? unheld
        : [...unheld, { kind: 'not', of: pattern }]
}

/** The number of distinct terms in a list. */
const distinctCount = (ts: readonly Term[]): number =>
    ts.filter((t, i) => ts.findIndex((u) => sameTerm(t, u)) === i).length

/** The clause on the tag of the kept options: the tag holds one of their tags. */
const byTag = (key: string, keptTags: readonly Term[]): Clause => {
    const distinct = keptTags.filter(
        (t, i) => keptTags.findIndex((u) => sameTerm(t, u)) === i,
    )
    const [only] = distinct
    const def: Term =
        distinct.length === 1 && only !== undefined
            ? only
            : { kind: 'union', options: distinct }
    return {
        kind: 'object',
        body: {
            fields: { [key]: { kind: 'field', mark: 'req', def } },
            rest: { kind: 'opaq' },
        },
    }
}

/**
 * The guard of a narrow is the set of the items of the kept options, because a narrow keeps whole
 * options (`narrowGuardC`). The guard reads the options and not the clause: an option
 * `{ k: 'A', x: string }` that `x IN ['a']` meets keeps its item `{ k: 'A', x: 'zz' }`, which the
 * clause refuses.
 */
const narrowGuard = (
    frontier: readonly AnyCodec[],
    kept: readonly AnyCodec[],
): readonly GuardStep[] | CodecError =>
    guardOf(
        frontier,
        kept.filter((one) => !admitsNothing(one)).flatMap(optionsOf),
    )

/**
 * The frontier at the end of a path, as a value, so a caller inside the boundary reads the refusal
 * with no catch. A frontier that holds a codec that admits nothing beside one that admits a value is
 * no refusal here: `at` marks that case on use, as `someVariants`.
 */
export const reachAt = (
    root: AnyCodec,
    segments: readonly [Segment, ...Segment[]],
    path: string,
): Reached | CodecError => {
    const walked = walkSteps(
        root,
        segments,
        {
            root,
            steps: [],
            reached: undefined,
            unguarded: undefined,
            guards: [],
            placed: false,
        },
        path,
    )
    return walked.kind === 'reached' ? walked.reached : walked.error
}

type WalkedCodec = AnyCodec & { readonly [locatedSlot]: Located }

const locateResult = (
    root: AnyCodec,
    steps: readonly Step[],
    prior: Located,
    placed: boolean,
): Result<WalkedCodec> => {
    const whole = isItemReading(root)
    const segments = segmentsIn(steps)
    const located = asPath(segments)

    /**
     * A set of codecs, not one. A disagreement between variants reports only if it survives to the
     * end of the path, where a codec nobody declared would be used.
     */
    let reached: Reached | undefined
    let unguarded: CodecError | undefined
    let guards: readonly GuardStep[] = []
    const walk = (): Result<AnyCodec> => {
        const walked = walkSteps(root, steps, prior, located)
        unguarded = walked.unguarded
        guards = walked.guards
        if (walked.kind === 'vacant') return walked.error
        if (walked.kind === 'refused') return refusedAt(walked.error)
        const { frontier } = walked.reached
        reached = walked.reached
        // A clause at the root keeps its options. The kept codec refuses a value of a dropped option.
        if (segments.length === 0) {
            const [only, ...others] = frontier
            if (frontier.length === 1 && only === root) return root
            const kept =
                others.length === 0
                    ? only
                    : codecOfTerm({
                          kind: 'union',
                          options: frontier.map((one) => one.def),
                      })
            // The kept codec is one codec at run time, as the root is. `item` reads a row through an
            // object or a union, and the bottom reads no row, so the bottom stays `never`, as its type says
            return (
                whole && !frontier.every(admitsNothing)
                    ? item(kept as never)
                    : kept
            ) as AnyCodec
        }
        // the vacant check in walkSteps leaves a non-empty frontier
        const [first, ...ambiguous] = frontier as [AnyCodec, ...AnyCodec[]]
        // The 32-level limit counts from the row. From any other root the bound counts one level early.
        const level = segments.length - (whole ? 1 : 0)
        return ambiguous.length === 0
            ? level === 0
                ? first
                : codecAtLevel(first.def, level)
            : unresolvedAt(String(located), frontier.some(admitsNothing))
    }
    const here = walk()
    if (failed(here)) return here

    const made: Located = { root, steps, reached, unguarded, guards, placed }
    return { ...here, [locatedSlot]: made }
}

/**
 * The frontier that the walk of a located codec reached. A walk that refused reached none, and its
 * codec has the term `never` as the bottom has, so only the frontier tells the two apart.
 */
export const frontierOf = (carrier: object): readonly AnyCodec[] | undefined =>
    slotOf(carrier)?.reached?.frontier

/** The one raw read of the location slot, which no published type declares. */
const slotOf = (carrier: object): Located | undefined =>
    (carrier as { readonly [locatedSlot]?: Located })[locatedSlot]

const locatedOf = (carrier: object): Located =>
    slotOf(carrier) ?? {
        root: carrier as AnyCodec,
        steps: [],
        reached: undefined,
        unguarded: undefined,
        guards: [],
        placed: false,
    }

export type Located = {
    readonly root: AnyCodec
    readonly steps: readonly Step[]
    readonly reached: Reached | undefined
    readonly unguarded: CodecError | undefined
    /** The steps that the guard reads: the segments, the clauses, and the clauses of each selection. */
    readonly guards: readonly GuardStep[]
    /**
     * `at` and `narrow` give a codec a place. A selection keeps the place of its codec, so a selection
     * of a bare codec is a codec with no place, as its type `Slice` says.
     */
    readonly placed: boolean
}

/**
 * The document path of a located codec, in DynamoDB expression syntax. `path` throws a `CodecError`
 * for a name that an expression does not read as one name. From a root that is not an item, `path`
 * gives the segments and no string, because a relative string writes at the wrong place.
 */
export function path(codec: {
    readonly def: Term
    readonly [locatedFrom]?: [unknown, 'item']
}): string
export function path(codec: {
    readonly def: Term
    readonly [locatedFrom]?: [unknown, 'relative']
}): readonly Segment[]
export function path(codec: { readonly def: Term }): string | readonly Segment[]
export function path(codec: {
    readonly def: Term
}): string | readonly Segment[] {
    // A codec that no `at` located has the path ''. No field of a location tells a codec from `at(c, [])` on another root.
    const located = slotOf(codec)
    if (located === undefined) return ''
    // Only an item root gives a document path. Any other root gives its segments.
    return isItemReading(located.root)
        ? expressionPath(segmentsIn(located.steps))
        : segmentsIn(located.steps)
}

/**
 * The conjunction of the preconditions of each `narrow` on the path. Put it in the `ConditionExpression`
 * of a write, so the write refuses an item of a dropped option.
 */
export const preconditions = (located: {
    readonly def: Term
}): Result<readonly Precondition[]> => {
    const { guards, unguarded } = locatedOf(located)
    return unguarded ?? preconditionsOf(guards)
}

export const pathReads = { at, atResult, reachAt }
export type PathReads = typeof pathReads

/**
 * A builder for document paths into `T`, behind `tableEntry(...).path()`. A table entry holds no codec
 * to walk, so its path is recorded from a selector. The one cast reads the recorder, which takes any
 * segment, as a type that offers only the attributes of an entity.
 */
export const pathBuilder = <T, F = unknown>(): PathOf<T, F> =>
    recordPath([]) as PathOf<T, F>

/**
 * Records the segments of a path. Each hop returns a new recorder. An in-place push would record two
 * reads off one node as one path.
 */
const recordPath = (steps: readonly Step[]): unknown =>
    new Proxy(nothing, { get: (_target, prop) => hop(steps, prop) })

/**
 * A callable recorder: read as a property, it is the hop to an attribute. Called, it is the method at
 * the node. Its `then` is a plain hop, so no path is a thenable.
 */
export const hop = (steps: readonly Step[], prop: string | symbol): unknown => {
    if (typeof prop !== 'string') return undefined
    // `parseInt` reads `'1abc'` as 1, so the hop matches digits only.
    const next = [...steps, asIndex.test(prop) ? Number(prop) : prop]
    const method = methodAt(steps, prop)
    if (method === undefined) return recordPath(next)
    return new Proxy(method, {
        get: (_target, inner) => hop(next, inner),
    })
}

const methodAt = (
    steps: readonly Step[],
    name: string,
): ((arg: never) => unknown) | undefined => {
    switch (name) {
        case 'toString':
            return () => expressionPath(segmentsIn(steps))
        case 'at':
            return (index: number | string) => {
                // the builder throws at the call, because a recorder has no channel for a refusal
                const refusal = refusedSegment([...segmentsIn(steps), index])
                if (refusal !== undefined) throw refusal
                return recordPath([...steps, index])
            }
        // A recorder holds only a path. The bundle of `tableEntry` then holds no interpreter.
        case 'narrow':
            return () => recordPath(steps)
        default:
            return undefined
    }
}
