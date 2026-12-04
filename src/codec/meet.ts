import type { ErrorMessage, show } from '../utils'
import type { MissingCodec } from './adapters'
import { fillRefusal, heldTerm } from './adapters'
import type { AttributeValue } from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    AttributeOf,
    Decoded,
    Marks,
    ObjectSlot,
} from './build'
import { codecOfTerm } from './capabilities'
import { opened } from './clause'
import { termOf } from './denote'
import type { AnyObjectCodec, DerivedUnion } from './derivedItem'
import type { AnyOpen, FactorOptions, Inexact, StoredMembers } from './objects'
import type {
    ApartG,
    DecodeTerm,
    HoldsNoValue,
    NodeOf,
    OpenT,
    Same,
} from './pathModel'
import { never } from './prisms'
import type { ArrayOver } from './products'
import type { Result } from './result'
import { andThen, CodecError, failed, orThrow, setOwn } from './result'
import type {
    ObjectCodec,
    OptionalCodec,
    UndefinableCodec,
    UnionCodec,
} from './scope'
import { dissectionOf } from './scope'
import { alignedRows, callerApart, storedApart } from './scoped'
import type {
    BelowT,
    FitsCodec,
    IsRefine,
    MeetReading,
    MeetWalk,
} from './separation'
import {
    aligned,
    asComposed,
    asOrdered,
    below,
    blockOf,
    summandsOf,
    walkAt,
} from './separation'
import { indexable } from './sums'
import type {
    elementMarker,
    Field,
    markedCodec,
    RefSlot,
    Term,
    TermMark,
    TermNode,
    TermOf,
} from './term'
import {
    absentBelow,
    clauseForm,
    fillField,
    holdsNoValue,
    joinOf,
    kindName,
    markField,
    nodeAs,
    nodeOf,
    optionsOf,
    sameAdapter,
    sameOrigin,
    unboundRefs,
} from './term'
import { sameLiteral } from './value'

/**
 * **The meet of two slots at one name, at the type level**: the meet of the two codecs, under the
 * presence mark that the run time gives ({@link meetSlots}). The presence marks lie in the order of
 * {@link absentBelow} at the `relation` order, and the meet takes the mark of the side that lies
 * below the other, and `req` where neither side does: `undefinable` lies below `optional`, a
 * required slot lies below each slot, and a fill lies below no other mark. Two fills keep the fill
 * where the two slots are one type. The type reads no fill value, so the run time decides where two
 * fills of one type hold two fill values, and it gives `req` there.
 */
export type MeetSlot<A, B> = MeetCodecs<Marks<A>, Marks<B>> extends infer M
    ? MeetMark<SlotMark<A>, SlotMark<B>> extends infer K
        ? [K] extends ['req']
            ? M
            : [K] extends ['fill']
              ? Same<A, B> extends true
                  ? MarkedMeet<'fill', M>
                  : M
              : MarkedMeet<K, M>
        : never
    : never

/**
 * The codec of a meet under a presence mark. A meet at `never` is the codec `never` there, because
 * a slot that may be absent still holds the absent row: `optional(never)` decodes to `{}`.
 */
export type MarkedMeet<
    K,
    M,
    C = [M] extends [never] ? typeof never : M,
> = K extends 'fill'
    ? MissingCodec<Decoded<C>, AttributeOf<C> & AttributeValue, C> &
          TermMark<['fill', TermOf<C>]>
    : K extends 'undefinable'
      ? UndefinableCodec<Decoded<C>, AttributeOf<C> & AttributeValue, C> &
            TermMark<['undefinable', TermOf<C>]>
      : OptionalCodec<Decoded<C>, AttributeOf<C> & AttributeValue, C> &
            TermMark<['optional', TermOf<C>]>

export type SlotMark<S> = S extends { readonly mark: infer M } ? M : 'req'

/** The greatest lower bound of two presence marks, in the order of {@link absentBelow}. */
export type MeetMark<A, B> = 'req' extends A | B
    ? 'req'
    : 'fill' extends A | B
      ? [A, B] extends ['fill', 'fill']
          ? 'fill'
          : 'req'
      : 'undefinable' extends A | B
        ? 'undefinable'
        : 'optional'

/**
 * The meet of two codecs at one name, at the type level. Two object slots meet on the union of
 * their names, as the run time reads both open. Of two other slots, the slot that fits the other is
 * the meet. Two slots that fit neither way and share no decoded value meet at
 * `never`. Two slots whose stored attributes share no member meet at `never` too, whatever adapter sits
 * over them. Two literal sets of one base that share a literal meet at the common literals, as the
 * run time reads them ({@link MeetLiterals}). Any other two slots that overlap without one fitting
 * the other keep the intersection of the two codecs, and decode to the values that both decode to:
 * the pair of a meet is one row and one value that both sides relate.
 */
export type MeetCodecs<A, B> = [StoredMembers<A> & StoredMembers<B>] extends [
    never,
]
    ? never
    : [A, B] extends [AnyObjectCodec, AnyObjectCodec]
      ? MeetObjects<A, B>
      : [FitsCodec<A, B>] extends ['t']
        ? A
        : [FitsCodec<B, A>] extends ['t']
          ? B
          : [ArrayElement<A>] extends [never]
            ? MeetByDecoded<A, B>
            : [ArrayElement<B>] extends [never]
              ? MeetByDecoded<A, B>
              : MeetArrays<ArrayElement<A>, ArrayElement<B>>

/** The element of an `array` codec, or `never` for any other codec. */
export type ArrayElement<C> = C extends { readonly [elementMarker]?: infer E }
    ? unknown extends E
        ? never
        : E
    : never

/**
 * **The meet of two arrays, at the type level**: the array of the meet of the two elements, as the
 * run time builds it ({@link meetLists}, the model's `alignedRows`). Where the elements meet at
 * `never`, the spread is `never` and the row of length zero stays, so the codec holds the empty
 * list and is no `never`.
 */
export type MeetArrays<EA, EB> = MeetOfTwo<EA, EB> extends infer M
    ? ArrayOver<([M] extends [never] ? typeof never : M) & AnyCodec>
    : never

/** The meet of two codecs that share a member and fit neither way, by what they decode to. */
export type MeetByDecoded<A, B> = [Decoded<A> & Decoded<B>] extends [never]
    ? never
    : MeetLiterals<A, B>

/**
 * **The meet of two literal sets, at the type level**: the codec of the common literals, as the run
 * time builds it. Each side is a literal or a union of literals at `string`, `number` or `boolean`,
 * with no adapter: the type reads no bytes of a `binary` literal. A side of another form is {@link Overlap}.
 */
export type MeetLiterals<A, B> = [PlainLits<TermOf<A>>] extends [never]
    ? [PlainLits<TermOf<B>>] extends [never]
        ? Overlap<A, B>
        : MeetInexact<A, B>
    : [PlainLits<TermOf<B>>] extends [never]
      ? MeetInexact<B, A>
      : CommonCodec<CommonLits<PlainLits<TermOf<A>>, PlainLits<TermOf<B>>>, A>
/**
 * The meet of an inexact literal `W` with a literal `E` that is exact: the literals of `E` that
 * the decoded type of `W` holds, as the same codec in both orders.
 */
export type MeetInexact<W, E> = Inexact<TermOf<W>> extends true
    ? CommonCodec<WithinLits<PlainLits<TermOf<E>>, Decoded<W>>, E>
    : Overlap<W, E>
export type WithinLits<Ls extends unknown[], D> = Ls extends [
    infer Head,
    ...infer Rest extends unknown[],
]
    ? [DecodeTerm<Head>] extends [D]
        ? [Head, ...WithinLits<Rest, D>]
        : WithinLits<Rest, D>
    : []
/**
 * The intersection of two codecs that overlap, with the decoded type of the values that both
 * decode to. The last member decides the decoded type of an intersection of codecs, so a member
 * that states the intersection of the two decoded types comes last.
 */
export type Overlap<A, B> = A &
    B &
    AttributeCodec<
        Decoded<A> & Decoded<B>,
        AttributeOf<A> & AttributeOf<B> & AttributeValue
    >
/**
 * The literal terms of a literal or of a union of literals with no adapter, or `never`. An inexact
 * literal ({@link Inexact}) names no value that two terms can share, so it is `never`.
 */
export type PlainLits<T> = Inexact<T> extends true
    ? never
    : T extends ['prim', ['literal', PlainBase, unknown]]
      ? [T]
      : T extends ['union', infer Os extends unknown[]]
        ? [Os[number]] extends [['prim', ['literal', PlainBase, unknown]]]
            ? Os
            : never
        : never
export type PlainBase = 'string' | 'number' | 'boolean'
/** The literals of `As` that `Bs` holds too: the same base and the same stored value. */
export type CommonLits<
    As extends unknown[],
    Bs extends unknown[],
> = As extends [infer Head, ...infer Rest extends unknown[]]
    ? InLits<Head, Bs> extends true
        ? [Head, ...CommonLits<Rest, Bs>]
        : CommonLits<Rest, Bs>
    : []
export type InLits<L, Bs extends unknown[]> = Bs extends [
    infer Head,
    ...infer Rest extends unknown[],
]
    ? Same<L, Head> extends true
        ? true
        : InLits<L, Rest>
    : false
/** The codec of the literals `Ls`, at the attribute of `A`: `never` where no literal is common. */
export type CommonCodec<Ls extends unknown[], A> = Ls extends []
    ? never
    : Ls extends [infer One]
      ? AttributeCodec<DecodeTerm<One>, AttributeOf<A> & AttributeValue> &
            TermMark<One>
      : AttributeCodec<
            DecodeTerm<['union', Ls]>,
            AttributeOf<A> & AttributeValue
        > &
            TermMark<['union', Ls]>

/**
 * The slot of a name that the other object leaves undeclared. The other object holds the name at
 * its open block, an optional slot, and a fill lies below no optional slot, so the slot is required
 * at the codec that the fill fills.
 */
export type Unfilled<S> = S extends {
    readonly mark: 'fill'
    readonly [markedCodec]: infer C
}
    ? C
    : S

/** One meet of two objects at the type level: the union of the names. */
export type MeetSpecs<A, B> = {
    readonly [K in keyof Omit<A, keyof B>]: Unfilled<A[K & keyof A]>
} & {
    readonly [K in keyof Omit<B, keyof A>]: Unfilled<B[K & keyof B]>
} & {
    readonly [K in keyof A & keyof B]: MeetSlot<A[K], B[K]>
}

/** `never` where a name that the object requires meets at `never`, and the object holds no value. */
export type HoldsNone<S> = true extends {
    [K in keyof S]: [S[K]] extends [never] ? true : false
}[keyof S]
    ? true
    : false

export type MeetObjects<X, Y> = X extends {
    readonly spec: infer A extends Record<string, ObjectSlot>
}
    ? Y extends { readonly spec: infer B extends Record<string, ObjectSlot> }
        ? HoldsNone<MeetSpecs<A, B>> extends true
            ? never
            : ObjectCodec<show<MeetSpecs<A, B>>>
        : MeetSlot<X, Y>
    : MeetSlot<X, Y>

export type DistributeOne<X, Ys extends readonly unknown[]> = {
    [I in keyof Ys]: MeetObjects<X, Ys[I]>
}

/** The `flatMap` order: outer first, inner second. */
export type Distribute<
    Xs extends readonly unknown[],
    Ys extends readonly unknown[],
> = Xs extends readonly [infer H, ...infer T extends readonly unknown[]]
    ? [...DistributeOne<H, Ys>, ...Distribute<T, Ys>]
    : []

/** The meets without those at `never`, as `meetFactors` drops each option that meets at the bottom. */
export type DropNever<Ms extends readonly unknown[]> = Ms extends readonly [
    infer H,
    ...infer T extends readonly unknown[],
]
    ? [H] extends [never]
        ? DropNever<T>
        : [TermOf<H>] extends [never]
          ? // an overlap of two codecs of two forms has no one term, and that is no meet at `never`
            [H, ...DropNever<T>]
          : [TermOf<H>] extends [['never']]
            ? DropNever<T>
            : [H, ...DropNever<T>]
    : []

/** The flat union of the meets, or the one meet, or the bottom where each meet is at `never`. */
export type MeetOptions<X, Y> = DropNever<
    Distribute<FactorOptions<X>, FactorOptions<Y>>
> extends infer Ms extends readonly unknown[]
    ? Ms extends readonly []
        ? never
        : Ms extends readonly [infer One]
          ? One
          : UnionCodec<DerivedUnion<Ms>, Ms>
    : never

/**
 * One meet needs no union around it; several are one flat union. A factor that lies below the
 * other is the meet, and the run time tests the order of the whole factors before it distributes a
 * union. So the type tests the order first where a factor is a union, as `meetFactors` does. The
 * order is {@link BelowT} at the `value` order, and the run time reads the `relation` order, which
 * differs at a `fill` slot only.
 *
 * A factor that holds no value absorbs, as `meetOfTwo` answers at `holdsNoValue`. The `never`
 * codec answers itself, and any other factor that holds no value, as a union of no option does,
 * answers the type `never`. The test of the second reads `HoldsNoValue`.
 */
export type MeetOfTwo<X, Y> = [TermOf<X>] extends [['never']]
    ? X
    : [TermOf<Y>] extends [['never']]
      ? Y
      : HoldsNoValue<TermOf<X>> extends true
        ? never
        : HoldsNoValue<TermOf<Y>> extends true
          ? never
          : [FactorOptions<X>, FactorOptions<Y>] extends [
                  readonly [unknown],
                  readonly [unknown],
              ]
            ? MeetOptions<X, Y>
            : [MeetBelow<X, Y>] extends ['t']
              ? X
              : [MeetBelow<Y, X>] extends ['t']
                ? Y
                : MeetOptions<X, Y>

/** The order of the meet: each factor reads open, as {@link meetFactors} reads it. */
export type MeetBelow<A, B> = BelowT<
    OpenT<TermOf<Marks<A>>>,
    OpenT<TermOf<Marks<B>>>,
    [],
    [],
    []
>

/** More than two factors fold left. */
export type FoldMeet<Fs extends readonly unknown[]> = Fs extends readonly [
    infer A,
    infer B,
    ...infer R extends readonly unknown[],
]
    ? FoldMeet<[MeetOfTwo<A, B>, ...R]>
    : Fs extends readonly [infer A]
      ? A
      : never

/**
 * Nothing, or why the type of a meet refuses these factors. An open factor holds an undeclared name
 * through a codec of its own. The run time meets the open block, and the type of a meet reads no
 * open block, so the type refuses the factor at the call.
 */
export type ValidateMeet<Fs extends readonly unknown[]> = Fs extends readonly []
    ? ErrorMessage<'[meet] a meet is taken of one factor or more, and none was given'>
    : [AnyOpen<Fs[number]>] extends [never]
      ? HeldRefusal<Fs> extends true
          ? ErrorMessage<'[meet] a factor holds a `held` or an older part that fits neither side, and the two parts are apart in neither view. An opaque function decides which common rows relate one value, and the host cannot read the function. Meet only a part that one side fits'>
          : unknown
      : ErrorMessage<'[meet] a factor holds undeclared names through a `rest` codec, and the type of a meet reads no open block. Close every factor: give it no open key entry'>

/**
 * **Whether the fold of a meet reaches a `held` or an older part that the run time refuses**, read
 * at the top node of each factor, step by step as {@link FoldMeet} folds. The rule is the last
 * refusal of `meetParts`: one top node is a `held` or an older part, no top node is a refinement,
 * the order holds in neither direction, and the two parts are apart in neither view. The order is
 * `'f'` in both directions ({@link FitsCodec}), and `'u'` in one direction is no refusal, because
 * the type cannot decide. The stored views are apart where {@link ApartG} says so, and the caller
 * views are apart where {@link ApartG} says so over the outer term of each part ({@link CallerView}),
 * as `callerApart` reads the terms. Two caller
 * adapters meet at `'u'`: a caller's adapter against a caller's adapter is one adapter or two, and
 * the type cannot see which, so the run time builds the first and refuses the second. A `held` part
 * below a field of an object is no refusal here either, and the run time refuses it.
 */
export type HeldRefusal<Fs extends readonly unknown[]> = Fs extends readonly [
    infer A,
    infer B,
    ...infer R extends readonly unknown[],
]
    ? HeldPairRefused<A, B> extends true
        ? true
        : HeldRefusal<[MeetOfTwo<A, B>, ...R]>
    : false
export type HeldPairRefused<A, B> = [
    NodeOf<TermOf<Marks<A>>>,
    NodeOf<TermOf<Marks<B>>>,
] extends [infer NA, infer NB]
    ? true extends IsPart<NA> | IsPart<NB>
        ? true extends IsRefine<NA> | IsRefine<NB> | OneAdapter<NA, NB>
            ? false
            : [FitsCodec<A, B>, FitsCodec<B, A>] extends ['f', 'f']
              ? ApartG<
                    TermOf<Marks<A>>,
                    [],
                    TermOf<Marks<B>>,
                    [],
                    []
                > extends true
                  ? false
                  : ApartG<
                          CallerView<NA, TermOf<Marks<A>>>,
                          [],
                          CallerView<NB, TermOf<Marks<B>>>,
                          [],
                          []
                      > extends true
                    ? false
                    : true
              : false
        : false
    : false
/**
 * The caller view of a node, as `callerApart` reads the terms: a `held` reads its outer term, an
 * older reading reads its current form, and any other node is its own caller view. That view is the
 * term `T` of the factor, and not the node, because the term holds the scope that binds its names.
 * The outer term of a foreign schema is `opaque`, which overlaps each view.
 */
export type CallerView<N, T> = N extends [
    'held',
    unknown,
    unknown,
    infer O,
    ...unknown[],
]
    ? O
    : N extends ['legacy', infer Current, unknown]
      ? Current
      : T
/** Whether a node is a part that no meet reads: a `held` or an older reading. */
export type IsPart<N> = N extends
    | ['held', ...unknown[]]
    | ['legacy', unknown, unknown]
    ? true
    : false
/**
 * Whether two `held` nodes carry one adapter tag. The run time meets two literal sets under one
 * adapter at the common literals ({@link commonHeldLiterals}), before it reads the refusal. The
 * type reads no literal set here, so the pair of one tag is no refusal.
 */
export type OneAdapter<NA, NB> = [HeldTag<NA>] extends [never]
    ? false
    : [HeldTag<NB>] extends [never]
      ? false
      : Same<HeldTag<NA>, HeldTag<NB>>
/**
 * The tag of the adapter of a `held` node, as `[tag]`, or `never` where the node is no `held`. The
 * tag of a library adapter is its name. The tag of a caller's adapter is `['caller']`, and the
 * type cannot tell two of them apart, because the run time tells them apart by object identity.
 */
export type HeldTag<N> = N extends [
    'held',
    unknown,
    unknown,
    unknown,
    [infer G, unknown],
    ...unknown[],
]
    ? [G]
    : never

/**
 * The options of a factor: each option of the union node it names, or the factor itself. A factor
 * that names a free name at any depth of its unions is refused here, the one place that reads it.
 */
export const meetOptions = (factor: Term): Result<readonly Term[]> => {
    const free = summandsOf(factor).find(
        (one): one is TermNode<'ref'> => one.kind === 'ref',
    )
    if (free !== undefined) {
        return new CodecError(
            `a factor of a meet names ref('${free.slot.name}'), which no scope binds yet — a meet reads the declared names at its declaration, so take the meet where the scope binds the name`,
        )
    }
    const node = nodeAs(factor, 'union')
    if (node === undefined) return [factor]
    return node.options
}

/**
 * **The common literals of two literal sets under one adapter.** The model's `Codec.meet` is the
 * intersection of the two graphs, and one adapter relates one inner literal to one outer literal.
 * So the common pairs are the pairs of the common inner literals, and the held part stays. Two
 * calls of `held` over one adapter object are one adapter here, and the result is a new `held` over
 * the meet of the inner parts and the meet of the outer parts. Two adapter objects, or one adapter
 * on one side only, give nothing: an opaque function decides which common rows relate one value,
 * so the caller refuses.
 */
export const commonHeldLiterals = (
    a: Term,
    b: Term,
): readonly Term[] | undefined => {
    const A = nodeOf(a)
    const B = nodeOf(b)
    if (A.kind !== 'held' || B.kind !== 'held') return undefined
    const identical = sameAdapter(A, B)
    // The rebuilt held side reads the meet of the two outer parts. A foreign schema has the outer
    // term `opaque`: the meet cannot read which values both schemas admit, so the call refuses.
    const rebuilt =
        sameOrigin(A, B) && clauseForm(A.outer) && clauseForm(B.outer)
    if (!identical && !rebuilt) return undefined
    const inner = commonLiterals(A.inner, B.inner)
    if (inner === undefined) return undefined
    const outer =
        clauseForm(A.outer) && clauseForm(B.outer)
            ? commonLiterals(A.outer, B.outer)
            : [A.outer]
    if (outer === undefined || inner.length === 0 || outer.length === 0) {
        return []
    }
    const [innerTerm, outerTerm] = [inner, outer].map(termOfTerms)
    if (!innerTerm || !outerTerm) return undefined
    // one call of `held` is one pair `f` and `g`, and a library adapter has no object of a caller
    const adapt = A.adapt
    if (identical || adapt === undefined) {
        return [{ ...A, inner: innerTerm, outer: outerTerm }]
    }
    // the adapter closes over the codec of the outer side, and the closure is part of the term, so
    // this interpretation belongs to the construction of the term and cannot wait for the end
    // one `held` over the meets of the two sides: its held side check reads the meet of the two
    // outer parts, which are the values that both sides write
    return [
        heldTerm(
            innerTerm,
            codecOfTerm<unknown, AttributeValue>(outerTerm),
            adapt,
        ),
    ]
}

/** The common literals of two pinned terms of one form, or nothing where the form differs. */
export const commonLiterals = (
    a: Term,
    b: Term,
): readonly Term[] | undefined => {
    const left = clauseForm(a)
    const right = clauseForm(b)
    if (left === undefined || right === undefined) return undefined
    if (left.adapter !== undefined || right.adapter !== undefined) {
        return commonHeldLiterals(a, b)
    }
    if (left.alts.base !== right.alts.base) return []
    return optionsOf(a).filter((one) => {
        const value = clauseForm(one)?.alts.ls[0]
        return (
            value !== undefined &&
            right.alts.ls.some((tag: unknown) => sameLiteral(value, tag))
        )
    })
}

/** The term of a list of terms of one base: the bottom, the one term, or their union. */
const termOfTerms = (terms: readonly Term[]): Term => {
    const [only] = terms
    if (only === undefined) return bottom
    return terms.length === 1 ? only : { kind: 'union', options: terms }
}

/** The term of `never`: the meet of two parts that share no value. */
const bottom: Term = /* @__PURE__ */ termOf(never)

/**
 * **The meet of two terms that are neither a union nor `never`**, at the reading of each side: the
 * intersection of the two relations between stored rows and decoded values. {@link meetFactors} hands
 * over two parts only where neither part is a union. Two sides that hold
 * one set of values at their readings meet at the left side. Two objects meet on their alignment,
 * and no order decides them, so {@link fits} is a consequence of the meet and no premise of it. Any
 * other pair meets by the order of the walk first: where one side lies below the other, the meet
 * is that side. Two lists then meet on their aligned rows, and two sets by element.
 *
 * **Two parts apart in one view meet at the bottom**, whatever adapter sits over them. The stored
 * views of the two parts share no attribute, or the caller views share no value: each view is a
 * projection of the relation, so the two relations share no pair.
 *
 * **A refinement reads through**, as the model's `rowSpecC` reads `refine`: the meet refines the
 * meet of its inner term with the other side by the same predicate. A pair of the meet is one row
 * and one value that both sides relate, so the predicate reads that value on either side, whatever
 * adapter the other side holds. A `held` or an older reading meets only a part that it lies below,
 * because an opaque function decides which common rows relate one value.
 */
export const meetParts = (a: Term, b: Term, walk: MeetWalk): Result<Term> => {
    const A = nodeOf(a)
    const B = nodeOf(b)
    const readA = readAs(A, walk.readings[0])
    const readB = readAs(B, walk.readings[1])
    const aBelow = below(readA, readB, walk.order)
    const bBelow = below(readB, readA, walk.order)
    // two sides that hold one set of values at their readings meet at either side, so the meet of
    // one term with itself ends, and the walk of a recursive term ends where the two sides agree
    if (aBelow && bBelow) return a
    if (A.kind === 'object' && B.kind === 'object') {
        return meetObjects(A, B, walk)
    }
    const common = commonLiterals(A, B)
    if (common !== undefined) return termOfTerms(common)
    if (aBelow) return a
    if (bBelow) return b
    if (A.kind === 'list' && B.kind === 'list') return meetLists(A, B, walk)
    if (A.kind === 'set' && B.kind === 'set') {
        const elem = meetOfTwo(A.elem, B.elem, walk)
        if (failed(elem)) return elem
        return nodeOf(elem).kind === 'never' ? bottom : { kind: 'set', elem }
    }
    // two parts apart in the stored view or in the caller view share no pair, whatever adapter sits
    // over them: the meet is the bottom. Only a pair apart in neither view can need a function to
    // decide. The caller view reads each side at its reading, because an open side holds more values
    if (storedApart(A, B) || callerApart(readA, readB)) return bottom
    if (A.kind === 'refine') {
        return refined(A, () => meetOfTwo(A.inner, b, walk))
    }
    if (B.kind === 'refine') {
        return refined(B, () => meetOfTwo(a, B.inner, walk))
    }
    for (const one of [A, B]) {
        if (one.kind === 'held' || one.kind === 'legacy') {
            return new CodecError(
                `[meet] a factor holds a \`${one.kind}\` part that fits neither side, and the two parts are apart in neither view. An opaque function decides which common rows relate one value: ${one.kind === 'held' ? 'the adapter of the part, a caller adapter or a library adapter such as `decimalText`' : 'the older reader of the part'}. The host cannot read the function. Meet only a part that one side fits`,
            )
        }
    }
    // a branch that the code cannot reach: each pair of kinds that no rule above meets is apart in a
    // view, and a refusal here is a broken invariant, so it throws
    throw new CodecError(
        `[meet] no rule of the meet covers a \`${kindName(A)}\` against a \`${kindName(B)}\``,
    )
}

/**
 * The refinement `r` over the meet `inner` of its inner term with the other side, by the predicate
 * of `r`. `never` where the inner meet holds no value.
 */
export const refined = (
    r: TermNode<'refine'>,
    inner: () => Result<Term>,
): Result<Term> => {
    const met = inner()
    if (failed(met)) return met
    return holdsNoValue(met) ? bottom : { kind: 'refine', inner: met, q: r.q }
}

/** A term at a reading: as declared, or its opening. */
export const readAs = (t: Term, reading: MeetReading): Term =>
    reading === 'open' ? opened(t) : t

/**
 * **The emptiness of a product is a strong conjunction.** A factor that holds no common value empties
 * the product, whatever another factor does. A refusal of the meet is the unknown value, so it
 * decides only where no factor of the product is empty. Each factor gives its meet, `undefined` where
 * the factor is empty, or a refusal. The product is `undefined` at the first empty factor, else the
 * first refusal in the order of the factors, else the meets.
 */
const conjoin = <T>(
    factors: Iterable<() => Result<T | undefined>>,
): Result<readonly T[]> | undefined => {
    const met: T[] = []
    let refusal: CodecError | undefined
    for (const factor of factors) {
        const one = factor()
        if (one === undefined) return undefined
        if (failed(one)) refusal ??= one
        else met.push(one)
    }
    return refusal ?? met
}

/**
 * **Two lists meet on their aligned rows**, the model's `alignedRows`. A side with no spread fixes
 * one length, and the meet is the row of each side at that length, met position by position. Two
 * spreading sides share each length from the longer declared part up. Below `hi`, the sum of the
 * longer prefix and the longer suffix, each common length is one fixed row. From `hi` up, each row
 * holds the meets of the row at `hi` at its ends and the meet of the two spreads between them: one
 * list term, the tail. A row with a position at `never` holds no value and drops. The meet is the
 * union of the rows that stay, and `never` where none stays. The positions of a row are the factors
 * of one product, so a position at `never` drops the row, even where another position refuses.
 */
export const meetLists = (
    A: TermNode<'list'>,
    B: TermNode<'list'>,
    walk: MeetWalk,
): Result<Term> => {
    const meetAt = (x: Term, y: Term): Result<Term> => meetOfTwo(x, y, walk)
    const positions = (
        ls: readonly Term[],
        rs: readonly Term[],
    ): Result<readonly Term[]> | undefined =>
        conjoin(
            ls.flatMap((one, at) => {
                const there = rs[at]
                return there === undefined
                    ? []
                    : [
                          () =>
                              andThen(meetAt(one, there), (met) =>
                                  holdsNoValue(met) ? undefined : met,
                              ),
                      ]
            }),
        )
    const rows = alignedRows(A.pre, A.spread, A.suf, B.pre, B.spread, B.suf)
    const spread = A.spread !== undefined && B.spread !== undefined
    const hi = spread
        ? Math.max(A.pre.length, B.pre.length) +
          Math.max(A.suf.length, B.suf.length)
        : Number.POSITIVE_INFINITY
    const terms: Term[] = []
    for (const [ls, rs] of rows) {
        if (ls.length >= hi) continue
        const pre = positions(ls, rs)
        if (failed(pre)) return pre
        if (pre !== undefined) terms.push({ kind: 'list', pre, suf: [] })
    }
    if (spread) {
        const at = rows.find(([ls]) => ls.length === hi)
        const ends = at && positions(at[0], at[1])
        const split = Math.max(A.pre.length, B.pre.length)
        if (failed(ends)) return ends
        if (ends !== undefined) {
            const tail = meetAt(A.spread, B.spread)
            if (failed(tail)) return tail
            terms.push({
                kind: 'list',
                pre: ends.slice(0, split),
                spread: tail,
                suf: ends.slice(split),
            })
        }
    }
    return termOfTerms(terms)
}

/**
 * **Two slots at one name meet** at the meet of their codecs, and at the meet of their presence. The
 * presence of a slot is one element of the order of {@link absentBelow}, at the order of the walk,
 * so the meet is the greatest lower bound in that order: the mark of the side that lies below the
 * other, and `req` where neither side does. A slot that one side leaves undeclared is the open key
 * entry of that side, an optional slot at the block, as {@link aligned} gives it. An `opaque`
 * block meets at the codec of the other side, and the presence of the slot meets as any other.
 *
 * At the `relation` order two fills meet at a fill only where the fill values are one value
 * ({@link fillEquals}), as the model's `absentAgreeG` admits two fills only there. Two fills
 * with different fill values, and a fill beside an `optional` slot, share no pair at the absent row,
 * so the slot is required over the meet of the two codecs. At the `value` order a fill reads as a
 * required slot, so it lies below `optional` and the fill stays.
 *
 * A fill stays only where the meet of the two codecs writes the fill value. At the `value` order a
 * required slot of the pattern lies above the fill, and the meet can refuse the fill value, so the
 * slot is then required.
 *
 * `undefined` where a required slot meets at `never`, and the object holds no value.
 */
export const meetSlots = (
    [mine, theirs]: readonly [Field, Field],
    walk: MeetWalk,
): Result<Field | undefined> => {
    if (mine === theirs) return mine
    const t = meetOfTwo(mine.def, theirs.def, walk)
    if (failed(t)) return t
    const lower = absentBelow(mine, theirs, walk.order)
        ? mine
        : absentBelow(theirs, mine, walk.order)
          ? theirs
          : undefined
    // a fill stays where the meet writes the fill value. Where the meet refuses the fill value, the
    // absent row has no pair in the meet, so the slot is required, as `fill` itself would refuse
    const below =
        lower?.mark === 'fill' &&
        unboundRefs([t]).size === 0 &&
        fillRefusal(codecOfTerm(t), lower.v) !== undefined
            ? undefined
            : lower
    switch (below?.mark) {
        case 'fill':
            return fillField(t, below.v)
        case 'undefinable':
            return markField('undefinable', t)
        case 'optional':
            return markField('optional', t)
        default:
            return holdsNoValue(t) ? undefined : markField('req', t)
    }
}

/**
 * **Two objects meet on their alignment**, each side at its reading. Each aligned pair meets, and
 * the two open blocks meet. The result is closed where both objects are closed, and where the two
 * blocks meet at `never`. A closed result holds no undeclared name, so a name that one side leaves
 * undeclared and that meets at `never` is no name of the result.
 *
 * The names and the open blocks are the factors of one product, so a required name that holds no
 * common value empties the meet, and the order of the names decides nothing.
 */
export const meetObjects = (
    A: TermNode<'object'>,
    B: TermNode<'object'>,
    walk: MeetWalk,
): Result<Term> => {
    const block =
        A.body.rest === undefined && B.body.rest === undefined
            ? undefined
            : meetOfTwo(
                  blockOf(A.body, walk.readings[0]),
                  blockOf(B.body, walk.readings[1]),
                  walk,
              )
    const rest =
        block === undefined || failed(block) || holdsNoValue(block)
            ? undefined
            : block
    const named = conjoin(
        aligned(A.body, B.body, walk.readings).map(
            ([name, mine, theirs]) =>
                () =>
                    andThen(meetSlots([mine, theirs], walk), (slot) =>
                        slot === undefined
                            ? undefined
                            : {
                                  name,
                                  slot,
                                  declared: [
                                      Object.hasOwn(A.body.fields, name),
                                      Object.hasOwn(B.body.fields, name),
                                  ] as const,
                              },
                    ),
        ),
    )
    if (named === undefined) return bottom
    if (failed(block)) return block
    if (failed(named)) return named
    const fields: Record<string, Field> = {}
    for (const { name, slot, declared } of named) {
        // a closed result holds no name that no side declares and that holds no value. The rule reads
        // the slot and not its term: `undefinable` over `never` holds the absent row with the key set
        // to `undefined`, so the name stays, and only an `optional` slot over `never` drops
        if (
            rest === undefined &&
            !(declared[0] && declared[1]) &&
            holdsNoValue(slot.def) &&
            slot.mark === 'optional'
        )
            continue
        setOwn(fields, name, slot)
    }
    return {
        kind: 'object',
        body: rest === undefined ? { fields } : { fields, rest },
    }
}

/**
 * The binary meet at the reading of each side: `never` absorbs, `opaque` is the unit, a union
 * distributes, and the parts meet otherwise. Each rule reads the node behind each `ref`, as the
 * model reads the term, so a thunk changes no meet.
 */
export const meetOfTwo = (
    first: Term,
    second: Term,
    walk: MeetWalk,
): Result<Term> => {
    if (holdsNoValue(first) || holdsNoValue(second)) {
        return bottom
    }
    const A = nodeOf(first)
    const B = nodeOf(second)
    if (B.kind === 'opaq') return first
    if (A.kind === 'opaq') return second
    // **A pair on the path of the walk is a `ref` to its own meet.** The meet of two recursive terms
    // is recursive, so the walk meets the pair again. The `ref` binds the meet of the pair when the
    // walk of the pair returns, and closes the cycle there
    const entered = walk.entered.get(A) ?? new Map<Term, RefSlot>()
    const known = entered.get(B)
    if (known !== undefined) return { kind: 'ref', slot: known }
    const slot: RefSlot = { name: 'meet' }
    walk.entered.set(A, entered.set(B, slot))
    const met = meetFactors(first, second, walk)
    entered.delete(B)
    if (!failed(met)) slot.bound = { [slot.name]: met }
    return met
}

/** The key set of a factor that is a dissection, read through its `ref`s. */
const keysOf = (factor: Term): readonly string[] | undefined => {
    return nodeAs(factor, 'union')?.keys
}

/**
 * A union distributes, outer over the options of the first factor, and two parts meet. **A factor
 * that lies below the other is the meet**, at the readings of the walk, so the walk distributes a
 * union only where neither factor lies below the other. Two options of the distribution can
 * otherwise meet the other factor at two codecs that overlap, which no union holds.
 */
export const meetFactors = (
    first: Term,
    second: Term,
    walk: MeetWalk,
): Result<Term> => {
    const lefts = meetOptions(first)
    if (failed(lefts)) return lefts
    const rights = meetOptions(second)
    if (failed(rights)) return rights
    if (lefts.length === 1 && rights.length === 1) {
        const [left] = lefts
        const [right] = rights
        // a union of one option around a union has one option that is a union, and no part is a union
        if (
            left !== undefined &&
            right !== undefined &&
            nodeOf(left).kind !== 'union' &&
            nodeOf(right).kind !== 'union'
        ) {
            return meetParts(left, right, walk)
        }
    }
    const readFirst = readAs(first, walk.readings[0])
    const readSecond = readAs(second, walk.readings[1])
    if (below(readFirst, readSecond, walk.order)) return first
    if (below(readSecond, readFirst, walk.order)) return second
    // the distribution as a grid: a row for each option of the first factor, a column for each option
    // of the second, and a cell holds the meet of the two options, or nothing where it is `never`
    const grid: (Term | undefined)[][] = []
    for (const left of lefts) {
        const row: (Term | undefined)[] = []
        for (const right of rights) {
            const one = meetOfTwo(left, right, walk)
            if (failed(one)) return one
            row.push(nodeOf(one).kind === 'never' ? undefined : one)
        }
        grid.push(row)
    }
    const meets = grid.flat().filter((one) => one !== undefined)
    // one meet needs no union around it. Several are one flat union, built through `union` itself
    // so `agrees` runs over the meets
    const [only] = meets
    if (only === undefined) return bottom
    if (meets.length === 1) return only
    // **A dissection factor keeps its key set exactly where each of its options gives at most one
    // option of the result**: the index needs one result option for each assignment. A result option
    // lies below one option of each factor, so it names a literal at every key of each factor that
    // is a dissection, and the count of a row or of a column is the whole condition
    const atMostOne = (cells: readonly unknown[][]) =>
        cells.every((cell) => cell.length <= 1)
    const keptFirst = atMostOne(
        grid.map((row) => row.filter((one) => one !== undefined)),
    )
        ? keysOf(first)
        : undefined
    const keptSecond = atMostOne(
        rights.map((_, at) =>
            grid.map((row) => row[at]).filter((one) => one !== undefined),
        ),
    )
        ? keysOf(second)
        : undefined
    // a dissection holds objects, so a result option that is a union, a refinement or any other term
    // leaves the join: `dissect` reads each option as an object, or as a `ref` that a scope binds
    const keys = meets.every(indexable)
        ? [...new Set([...(keptFirst ?? []), ...(keptSecond ?? [])])]
        : []
    if (keys.length === 0) return joinOf(meets)
    const keyed: TermNode<'union'> = { kind: 'union', options: meets, keys }
    // the index of a dissection, on the term: an assignment that two options share is refused here,
    // as `dissect` refuses it. A tag behind an unbound `ref` is indexed where a scope binds it
    if (unboundRefs(meets).size === 0) {
        const index = dissectionOf(keyed, keys).resolution()
        if (failed(index)) return index
    }
    return keyed
}

/**
 * **The meet that reads the option as written and the pattern open.** The option `o` lies below the
 * pattern `p` ({@link fits}) exactly where this meet is `o`, up to a refinement and an older
 * reading, whose functions the host cannot read, and `o` overlaps `p` exactly where this meet holds
 * a value. A pattern has no decode of its own, so the walk reads the `value` order.
 */
export const meetOrdered = (option: AnyCodec, pattern: AnyCodec): AnyCodec =>
    orThrow(
        andThen(
            meetOfTwo(
                termOf(option),
                termOf(pattern),
                walkAt(asOrdered, 'value'),
            ),
            (met) => codecOfMeet([option, pattern], met),
        ),
    )

/**
 * The codec of a meet, the one interpretation at the end of the walk. A meet that is the term of a
 * factor is that factor, so a factor that lies below the others is returned as it was written.
 */
const codecOfMeet = (factors: readonly AnyCodec[], met: Term): AnyCodec =>
    factors.find((one) => termOf(one) === met) ??
    (met === bottom ? never : codecOfTerm(met))

/**
 * The meet of the factors, with a refusal as a value. `meet` throws the refusal at its one exit, and
 * a caller that reads a refusal as data reads this function.
 *
 * **The emptiness of an intersection is a strong conjunction over all its factors.** A refusal of
 * one pair is the unknown value, and a pair that meets at `never` decides over it. The walk replaces
 * the first pair that does not refuse by its meet, and ends at `never` or at one term. The
 * intersection refuses only where each pair refuses, so each order of the factors gives one answer.
 * Where no pair refuses, the first pair is the first two factors, and the walk is the fold from the
 * left.
 */
export const meetResult = (factors: readonly AnyCodec[]): Result<AnyCodec> => {
    const [head, ...rest] = factors.map(termOf)
    if (head === undefined) {
        return new CodecError(
            'a meet is taken of one factor or more, and none was given',
        )
    }
    const terms: [Term, ...Term[]] = [head, ...rest]
    while (terms.length > 1) {
        let refusal: CodecError | undefined
        let merged = false
        scan: for (const [at, left] of terms.entries()) {
            for (const [to, right] of terms.entries()) {
                if (to <= at) continue
                const met = meetOfTwo(
                    left,
                    right,
                    walkAt(asComposed, 'relation'),
                )
                if (failed(met)) {
                    refusal ??= met
                    continue
                }
                if (holdsNoValue(met)) return codecOfMeet(factors, met)
                terms[at] = met
                terms.splice(to, 1)
                merged = true
                break scan
            }
        }
        // a branch that the code cannot reach with no refusal: two terms or more hold a pair, and a
        // pair that does not merge refuses
        if (!merged) {
            return (
                refusal ??
                new CodecError('[meet] two terms or more hold no pair')
            )
        }
    }
    return codecOfMeet(factors, terms[0])
}

/**
 * **The meet of codecs: the values that every factor holds**, as TypeScript reads `A & B`.
 *
 * Each factor reads open: a closed object holds each undeclared name at `opaque`. So two objects
 * meet at the union of their names, a name that one factor declares keeps the codec of that factor,
 * and a shared name holds the meet of its two fields. A fill that one factor declares becomes a
 * required slot, because the fill and the open slot of the other factor share no absent row. The
 * result closes again where both factors are closed. The meet of two recursive factors is
 * recursive, and a `ref` closes it.
 *
 * Two literal sets meet at their common literals, a base meets its own literal at the literal, and
 * two bases of different members meet at `never`. A list and a set meet by element, and a fixed list
 * meets position by position. A union distributes, outer over the first factor's options and inner
 * over the second: the `flatMap` order. `never` absorbs.
 *
 * **More than two factors meet as one intersection.** Each order of the factors gives one answer: a
 * pair that holds no common value empties the meet, whatever another pair refuses ({@link meetResult}),
 * and `meet(a)` is `a`. The type folds left ({@link FoldMeet}).
 *
 * @example
 * ```ts
 * meet(object({ petId: string }), object({ price: decimal }))
 * meet(union([object({ a: string }), object({ b: string })]), object({ n: boolean }))
 * ```
 */
export const meet = <const Fs extends readonly AnyCodec[]>(
    ...factors: Fs & ValidateMeet<Fs>
): FoldMeet<Fs> =>
    // one cast, where the run-time fold meets a type computed from the tuple of factors: the fold
    // returns `AnyCodec`, and `FoldMeet` is the same fold on the types, which the host cannot prove
    // equal. `tsc` refuses the line without the cast: `AnyCodec` is not assignable to `FoldMeet<Fs>`
    orThrow(meetResult(factors)) as FoldMeet<Fs>
