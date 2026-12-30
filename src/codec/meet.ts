import type { ErrorMessage, show } from '../utils'
import type { MissingCodec } from './adapters'
import { fillRefusal, heldTerm, legacyTerm } from './adapters'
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
import { agreesMet, alignedRows, callerApart, storedApart } from './scoped'
import type { FocusAt, RootOf } from './scopePath'
import { isLocated, restrictResult } from './scopePath'
import type { HasPlace } from './scopeSlice'
import type {
    BelowT,
    FitsCodec,
    IsRef,
    IsRefine,
    MeetReading,
    MeetWalk,
} from './separation'
import {
    aligned,
    asComposed,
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
    childrenOf,
    clauseForm,
    fillField,
    holdsNoValue,
    joinOf,
    kindName,
    markField,
    nodeAs,
    nodeOf,
    openBlock,
    optionsOf,
    readsRaw,
    sameAdapter,
    sameOrigin,
    unboundRefs,
    withDef,
} from './term'
import { own, sameLiteral } from './value'

/**
 * The meet of two slots at one name. The type reads no fill value, so the run time decides where
 * two fills hold two fill values, and gives `req` there.
 */
type MeetSlot<A, B> = MeetCodecs<Marks<A>, Marks<B>> extends infer M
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
 * A meet at `never` is the codec `never`, because a slot that may be absent still holds the absent
 * row: `optional(never)` decodes to `{}`.
 */
type MarkedMeet<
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

type SlotMark<S> = S extends { readonly mark: infer M } ? M : 'req'

type MeetMark<A, B> = 'req' extends A | B
    ? 'req'
    : 'fill' extends A | B
      ? [A, B] extends ['fill', 'fill']
          ? 'fill'
          : 'req'
      : 'undefinable' extends A | B
        ? 'undefinable'
        : 'optional'

type MeetCodecs<A, B> = [StoredMembers<A> & StoredMembers<B>] extends [never]
    ? never
    : [A, B] extends [AnyObjectCodec, AnyObjectCodec]
      ? MeetObjects<A, B>
      : [MeetBelow<A, B>] extends ['t']
        ? A
        : [MeetBelow<B, A>] extends ['t']
          ? B
          : [TermOf<B>] extends [['opaq']]
            ? MeetRaw<A, B>
            : [TermOf<A>] extends [['opaq']]
              ? MeetRaw<B, A>
              : [ArrayElement<A>] extends [never]
                ? MeetByDecoded<A, B>
                : [ArrayElement<B>] extends [never]
                  ? MeetByDecoded<A, B>
                  : MeetArrays<ArrayElement<A>, ArrayElement<B>>

/**
 * The meet of a codec `C` and a declared `opaque`, the codec `Raw`, where `C` holds a part that is not
 * raw. Each part of `C` meets the identity, as `rawAt` gives it at run time. The object is open,
 * because `opaque` holds each undeclared name.
 */
type MeetRaw<C, Raw> = IsRef<TermOf<C>> extends true
    ? RawRecursive<OpenT<TermOf<C>>, C>
    : C extends {
            readonly spec: infer S extends Record<string, ObjectSlot>
        }
      ? RawSpecs<S, Raw> extends infer Met extends Record<string, ObjectSlot>
          ? HoldsNone<Met> extends true
              ? never
              : ObjectCodec<show<Met>, Raw & AnyCodec>
          : never
      : [ArrayElement<C>] extends [never]
        ? RawApart<NodeOf<TermOf<C>>> extends true
            ? never
            : Overlap<Raw, C>
        : MeetArrays<ArrayElement<C>, Raw>
/** The opened term is the answer for a recursive codec: a walk of its slots does not end. */
type RawRecursive<T, C> = AttributeCodec<
    DecodeTerm<T>,
    AttributeOf<C> & AttributeValue
> &
    TermMark<T>
type RawSpecs<S, Raw> = {
    readonly [K in keyof S]: MeetSlot<S[K], MarkedMeet<'optional', Raw>>
}
/**
 * Whether the caller side of a `held` is apart from the raw values of its stored side. No value is
 * then common to the `held` and to a declared `opaque`.
 */
type RawApart<N> = N extends ['held', unknown, infer I, infer O, ...unknown[]]
    ? NodeOf<I> extends ['held', ...unknown[]]
        ? false
        : ApartG<O, [], I, [], []>
    : N extends ['refine', infer I, ...unknown[]]
      ? RawApart<NodeOf<I>>
      : false

/**
 * Whether the run time refuses the node against a declared `opaque`. A `held` that is not apart from
 * its raw values is refused. An older reading reads its current form here.
 */
type RawRefused<N> = N extends ['held', ...unknown[]]
    ? RawApart<N> extends true
        ? false
        : true
    : N extends ['legacy', infer Current, unknown]
      ? RawRefused<NodeOf<Current>>
      : false

/** The element of an `array` codec, or `never` for any other codec. */
type ArrayElement<C> = C extends { readonly [elementMarker]?: infer E }
    ? unknown extends E
        ? never
        : E
    : never

/**
 * Where the elements meet at `never`, the codec keeps the empty list. The row of length zero stays,
 * so the result is not `never`.
 */
type MeetArrays<EA, EB> = MeetOfTwo<EA, EB> extends infer M
    ? [M] extends [never]
        ? ArrayOver<typeof never>
        : M extends AnyCodec
          ? ArrayOver<M>
          : never
    : never

type MeetByDecoded<A, B> = [Decoded<A> & Decoded<B>] extends [never]
    ? never
    : MeetLiterals<A, B>

/**
 * The type reads no bytes of a `binary` literal. A side of another form is `Overlap`.
 */
type MeetLiterals<A, B> = [PlainLits<TermOf<A>>] extends [never]
    ? [PlainLits<TermOf<B>>] extends [never]
        ? Overlap<A, B>
        : MeetInexact<A, B>
    : [PlainLits<TermOf<B>>] extends [never]
      ? MeetInexact<B, A>
      : CommonCodec<CommonLits<PlainLits<TermOf<A>>, PlainLits<TermOf<B>>>, A>
type MeetInexact<W, E> = Inexact<TermOf<W>> extends true
    ? CommonCodec<WithinLits<PlainLits<TermOf<E>>, Decoded<W>>, E>
    : Overlap<W, E>
type WithinLits<Ls extends unknown[], D> = Ls extends [
    infer Head,
    ...infer Rest extends unknown[],
]
    ? [DecodeTerm<Head>] extends [D]
        ? [Head, ...WithinLits<Rest, D>]
        : WithinLits<Rest, D>
    : []
/**
 * The last member decides the decoded type of an intersection, so the member that states the decoded
 * intersection comes last.
 */
type Overlap<A, B> = A &
    B &
    AttributeCodec<
        Decoded<A> & Decoded<B>,
        AttributeOf<A> & AttributeOf<B> & AttributeValue
    >
/**
 * An inexact literal names no value that two terms share, so it is `never`.
 */
type PlainLits<T> = Inexact<T> extends true
    ? never
    : T extends ['prim', ['literal', PlainBase, unknown]]
      ? [T]
      : T extends ['union', infer Os extends unknown[]]
        ? [Os[number]] extends [['prim', ['literal', PlainBase, unknown]]]
            ? Os
            : never
        : never
type PlainBase = 'string' | 'number' | 'boolean'
type CommonLits<As extends unknown[], Bs extends unknown[]> = As extends [
    infer Head,
    ...infer Rest extends unknown[],
]
    ? InLits<Head, Bs> extends true
        ? [Head, ...CommonLits<Rest, Bs>]
        : CommonLits<Rest, Bs>
    : []
type InLits<L, Bs extends unknown[]> = Bs extends [
    infer Head,
    ...infer Rest extends unknown[],
]
    ? Same<L, Head> extends true
        ? true
        : InLits<L, Rest>
    : false
type CommonCodec<Ls extends unknown[], A> = Ls extends []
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
 * A fill lies below no optional slot, so an undeclared name is required at the fill codec.
 */
type Unfilled<S> = S extends {
    readonly mark: 'fill'
    readonly [markedCodec]: infer C
}
    ? C
    : S

type MeetSpecs<A, B> = {
    readonly [K in keyof Omit<A, keyof B>]: Unfilled<A[K & keyof A]>
} & {
    readonly [K in keyof Omit<B, keyof A>]: Unfilled<B[K & keyof B]>
} & {
    readonly [K in keyof A & keyof B]: MeetSlot<A[K], B[K]>
}

type HoldsNone<S> = true extends {
    [K in keyof S]: [S[K]] extends [never] ? true : false
}[keyof S]
    ? true
    : false

type MeetObjects<X, Y> = X extends {
    readonly spec: infer A extends Record<string, ObjectSlot>
}
    ? Y extends { readonly spec: infer B extends Record<string, ObjectSlot> }
        ? HoldsNone<MeetSpecs<A, B>> extends true
            ? never
            : ObjectCodec<show<MeetSpecs<A, B>>>
        : MeetSlot<X, Y>
    : MeetSlot<X, Y>

type DistributeOne<X, Ys extends readonly unknown[]> = {
    [I in keyof Ys]: MeetObjects<X, Ys[I]>
}

type Distribute<
    Xs extends readonly unknown[],
    Ys extends readonly unknown[],
> = Xs extends readonly [infer H, ...infer T extends readonly unknown[]]
    ? [...DistributeOne<H, Ys>, ...Distribute<T, Ys>]
    : []

type DropNever<Ms extends readonly unknown[]> = Ms extends readonly [
    infer H,
    ...infer T extends readonly unknown[],
]
    ? [H] extends [never]
        ? DropNever<T>
        : [TermOf<H>] extends [never]
          ? // an overlap of two codecs of two forms has no one term. It is not a meet at `never`.
            [H, ...DropNever<T>]
          : [TermOf<H>] extends [['never']]
            ? DropNever<T>
            : [H, ...DropNever<T>]
    : []

type MeetOptions<X, Y> = DropNever<
    Distribute<FactorOptions<X>, FactorOptions<Y>>
> extends infer Ms extends readonly unknown[]
    ? Ms extends readonly []
        ? never
        : Ms extends readonly [infer One]
          ? One
          : UnionCodec<DerivedUnion<Ms>, Ms>
    : never

/**
 * The type tests the order of whole factors before it distributes a union, as the run time does.
 * The run time reads the `relation` order, which differs from the `value` order only at a `fill` slot.
 */
type MeetOfTwo<X, Y> = [TermOf<X>] extends [['never']]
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

type MeetBelow<A, B> = BelowT<
    OpenT<TermOf<Marks<A>>, ['raw']>,
    OpenT<TermOf<Marks<B>>, ['raw']>,
    [],
    [],
    []
>

type FoldMeet<Fs extends readonly unknown[]> = Fs extends readonly [
    infer A,
    infer B,
    ...infer R extends readonly unknown[],
]
    ? FoldMeet<[MeetOfTwo<A, B>, ...R]>
    : Fs extends readonly [infer A]
      ? A
      : never

/**
 * The run time meets an open block, and the type reads no open block. So the type refuses an open
 * factor at the call.
 */
type ValidateMeet<Fs extends readonly unknown[]> = Fs extends readonly []
    ? ErrorMessage<'[meet] a meet is taken of one factor or more, and none was given'>
    : [AnyOpen<Fs[number]>] extends [never]
      ? FoldRefusal<Fs>
      : ErrorMessage<'[meet] a factor holds undeclared names through a `rest` codec, and the type of a meet reads no open block. Close every factor: give it no open key entry, and name a declared `opaque` last'>

/**
 * The type refuses a fold that reaches a `held` or an older part, as the run time does. `'u'` in one
 * direction is no refusal, because the type cannot decide the order. Two caller adapters meet at
 * `'u'`: the type cannot see whether they are one adapter or two, so the run time refuses the second.
 * A `held` part below a field of an object is refused at run time only. An object that meets a
 * declared `opaque` is open, so the type refuses the next factor of the fold.
 */
type FoldRefusal<Fs extends readonly unknown[]> = Fs extends readonly [
    infer A,
    infer B,
    ...infer R extends readonly unknown[],
]
    ? HeldPairRefused<A, B> extends true
        ? ErrorMessage<'[meet] a factor holds a `held` or an older part that fits neither side, and the two parts are apart in neither view. An opaque function decides which common rows relate one value, and the host cannot read the function. Meet only a part that one side fits'>
        : R extends readonly []
          ? unknown
          : ValidateMeet<[MeetOfTwo<A, B>, ...R]>
    : unknown
/**
 * The refusal needs the two parts apart in neither view. A pair apart in one view shares no pair. A
 * `held` meets as `opened` reads it, so where a factor writes as a `held` the type reads both factors
 * open. An older reading over any other form is read closed: the type states no premise of its two
 * current forms, and an open reading refuses a meet that the run time builds.
 */
type HeldPairRefused<A, B> = [TermOf<Marks<B>>] extends [['opaq']]
    ? RawRefused<NodeOf<TermOf<Marks<A>>>>
    : [TermOf<Marks<A>>] extends [['opaq']]
      ? RawRefused<NodeOf<TermOf<Marks<B>>>>
      : true extends
              | WritesHeld<NodeOf<TermOf<Marks<A>>>>
              | WritesHeld<NodeOf<TermOf<Marks<B>>>>
        ? PairRefused<
              OpenT<TermOf<Marks<A>>>,
              OpenT<TermOf<Marks<B>>>,
              [MeetBelow<A, B>, MeetBelow<B, A>]
          >
        : PairRefused<
              TermOf<Marks<A>>,
              TermOf<Marks<B>>,
              [FitsCodec<A, B>, FitsCodec<B, A>]
          >
type PairRefused<TA, TB, Below> = [NodeOf<TA>, NodeOf<TB>] extends [
    infer NA,
    infer NB,
]
    ? true extends IsPart<NA> | IsPart<NB>
        ? true extends IsRefine<NA> | IsRefine<NB> | OneAdapter<NA, NB>
            ? false
            : Below extends ['f', 'f']
              ? ApartG<TA, [], TB, [], []> extends true
                  ? false
                  : ApartG<
                          CallerView<NA, TA>,
                          [],
                          CallerView<NB, TB>,
                          [],
                          []
                      > extends true
                    ? false
                    : true
              : false
        : false
    : false
/** Whether a node writes as a `held`: the node, or the current form of an older reading. */
type WritesHeld<N> = N extends ['held', ...unknown[]]
    ? true
    : N extends ['legacy', infer Current, unknown]
      ? WritesHeld<NodeOf<Current>>
      : false
/**
 * A `held` node reads its outer term, and an older node reads its current form. The view is the term
 * `T` of the factor, not the node, because the term holds the scope that binds its names. A held side
 * with no codec has the outer term `opaque`, which overlaps each view.
 */
type CallerView<N, T> = N extends [
    'held',
    unknown,
    unknown,
    infer O,
    ...unknown[],
]
    ? O
    : N extends ['legacy', infer Current, unknown]
      ? CallerView<NodeOf<Current>, Current>
      : T
type IsPart<N> = N extends ['held', ...unknown[]] | ['legacy', unknown, unknown]
    ? true
    : false
/**
 * The run time meets two literal sets under one adapter first. The type reads no literal set, so one
 * tag is no refusal here.
 */
type OneAdapter<NA, NB> = [HeldTag<NA>] extends [never]
    ? false
    : [HeldTag<NB>] extends [never]
      ? false
      : Same<HeldTag<NA>, HeldTag<NB>>
/**
 * A caller's adapter has the tag `['caller']`. The type cannot tell two caller adapters apart. The
 * run time tells them apart by object identity.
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

const meetOptions = (factor: Term): Result<readonly Term[]> => {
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
 * One adapter relates one inner literal to one outer literal. So the common pairs are the common
 * inner literals. Two adapter objects, or one adapter on one side only, give nothing: an opaque
 * function decides which common rows relate one value.
 */
const commonHeldLiterals = (a: Term, b: Term): readonly Term[] | undefined => {
    const A = nodeOf(a)
    const B = nodeOf(b)
    if (A.kind !== 'held' || B.kind !== 'held') return undefined
    const identical = sameAdapter(A, B)
    // The rebuilt held side reads the meet of the two outer parts. A held side with no codec has
    // the outer term `opaque`. The meet cannot read the values that both pairs admit, so the call refuses.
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
    // A library adapter has no caller object. One `held` call is one pair `f` and `g`.
    const adapt = A.adapt
    if (identical || adapt === undefined) {
        return [{ ...A, inner: innerTerm, outer: outerTerm }]
    }
    // The adapter closes over the codec of the outer side. The closure is part of the term, so the
    // interpretation happens at construction. The held side check reads the meet of the two outer
    // parts, the values that both sides write.
    return [
        heldTerm(
            innerTerm,
            codecOfTerm<unknown, AttributeValue>(outerTerm),
            adapt,
        ),
    ]
}

const commonLiterals = (a: Term, b: Term): readonly Term[] | undefined => {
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

const termOfTerms = (terms: readonly Term[]): Term => {
    const [only] = terms
    if (only === undefined) return bottom
    return terms.length === 1 ? only : { kind: 'union', options: terms }
}

const bottom: Term = /* @__PURE__ */ termOf(never)

/**
 * Objects meet on their alignment, and no order decides them. A refinement reads through the other
 * side. The predicate reads the value on either side, whatever adapter the other side holds.
 * A `held` or an older part meets only a part that it lies below.
 */
export const meetParts = (a: Term, b: Term, walk: MeetWalk): Result<Term> => {
    const A = nodeOf(a)
    const B = nodeOf(b)
    const readA = readAs(A, walk.readings[0])
    const readB = readAs(B, walk.readings[1])
    const aBelow = below(readA, readB, walk.order)
    const bBelow = below(readB, readA, walk.order)
    // Two sides that hold one set of values meet at either side.
    if (aBelow && bBelow) return a
    if (A.kind === 'object' && B.kind === 'object') {
        return meetObjects(A, B, walk)
    }
    const common = commonLiterals(A, B)
    if (common !== undefined) return termOfTerms(common)
    if (aBelow) return a
    if (bBelow) return b
    const rawB = B.kind === 'opaq' ? rawAt(A, B) : undefined
    if (rawB !== undefined) return meetParts(a, rawB, walk)
    const rawA = A.kind === 'opaq' ? rawAt(B, A) : undefined
    if (rawA !== undefined) return meetParts(rawA, b, walk)
    if (A.kind === 'list' && B.kind === 'list') return meetLists(A, B, walk)
    if (A.kind === 'set' && B.kind === 'set') {
        const elem = meetOfTwo(A.elem, B.elem, walk)
        if (failed(elem)) return elem
        return nodeOf(elem).kind === 'never' ? bottom : { kind: 'set', elem }
    }
    // Parts apart in the stored view or the caller view share no pair, so the meet is the bottom.
    // The caller view reads each side at its reading: an open side holds more values.
    if (storedApart(readA, readB) || callerApart(readA, readB)) return bottom
    if (A.kind === 'refine') {
        return refined(A, () => meetOfTwo(A.inner, b, walk))
    }
    if (B.kind === 'refine') {
        return refined(B, () => meetOfTwo(a, B.inner, walk))
    }
    if (A.kind === 'legacy' || B.kind === 'legacy') {
        const met = meetReadings(a, b, walk)
        if (met !== undefined) return met
    }
    for (const one of [A, B]) {
        if (one.kind === 'held' || one.kind === 'legacy') {
            return new CodecError(
                `[meet] a factor holds a \`${one.kind}\` part that fits neither side, and the two parts are apart in neither view. An opaque function decides which common rows relate one value: ${one.kind === 'held' ? 'the adapter of the part, a caller adapter or a library adapter such as `decimalText`' : 'the read of the older term of the part, through the pair of each `held` that the older term holds'}. The host cannot read the function. Meet only a part that one side fits`,
            )
        }
    }
    // Unreachable: each pair of kinds that no rule above meets is apart in a view. A refusal here is
    // a broken invariant, so it throws.
    throw new CodecError(
        `[meet] no rule of the meet covers a \`${kindName(A)}\` against a \`${kindName(B)}\``,
    )
}

/** The read forms of a term: its current form, then each older form. A term with no older form has one read form. */
const readingsOf = (t: Term): readonly [Term, ...Term[]] => {
    const n = nodeOf(t)
    return n.kind === 'legacy' ? [...readingsOf(n.inner), n.from] : [t]
}

/**
 * The meet where a factor is a `legacy`. A `legacy` writes as its current form, and reads as a choice of its read
 * forms, each at the values that the current form writes. The meet distributes over the choice: the meet of
 * the two current forms, then the meet of each other pair of read forms.
 *
 * The premise: the two current forms write each common value to one attribute. Otherwise the meet can read a value that
 * the meet does not write. The premise decides only at a value that a pair with an older form can share. The answer
 * is `undefined` where the premise is not shown.
 */
const meetReadings = (
    a: Term,
    b: Term,
    walk: MeetWalk,
): Result<Term> | undefined => {
    const [mine, theirs] = walk.readings
    const [currentA, ...restA] = readingsOf(a)
    const [currentB, ...restB] = readingsOf(b)
    const oldersA = adding(currentA, restA, mine, walk)
    const oldersB = adding(currentB, restB, theirs, walk)
    const pairs = [
        ...oldersB.map((older) => [currentA, older] as const),
        ...oldersA.flatMap((older) =>
            [currentB, ...oldersB].map((other) => [older, other] as const),
        ),
    ]
    // Whether a value of the two current options can be a value of the pair.
    const shares = (x: Term, y: Term, oneA: Term, oneB: Term): boolean =>
        !storedApart(readAs(x, mine), readAs(y, theirs)) &&
        !callerApart(readAs(x, mine), readAs(oneA, mine)) &&
        !callerApart(readAs(y, theirs), readAs(oneB, theirs))
    const settled = optionsOf(currentA).every((oneA) =>
        optionsOf(currentB).every(
            (oneB) =>
                agreesMet(readAs(oneA, mine), readAs(oneB, theirs)) ||
                !pairs.some(([p, q]) =>
                    optionsOf(p).some((x) =>
                        optionsOf(q).some((y) => shares(x, y, oneA, oneB)),
                    ),
                ),
        ),
    )
    if (!settled) return undefined
    const met = meetOfTwo(currentA, currentB, walk)
    if (failed(met)) return met
    if (holdsNoValue(met)) return bottom
    let sofar = met
    for (const [p, q] of pairs) {
        if (p === currentA && addsNoPair(p, q, mine)) continue
        if (q === currentB && addsNoPair(q, p, theirs)) continue
        const from = meetOfTwo(
            p === currentA
                ? within(p, currentB, (x, y) => meetOfTwo(x, y, walk))
                : p,
            q === currentB
                ? within(q, currentA, (x, y) => meetOfTwo(y, x, walk))
                : q,
            walk,
        )
        if (failed(from)) return from
        if (!holdsNoValue(from)) sofar = legacyTerm(sofar, from)
    }
    return sofar
}

/** The options of the older forms that can add a pair: an option below an option of the current form adds none. */
const adding = (
    current: Term,
    olders: readonly Term[],
    reading: MeetReading,
    walk: MeetWalk,
): readonly Term[] =>
    olders.flatMap((older) => {
        const kept = optionsOf(older).filter(
            (one) =>
                !optionsOf(current).some(
                    (other) =>
                        (reading === 'written' || declaresNames(other, one)) &&
                        below(
                            readAs(one, reading),
                            readAs(other, reading),
                            walk.order,
                        ),
                ),
        )
        return kept.length === 0 ? [] : [termOfTerms(kept)]
    })

/**
 * Whether a current form adds no pair beside an older form of the other side, under the premise of `meetReadings`.
 * A partial isomorphism writes each value to the attribute that it read, so the two current forms share the pair.
 * An open object reads an undeclared name at any attribute, so the form must declare each name of the older form.
 */
const addsNoPair = (
    current: Term,
    older: Term,
    reading: MeetReading,
): boolean =>
    isPartialIso(current) &&
    (reading === 'written' || declaresNames(current, older))

/** Whether `t` declares each name that `other` declares, at each position that the two share. */
const declaresNames = (t: Term, other: Term): boolean => {
    const T = nodeOf(t)
    const O = nodeOf(other)
    if (T.kind === 'union')
        return T.options.every((one) => declaresNames(one, O))
    if (O.kind === 'union')
        return O.options.every((one) => declaresNames(T, one))
    if (O.kind === 'legacy')
        return declaresNames(T, O.inner) && declaresNames(T, O.from)
    if (O.kind === 'refine') return declaresNames(T, O.inner)
    if (T.kind === 'object' && O.kind === 'object') {
        const { fields, rest } = T.body
        return (
            rest !== undefined ||
            (O.body.rest === undefined &&
                Object.entries(O.body.fields).every(([name, field]) => {
                    const mine = own(fields, name)
                    return (
                        mine !== undefined && declaresNames(mine.def, field.def)
                    )
                }))
        )
    }
    if (T.kind === 'list' && O.kind === 'list')
        return alignedRows(
            T.pre,
            T.spread,
            T.suf,
            O.pre,
            O.spread,
            O.suf,
        ).every(([ls, rs]) =>
            ls.every((one, at) => {
                const there = rs[at]
                return there === undefined || declaresNames(one, there)
            }),
        )
    return true
}

/**
 * The current form `t` at the values that the other current form writes too. A leaf that is a partial isomorphism is
 * the meet of the two there. Any other position keeps its form, and `t` gains no name of the other side.
 * Each term between the result and `t` gives one meet.
 */
const within = (
    t: Term,
    other: Term,
    meetAt: (one: Term, there: Term) => Result<Term>,
): Term => {
    const T = nodeOf(t)
    const O = nodeOf(other)
    const optionsAt = (options: readonly Term[]): Term =>
        termOfTerms(options.filter((one) => !holdsNoValue(one)))
    if (T.kind === 'union')
        return optionsAt(T.options.map((one) => within(one, O, meetAt)))
    if (T.kind === 'object' || T.kind === 'list') {
        if (O.kind === 'union')
            return optionsAt(O.options.map((one) => within(T, one, meetAt)))
        if (O.kind === 'legacy' || O.kind === 'refine')
            return within(T, O.inner, meetAt)
        if (T.kind === 'object' && O.kind === 'object') {
            const fields: Record<string, Field> = {}
            for (const [name, field] of Object.entries(T.body.fields)) {
                const there = own(O.body.fields, name)
                setOwn(
                    fields,
                    name,
                    there === undefined
                        ? field
                        : withDef(field, within(field.def, there.def, meetAt)),
                )
            }
            return { ...T, body: { ...T.body, fields } }
        }
        if (
            T.kind === 'list' &&
            O.kind === 'list' &&
            T.pre.length === O.pre.length &&
            T.suf.length === O.suf.length
        ) {
            const at = (one: Term, there: Term | undefined): Term =>
                there === undefined ? one : within(one, there, meetAt)
            return {
                ...T,
                pre: T.pre.map((one, i) => at(one, O.pre[i])),
                ...(T.spread === undefined
                    ? {}
                    : { spread: at(T.spread, O.spread) }),
                suf: T.suf.map((one, i) => at(one, O.suf[i])),
            }
        }
        return t
    }
    if (!isPartialIso(T)) return t
    const met = meetAt(t, other)
    return failed(met) ? t : met
}

/** Whether the read is the inverse of the write. An older reading and a `fill` each read a row that no write gives. */
const isPartialIso = (root: Term): boolean => {
    const seen = new Set<Term>()
    const walk = (t: Term): boolean => {
        if (seen.has(t)) return true
        seen.add(t)
        return (
            t.kind !== 'legacy' &&
            !(
                t.kind === 'object' &&
                Object.values(t.body.fields).some(
                    (field) => field.mark === 'fill',
                )
            ) &&
            childrenOf(t, 'wire').every(walk)
        )
    }
    return walk(root)
}

/**
 * A declared `opaque` at the rows of `t`: the part that reads the rows of `t` as their raw values. The
 * walk passes the one node `raw` down. A new node at each level would be a new pair at each level, and
 * the meet of a recursive codec would not end.
 */
const rawAt = (t: Term, raw: TermNode<'opaq'>): Term | undefined => {
    if (t.kind === 'object')
        return { kind: 'object', body: { fields: {}, rest: raw } }
    if (t.kind === 'list')
        return { kind: 'list', pre: [], suf: [], spread: raw }
    if (t.kind === 'set') return { kind: 'set', elem: raw }
    return t.kind === 'held' &&
        nodeOf(t.inner).kind !== 'opaq' &&
        readsRaw(t.inner)
        ? t.inner
        : undefined
}

export const refined = (
    r: TermNode<'refine'>,
    inner: () => Result<Term>,
): Result<Term> => {
    const met = inner()
    if (failed(met)) return met
    return holdsNoValue(met) ? bottom : { kind: 'refine', inner: met, q: r.q }
}

const readAs = (t: Term, reading: MeetReading): Term =>
    reading === 'open' ? opened(t) : t

/**
 * An empty factor empties the product, whatever another factor does. A refusal decides only where no
 * factor is empty.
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
 * A position at `never` drops the row, even where another position refuses.
 */
const meetLists = (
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
 * At the `relation` order two fills meet at a fill only where the fill values are one value. Other
 * pairs of fills share no pair at the absent row, so the slot is required. At the `value` order a
 * fill reads as a required slot, so the fill stays.
 */
const meetSlots = (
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
    // The fill stays only where the meet writes the fill value. Otherwise the absent row has no pair
    // in the meet, so the slot is required.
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
 * The names and the open blocks are the factors of one product. A required name that holds no
 * common value empties the meet, and the order of the names decides nothing.
 */
const meetObjects = (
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
            ([name, mine, theirs, declared]) =>
                () =>
                    andThen(meetSlots([mine, theirs], walk), (slot) =>
                        slot === undefined
                            ? undefined
                            : { name, slot, declared },
                    ),
        ),
    )
    if (named === undefined) return bottom
    if (failed(block)) return block
    if (failed(named)) return named
    const fields: Record<string, Field> = {}
    for (const { name, slot, declared } of named) {
        // A closed result drops a name that no side declares and that holds no value. The rule reads
        // the slot, not its term: `undefinable` over `never` keeps the name, because the absent row
        // holds the key with `undefined`.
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
 * Each rule reads the node behind each `ref`. So a thunk changes no meet. The open block states
 * nothing, so the other side is the answer. A declared `opaque` states the raw value of each row.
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
    const states = (t: Term) =>
        t.kind !== 'opaq' || (walk.order === 'pairs' && t !== openBlock)
    if (!states(B)) return first
    if (!states(A)) return second
    // The walk meets a recursive pair again. That pair is a `ref` to its own meet, bound when the walk
    // returns.
    const entered = walk.entered.get(A) ?? new Map<Term, RefSlot>()
    const known = entered.get(B)
    if (known !== undefined) return { kind: 'ref', slot: known }
    const slot: RefSlot = { name: 'meet' }
    walk.entered.set(A, entered.set(B, slot))
    const met = meetFactors(first, second, walk)
    // The pair leaves the path when its walk returns.
    entered.delete(B)
    if (!failed(met)) slot.bound = { [slot.name]: met }
    return met
}

const keysOf = (factor: Term): readonly string[] | undefined => {
    return nodeAs(factor, 'union')?.keys
}

/**
 * The walk distributes a union only where neither factor lies below the other. Otherwise two options
 * of the distribution can meet the other factor at two codecs that overlap, which no union holds.
 */
const meetFactors = (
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
        // A union of one option around a union holds one option that is a union. Only a non-union part meets.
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
    // Several meets form one flat union, built through `union` so that `agrees` runs over the meets.
    const [only] = meets
    if (only === undefined) return bottom
    if (meets.length === 1) return only
    // The index needs one result option for each assignment. A key set holds only where each row (or
    // column) of the grid holds at most one option.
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
    // A dissection reads each option as an object, or as a `ref` that a scope binds. Otherwise the key
    // set is empty.
    const keys = meets.every(indexable)
        ? [...new Set([...(keptFirst ?? []), ...(keptSecond ?? [])])]
        : []
    if (keys.length === 0) return joinOf(meets)
    const keyed: TermNode<'union'> = { kind: 'union', options: meets, keys }
    // A tag behind an unbound `ref` is indexed where a scope binds the `ref`.
    if (unboundRefs(meets).size === 0) {
        const index = dissectionOf(keyed, keys).resolution()
        if (failed(index)) return index
    }
    return keyed
}

export const codecOfMeet = (
    factors: readonly AnyCodec[],
    met: Term,
): AnyCodec =>
    factors.find((one) => termOf(one) === met) ??
    (met === bottom ? never : codecOfTerm(met))

/**
 * A pair that meets at `never` decides over a refusal. The intersection refuses only where each pair
 * refuses.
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
                const met = meetOfTwo(left, right, walkAt(asComposed, 'pairs'))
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
        // Unreachable with no refusal: each pair that does not merge refuses.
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
 * Each factor reads open: a closed object states nothing at an undeclared name. A declared `opaque`
 * is the identity codec, so the meet reads a row only where the other factors read its raw value. A
 * fill that one factor declares becomes a required slot, because the fill and the open slot of the
 * other factor share no absent row.
 *
 * Each order of the factors gives one answer: a pair that holds no common value empties the meet,
 * whatever another pair refuses.
 */
export const meet = <const Fs extends readonly AnyCodec[]>(
    ...factors: Fs & ValidateMeet<Fs>
): MeetOf<Fs> =>
    // The cast is needed. `meetResult` returns `AnyCodec`. `MeetOf<Fs>` is the same fold on the
    // types, which the host cannot prove equal. Without the cast, `tsc` refuses the line.
    orThrow(locatedMeetResult(factors)) as MeetOf<Fs>

/**
 * A factor with a place makes the meet a codec at that place: the meet of the values is the value
 * there, and the root keeps its kind.
 */
type MeetOf<Fs extends readonly AnyCodec[]> = [PlaceIn<Fs>] extends [never]
    ? FoldMeet<Fs>
    : FocusAt<['path', Decoded<FoldMeet<Fs>>, unknown], RootOf<PlaceIn<Fs>>>
type PlaceIn<Fs> = Fs extends readonly [infer H, ...infer T]
    ? HasPlace<H> extends true
        ? H
        : PlaceIn<T>
    : never

/**
 * A located factor makes the meet a restriction at its place: the codec there meets the other
 * factors, and the location keeps its root, its path and its guard. The factor can stand at any
 * position, because the meet commutes. Two located factors refuse: each carries a guard from its own
 * root, and one location holds one list of guards.
 */
export const locatedMeetResult = (
    factors: readonly AnyCodec[],
): Result<AnyCodec> => {
    const places = factors.flatMap((one, at) => (isLocated(one) ? [at] : []))
    const [place, ...more] = places
    if (place === undefined) return meetResult(factors)
    if (more.length > 0) {
        return new CodecError(
            '[meet] two factors are located, and one location holds the guards of one root',
        )
    }
    const others = factors.filter((_, at) => at !== place)
    return restrictResult(factors[place] as AnyCodec, {
        kind: 'meet',
        factors: others.map((one) => termOf(one)),
        meet: (codec) =>
            meetResult(factors.map((one, at) => (at === place ? codec : one))),
    })
}
