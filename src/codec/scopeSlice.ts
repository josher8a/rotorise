import type { ErrorMessage, show } from '../utils'
import type { AnyCodec, Closed, Decoded, Marks, ObjectSlot } from './build'
import { codecOfTerm } from './capabilities'
import { opened } from './clause'
import { termOf } from './denote'
import type { Declares, DerivedUnion, IsUnion } from './derivedItem'
import type { DecodeFrames, Refused, Selection, Wide } from './frontier'
import type {
    DecodeTerm,
    HoldsFree,
    MembersKept,
    NarrowFrames,
    NodeOf,
    Norm,
    OpenT,
    Same,
    SharesValue,
} from './pathModel'
import { never } from './prisms'
import type { FixedElements, LeadingElements, ListCodec } from './products'
import { CodecError, orThrow, setOwn } from './result'
import type { MarkLike, ObjectCodec, UnionCodec, UnionIx } from './scope'
import { dissectionOf } from './scope'
import { callerApart } from './scoped'
import type {
    FocusAt,
    NarrowedBy,
    RootKind,
    RootOf,
    StartOf,
} from './scopePath'
import { headOf, selectResult } from './scopePath'
import type {
    AbsentBelow,
    AllOf,
    EveryFits,
    Fit,
    FitsCodec,
    IsRef,
    JoinParts,
    KeepsFit,
    KeyTuple,
    PatternNodes,
    Piece,
    SlotMarkOf,
    SpecSlice,
} from './separation'
import {
    aligned,
    asWritten,
    below,
    blockOf,
    objectMembersOf,
    summandsOf,
    underMark,
} from './separation'
import type { LiteralOptions } from './sums'
import type {
    Field,
    IndexMark,
    locatedFrom,
    OfParts,
    OptionsMark,
    SlotOf,
    sliceKey,
    Term,
    TermNode,
    TermOf,
    TermsOf,
} from './term'
import {
    absentBelow,
    holdsNoValue,
    joinOf,
    markField,
    nodeAs,
    nodeOf,
    unboundRefs,
} from './term'
import { own } from './value'

/**
 * The slice keeps the `ref`s of an entry, so it is one more entry of that scope, at a key that no
 * `ref` can name.
 */
type UnionSlice<Tm, Ix extends UnionIx, Kept extends readonly unknown[]> = [
    Tm,
] extends [['scope', infer D, unknown]]
    ? UnionCodec<DecodeTerm<SliceTerm<D, Kept>>, Kept, Ix, SliceTerm<D, Kept>>
    : UnionCodec<DerivedUnion<Kept>, Kept, Ix>
type SliceTerm<D, Kept extends readonly unknown[]> = [
    'scope',
    {
        [K in keyof D as K extends typeof sliceKey ? never : K]: D[K]
    } & { [sliceKey]: ['union', TermsOf<Kept>] },
    typeof sliceKey,
]

/** A sum keeps its form: a tagged union slices to a tagged union over the same keys. */
export type Slice<C, P, Keep extends boolean> = C extends OptionsMark<
    infer Options extends readonly unknown[]
> &
    IndexMark<infer Ix extends UnionIx>
    ? UnionSlice<
          TermOf<C>,
          Ix,
          Ix extends 'none'
              ? KeptOptions<Options, P, Keep>
              : KeptMembers<Options, P, Keep>
      >
    : UnionSlice<OfParts, 'none', KeptOptions<LiteralOptions<C>, P, Keep>>

/**
 * The members of a dissection that a selection keeps. The tag table maps each literal to one member
 * whole, so a member is no union of parts: a member that the pattern holds whole goes to the
 * extraction, and every other member goes whole to the exclusion.
 */
export type KeptMembers<
    Options extends readonly unknown[],
    P,
    Keep extends boolean,
> = KeptByFit<Options, P, Keep>

/**
 * An empty slice is `never`, not an empty dissection. `dissect` refuses an empty option list, and a
 * typo produces one, so a rule must not read an empty list as the bottom.
 */
export const slicedDissection = (
    ks: readonly string[],
    kept: readonly Term[],
): Term => {
    if (kept.length === 0) return termOf(never)
    const keyed: TermNode<'union'> = { kind: 'union', options: kept, keys: ks }
    // the index of the slice, on the term: a slice keeps each key, and the members that stay still
    // answer to one assignment each, as `dissect` reads it. A tag behind an unbound `ref` is
    // indexed where a scope binds it
    if (unboundRefs(kept).size === 0)
        orThrow(dissectionOf(keyed, ks).resolution())
    return keyed
}

/**
 * **A pattern**: a codec that says which options to keep. An option fits where every value that it
 * holds lies inside what the pattern holds. An object pattern names the keys that it needs, and the
 * other keys of the option are free.
 *
 * An object with a union at a field is the union of the objects, one for each member. A union
 * pattern is no product of its keys, so the option splits there, and each part fits or not.
 */
type PatternSpecs<P> = P extends unknown
    ? [OptionsOfCodec<P>] extends [never]
        ? FieldSpecList<P>[number]
        : PatternSpecs<OptionsOfCodec<P>[number]>
    : never
type OptionsOfCodec<P> = P extends OptionsMark<
    infer Os extends readonly unknown[]
>
    ? Os
    : never

type FieldSpecList<F> = F extends Declares<infer Sp>
    ? Sp extends readonly unknown[]
        ? Sp
        : [Sp]
    : never

type ObjectOfSpec<S> = S extends Record<string, ObjectSlot>
    ? ObjectCodec<show<S>>
    : never

type MapObjects<Specs extends readonly unknown[]> = {
    [I in keyof Specs]: ObjectOfSpec<Specs[I]>
}
type HasFixed<A, P> = [FixedElements<A>] extends [never]
    ? false
    : [FixedElements<P>] extends [never]
      ? false
      : true

/**
 * `Keep` is `true` for the extraction and `false` for the exclusion. One walk serves both, so the
 * complement cannot drift from the selection. The fit reads the parts of the normal form, so an
 * option whose parts all fit stays whole.
 */
type KeptByFit<
    Options extends readonly unknown[],
    P,
    Keep extends boolean,
> = Options extends readonly [
    infer Head,
    ...infer Rest extends readonly unknown[],
]
    ? [
          ...(KeepsFit<Keep, FitsCodec<Head, P>> extends true ? [Head] : []),
          ...KeptByFit<Rest, P, Keep>,
      ]
    : []

type NestedKey<
    K,
    Keep extends readonly unknown[],
    Rest extends readonly unknown[],
    Orig extends readonly unknown[],
    Opt = never,
> = { key: K; keep: Keep; rest: Rest; orig: Orig; opt: Opt }

type WholeField = { readonly whole: true }

/** Whether a field splits at presence: the pattern refuses the absent row, which the marks decide. */
type SplitsAtPresence<A, P> = AbsentBelow<
    SlotMarkOf<A>,
    SlotMarkOf<P>
> extends 'f'
    ? true
    : false

type SlicePresence<
    S,
    K extends keyof S,
    R extends readonly unknown[],
    PS,
    PK,
    Leaf extends Fit,
    Nested extends readonly unknown[],
    Splits extends boolean,
> = SlotSlice<Marks<S[K]>, PK, Splits> extends infer Out
    ? Out extends { fit: 't' }
        ? SliceKeys<
              S,
              R,
              PS,
              Leaf,
              [...Nested, NestedKey<K, [WholeField], [], [WholeField], S[K]>],
              Splits
          >
        : Out extends { fit: 'f' }
          ? // a slot of objects splits at run time, and no part of it fits: the present part is rejected whole
            [FieldSpecList<Marks<S[K]>>] extends [never]
              ? SliceKeys<S, R, PS, Leaf | 'f', Nested, Splits>
              : SliceKeys<
                    S,
                    R,
                    PS,
                    Leaf,
                    [
                        ...Nested,
                        NestedKey<
                            K,
                            [],
                            FieldSpecList<Marks<S[K]>>,
                            FieldSpecList<Marks<S[K]>>,
                            S[K]
                        >,
                    ],
                    Splits
                >
          : Out extends { fit: infer F extends Fit }
            ? SliceKeys<S, R, PS, Leaf | F, Nested, Splits>
            : Out extends {
                    keep: infer Kp extends readonly unknown[]
                    rest: infer Rs extends readonly unknown[]
                }
              ? SliceKeys<
                    S,
                    R,
                    PS,
                    Leaf,
                    [
                        ...Nested,
                        NestedKey<K, Kp, Rs, FieldSpecList<Marks<S[K]>>, S[K]>,
                    ],
                    Splits
                >
              : never
    : never

/** `'u'` is a partial fit: the summand goes to `keep` and to `rest`. */
type SliceSummands<
    Summands extends readonly unknown[],
    PK extends readonly unknown[],
    Splits extends boolean,
    Keep extends readonly unknown[] = [],
    Rest extends readonly unknown[] = [],
> = Summands extends readonly [
    infer Head,
    ...infer Tail extends readonly unknown[],
]
    ? EveryFits<Head, PK[number]> extends 't'
        ? SliceSummands<Tail, PK, Splits, [...Keep, Head], Rest>
        : EveryFits<Head, PK[number]> extends 'u'
          ? SliceSummands<Tail, PK, Splits, [...Keep, Head], [...Rest, Head]>
          : CoverSummand<Head, PK, Splits> extends {
                  keep: infer K extends readonly unknown[]
                  rest: infer R extends readonly unknown[]
              }
            ? SliceSummands<Tail, PK, Splits, [...Keep, ...K], [...Rest, ...R]>
            : never
    : { keep: Keep; rest: Rest }

/** Members cover in order: each member takes what the earlier members left. */
type CoverSummand<
    Head,
    Members extends readonly unknown[],
    Splits extends boolean,
    Keep extends readonly unknown[] = [],
    Rest extends readonly unknown[] = [Head],
> = Members extends readonly [infer M, ...infer Tail extends readonly unknown[]]
    ? CoverPieces<Rest, M, Splits> extends {
          keep: infer K extends readonly unknown[]
          rest: infer R extends readonly unknown[]
      }
        ? CoverSummand<Head, Tail, Splits, [...Keep, ...K], R>
        : never
    : { keep: Keep; rest: Rest }
type CoverPieces<
    Pieces extends readonly unknown[],
    M,
    Splits extends boolean,
    Keep extends readonly unknown[] = [],
    Rest extends readonly unknown[] = [],
> = Pieces extends readonly [
    infer First,
    ...infer Tail extends readonly unknown[],
]
    ? SliceSpecOf<First, M, Splits> extends {
          keep: infer K extends readonly unknown[]
          rest: infer R extends readonly unknown[]
      }
        ? CoverPieces<Tail, M, Splits, [...Keep, ...K], [...Rest, ...R]>
        : never
    : { keep: Keep; rest: Rest }

type SliceKeys<
    S,
    Keys extends readonly unknown[],
    PS,
    Leaf extends Fit,
    Nested extends readonly unknown[],
    Splits extends boolean,
> = Keys extends readonly [infer K, ...infer R extends readonly unknown[]]
    ? K extends keyof PS
        ? K extends keyof S
            ? SplitsAtPresence<S[K], PS[K]> extends true
                ? Splits extends true
                    ? SlicePresence<S, K, R, PS, PS[K], Leaf, Nested, Splits>
                    : // a dissection splits no field at presence, so the member does not fit whole
                      SliceKeys<S, R, PS, Leaf | 'f', Nested, Splits>
                : FitsCodec<S[K], PS[K]> extends 't'
                  ? SliceKeys<S, R, PS, Leaf, Nested, Splits>
                  : // the run time splits a declared mark other than `req` at presence alone
                    SlotOf<S[K]>[0] extends 'fill' | 'optional' | 'undefinable'
                    ? SliceKeys<S, R, PS, Leaf | 'f', Nested, Splits>
                    : HasFixed<S[K], PS[K]> extends true
                      ? FixedElements<S[K]>['length'] extends FixedElements<
                            PS[K]
                        >['length']
                          ? SlicePositions<
                                S,
                                R,
                                PS,
                                K,
                                FixedElements<S[K]>,
                                FixedElements<PS[K]>,
                                Leaf,
                                Nested,
                                Splits
                            >
                          : SliceKeys<S, R, PS, Leaf | 'f', Nested, Splits>
                      : [FieldSpecList<S[K]>] extends [never]
                        ? SliceKeys<
                              S,
                              R,
                              PS,
                              Leaf | LeafFit<S[K], PS[K]>,
                              Nested,
                              Splits
                          >
                        : [FieldSpecList<Marks<PS[K]>>] extends [never]
                          ? SliceKeys<
                                S,
                                R,
                                PS,
                                Leaf | FitsCodec<S[K], PS[K]>,
                                Nested,
                                Splits
                            >
                          : SliceSummands<
                                  FieldSpecList<S[K]>,
                                  FieldSpecList<Marks<PS[K]>>,
                                  Splits
                              > extends {
                                  keep: infer Kp extends readonly unknown[]
                                  rest: infer Rs extends readonly unknown[]
                              }
                            ? SliceKeys<
                                  S,
                                  R,
                                  PS,
                                  Leaf,
                                  [
                                      ...Nested,
                                      NestedKey<K, Kp, Rs, FieldSpecList<S[K]>>,
                                  ],
                                  Splits
                              >
                            : never
            : AbsentBelow<'optional', SlotMarkOf<PS[K]>> extends 't'
              ? SliceKeys<S, R, PS, Leaf, Nested, Splits>
              : SliceKeys<S, R, PS, Leaf | 'f', Nested, Splits>
        : SliceKeys<S, R, PS, Leaf, Nested, Splits>
    : { leaf: AllOf<Leaf>; nested: Nested }

/** A position that the pattern does not hold whole is one more split slot, keyed `[K, index]`. */
type SlicePositions<
    S,
    R extends readonly unknown[],
    PS,
    K,
    AE extends readonly unknown[],
    PE extends readonly unknown[],
    Leaf extends Fit,
    Nested extends readonly unknown[],
    Splits extends boolean,
    I extends readonly unknown[] = [],
> = I['length'] extends AE['length']
    ? SliceKeys<S, R, PS, Leaf, Nested, Splits>
    : SlotSlice<AE[I['length']], PE[I['length']], Splits> extends infer Out
      ? Out extends {
            keep: infer Kp extends readonly unknown[]
            rest: infer Rs extends readonly unknown[]
        }
          ? SlicePositions<
                S,
                R,
                PS,
                K,
                AE,
                PE,
                Leaf,
                [
                    ...Nested,
                    NestedKey<
                        [K, I['length']],
                        Kp,
                        Rs,
                        FieldSpecList<AE[I['length']]>
                    >,
                ],
                Splits,
                [...I, 0]
            >
          : Out extends { fit: infer F extends Fit }
            ? SlicePositions<
                  S,
                  R,
                  PS,
                  K,
                  AE,
                  PE,
                  Leaf | F,
                  Nested,
                  Splits,
                  [...I, 0]
              >
            : never
      : never
type SlotSlice<A, P, Splits extends boolean> = FitsCodec<A, P> extends 't'
    ? { fit: 't' }
    : [FieldSpecList<A>] extends [never]
      ? { fit: LeafFit<A, P> }
      : [FieldSpecList<Marks<P>>] extends [never]
        ? { fit: FitsCodec<A, P> }
        : SliceSummands<FieldSpecList<A>, FieldSpecList<Marks<P>>, Splits>
/**
 * The fit of a slot that carries no spec. The run time splits a slot whose summands are all objects,
 * through each `ref`, and an object summand of the pattern keeps a part. The type reads no summand
 * where no spec lists it. Such a slot may hold a part that fits, so its fit is `'u'` where the type
 * answers `'f'`, and both slices keep the option.
 */
type LeafFit<A, P> = FitsCodec<A, P> extends 'f'
    ? [PatternNodes<[TermOf<Marks<A>>], []>] extends [['object', ...unknown[]]]
        ? [
              Extract<
                  PatternNodes<[TermOf<Marks<P>>], []>,
                  ['object', ...unknown[]]
              >,
          ] extends [never]
            ? 'f'
            : 'u'
        : 'f'
    : FitsCodec<A, P>

type ReplacePosition<
    Slot,
    I,
    Head extends Replacement,
> = FixedElements<Slot> extends infer Es extends readonly unknown[]
    ? ListCodec<{
          [J in keyof Es]: J extends `${I & number}`
              ? FieldOf<Head['list'], Head['orig'], Es[J]>
              : Es[J]
      }>
    : Slot

type Replacement = {
    key: unknown
    list: readonly unknown[]
    orig: readonly unknown[]
    opt: unknown
    of: 'keep' | 'rest'
}

/**
 * The field that holds the kept or the rejected part of a field that may be absent. The kept part
 * is present, so the key is required. The rejected part keeps the mark, and holds `never` where
 * the pattern rejects no present value.
 */
type PresenceField<Head extends Replacement> = (
    Head['list'] extends readonly []
        ? typeof never
        : FieldOf<Head['list'], Head['orig'], Marks<Head['opt']>>
) extends infer C extends AnyCodec
    ? Head['of'] extends 'keep'
        ? C
        : MarkLike<Head['opt'], C>
    : never

export type FieldOf<
    L extends readonly unknown[],
    Orig extends readonly unknown[],
    Slot,
> = true extends Same<L, Orig>
    ? Slot
    : L extends readonly [infer One]
      ? ObjectOfSpec<One>
      : UnionCodec<DerivedUnion<MapObjects<L>>, MapObjects<L>>
type ReplaceAll<S, Rs extends readonly unknown[]> = Rs extends readonly [
    infer Head extends Replacement,
    ...infer Tail extends readonly unknown[],
]
    ? ReplaceAll<
          Head['key'] extends readonly [infer K, infer I]
              ? {
                    [P in keyof S]: P extends K
                        ? ReplacePosition<S[P], I, Head>
                        : S[P]
                }
              : {
                    [P in keyof S]: P extends Head['key']
                        ? [Head['opt']] extends [never]
                            ? FieldOf<Head['list'], Head['orig'], S[P]>
                            : PresenceField<Head>
                        : S[P]
                },
          Tail
      >
    : S
type Lists<Nested extends readonly unknown[], Of extends 'keep' | 'rest'> = {
    [I in keyof Nested]: Nested[I] extends {
        key: infer K
        keep: infer Kp
        rest: infer Rs
        orig: infer O
        opt: infer Opt
    }
        ? {
              key: K
              list: Of extends 'keep' ? Kp : Rs
              orig: O
              opt: Opt
              of: Of
          }
        : never
}
type NonEmptyAll<Ls extends readonly unknown[]> = Ls extends readonly [
    infer H extends { list: readonly unknown[] },
    ...infer T extends readonly unknown[],
]
    ? H['list'] extends readonly []
        ? false
        : NonEmptyAll<T>
    : true

type SliceInfo = { leaf: Fit; nested: readonly unknown[] }

type KeptSpecs<S, Info extends SliceInfo> = Info['leaf'] extends 'f'
    ? []
    : Info['nested'] extends readonly []
      ? [S]
      : NonEmptyAll<Lists<Info['nested'], 'keep'>> extends true
        ? [ReplaceAll<S, Lists<Info['nested'], 'keep'>>]
        : []

/** The complement of a product is no product, so the rejected specs form a cover: one for each split key. */
type RestSpecs<S, Info extends SliceInfo> = Info['leaf'] extends 'f' | 'u'
    ? [S]
    : RestAt<S, Info['nested'], []>
type RestAt<
    S,
    Nested extends readonly unknown[],
    Before extends readonly unknown[],
> = Nested extends readonly [
    infer N extends {
        key: unknown
        keep: readonly unknown[]
        rest: readonly unknown[]
        orig: readonly unknown[]
        opt: unknown
    },
    ...infer Tail extends readonly unknown[],
]
    ? [
          // With `opt` set, the absent part is rejected whatever the present part holds.
          ...(N['rest'] extends readonly []
              ? [N['opt']] extends [never]
                  ? []
                  : RestOf<S, Before, N>
              : RestOf<S, Before, N>),
          ...RestAt<S, Tail, [...Before, N]>,
      ]
    : []
type RestOf<
    S,
    Before extends readonly unknown[],
    N extends {
        key: unknown
        rest: readonly unknown[]
        orig: readonly unknown[]
        opt: unknown
    },
> = NonEmptyAll<Lists<Before, 'keep'>> extends true
    ? [
          ReplaceAll<
              S,
              [
                  ...Lists<Before, 'keep'>,
                  {
                      key: N['key']
                      list: N['rest']
                      orig: N['orig']
                      opt: N['opt']
                      of: 'rest'
                  },
              ]
          >,
      ]
    : []

type SliceSpecOf<S, PS, Splits extends boolean> = SliceKeys<
    S,
    KeyTuple<keyof PS>,
    PS,
    't',
    [],
    Splits
> extends infer Info extends SliceInfo
    ? { keep: KeptSpecs<S, Info>; rest: RestSpecs<S, Info> }
    : never

/**
 * `Keep` is `true` for the extraction and `false` for the exclusion. The slice goes into the field, so
 * an option stays one option with a narrower union. The exclusion keeps one option for each split key,
 * because the complement of a product is no product. A union pattern with a member that is no object
 * keeps the split, and so does a pattern that holds no object.
 */
export type KeptOptions<
    Options extends readonly unknown[],
    P,
    Keep extends boolean = true,
> = [OptionsOfCodec<P>] extends [never]
    ? [FieldSpecList<P>] extends [never]
        ? KeptByFit<Options, P, Keep>
        : KeptCompact<Options, P, Keep>
    : ObjectMembers<OptionsOfCodec<P>> extends infer Os extends
            readonly unknown[]
      ? Os extends readonly []
          ? KeptByFit<Options, P, Keep>
          : KeptWhole<Options, P, Os, Keep>
      : never
/** A member that is no object holds no part of an object option, so the cover reads the object members only. */
type ObjectMembers<Ms extends readonly unknown[]> = Ms extends readonly [
    infer M,
    ...infer Rest extends readonly unknown[],
]
    ? [
          ...([OptionsOfCodec<M>] extends [never]
              ? M extends Declares<infer Sp>
                  ? Sp extends readonly unknown[]
                      ? []
                      : [M]
                  : []
              : ObjectMembers<OptionsOfCodec<M>>),
          ...ObjectMembers<Rest>,
      ]
    : []
/**
 * An option against a union pattern of objects. Past the bound of `FitsCodec` the fit is unknown, so
 * the option stays on both sides. Otherwise each member covers what the earlier members left.
 */
type KeptWhole<
    Options extends readonly unknown[],
    P,
    Members extends readonly unknown[],
    Keep extends boolean,
> = Options extends readonly [
    infer Head,
    ...infer Rest extends readonly unknown[],
]
    ? [
          ...(FitsCodec<Head, P> extends 't'
              ? Keep extends true
                  ? [Head]
                  : []
              : OverCap<Head, P> extends true
                ? KeptByFit<[Head], P, Keep>
                : KeptFold<[Head], Members, Keep>),
          ...KeptWhole<Rest, P, Members, Keep>,
      ]
    : []
/** Whether the parts of the option, split at the members of the union pattern, give `'over'` in `JoinParts`. */
type OverCap<A, P> = [
    Norm<TermOf<Marks<A>>, []>,
    Norm<OpenT<TermOf<Marks<P>>>, []>,
] extends [
    [infer NA, unknown],
    [['union', infer Ps extends unknown[]], infer EP],
]
    ? JoinParts<NA, PatternNodes<Ps, EP>, EP> extends 'over'
        ? true
        : false
    : false
/** Each member takes its kept options. The next member sees what the earlier member left. */
type KeptFold<
    Options extends readonly unknown[],
    Members extends readonly unknown[],
    Keep extends boolean,
> = Members extends readonly [infer M, ...infer Rest extends readonly unknown[]]
    ? Keep extends true
        ? [
              ...KeptCompact<Options, M, true>,
              ...KeptFold<KeptCompact<Options, M, false>, Rest, true>,
          ]
        : KeptFold<KeptCompact<Options, M, false>, Rest, false>
    : Keep extends true
      ? []
      : Options
type KeptCompact<
    Options extends readonly unknown[],
    P,
    Keep extends boolean,
> = Options extends readonly [
    infer Head,
    ...infer Rest extends readonly unknown[],
]
    ? [
          ...(Head extends Declares<infer Sp>
              ? Sp extends readonly unknown[]
                  ? KeepsFit<Keep, FitsCodec<Head, P>> extends true
                      ? [Head]
                      : []
                  : FitsCodec<Head, P> extends 't'
                    ? Keep extends true
                        ? [Head]
                        : []
                    : SliceSpecOf<
                            Sp,
                            PatternSpecs<P>,
                            true
                        > extends infer Sl extends {
                            keep: readonly unknown[]
                            rest: readonly unknown[]
                        }
                      ? SameSpecOrObject<
                            Keep extends true ? Sl['keep'] : Sl['rest'],
                            Sp,
                            Head
                        >
                      : []
              : KeepsFit<Keep, FitsCodec<Head, P>> extends true
                ? [Head]
                : []),
          ...KeptCompact<Rest, P, Keep>,
      ]
    : []
type SameSpecOrObject<Specs extends readonly unknown[], Sp, Head> = {
    [I in keyof Specs]: [Specs[I]] extends [Sp]
        ? [Sp] extends [Specs[I]]
            ? Head
            : ObjectOfSpec<Specs[I]>
        : ObjectOfSpec<Specs[I]>
}

/** A refinement at any depth of a pattern is refused: no function decides whether a member lies inside a predicate. */
type BadPatternKey<
    PSpec,
    Seen extends readonly unknown[] = [],
> = PSpec extends unknown
    ? {
          [K in keyof PSpec]: RefinedSlot<PSpec[K], Seen> extends true
              ? K
              : never
      }[keyof PSpec]
    : never
/** `Seen` holds the terms that the walk entered, so a walk through a recursive `ref` ends. */
type RefinedSlot<PC, Seen extends readonly unknown[] = []> = NodeOf<
    TermOf<PC>
> extends ['refine', ...unknown[]]
    ? true
    : IsRef<TermOf<PC>> extends true
      ? [TermOf<PC>] extends [Seen[number]]
          ? false
          : RefinedBelow<PC, [TermOf<PC>, ...Seen]>
      : RefinedBelow<PC, Seen>
type RefinedBelow<PC, Seen extends readonly unknown[]> = [
    LeadingElements<PC>,
] extends [never]
    ? [PatternSpecs<PC>] extends [never]
        ? false
        : [BadPatternKey<PatternSpecs<PC>, Seen>] extends [never]
          ? false
          : true
    : true extends RefinedAmong<LeadingElements<PC>[number], Seen>
      ? true
      : false
type RefinedAmong<
    Slots,
    Seen extends readonly unknown[],
> = Slots extends unknown ? RefinedSlot<Slots, Seen> : never

/** Rejects a pattern that holds a part no meet reads, at the call rather than on the result. */
type ValidatePattern<P> = [BadPatternKey<PatternSpecs<P>>] extends [never]
    ? unknown
    : ErrorMessage<`[extract] the pattern at '${BadPatternKey<PatternSpecs<P>> & string}' holds a refinement, and the host cannot decide whether a member lies inside a predicate`>

/**
 * Rejects a pattern that changes a member on the side that the call keeps, as the run time rejects it.
 * A dissection keeps its members whole, so the check refuses each change there. Another union refuses
 * a change only where the member has an open key entry. A located codec slices each codec at its place
 * alone, so the check reads each member of the place, and `whole` marks a member of a dissection. A
 * place with no members holds no term, as a codec typed by hand, and the check reads nothing there.
 */
type ValidateSplit<C, P, Keep extends boolean> = HasPlace<C> extends true
    ? PlaceRefusal<PlaceRefused<MembersAt<StartOf<C>>, P, Keep>, Keep>
    : C extends OptionsMark<infer Options extends readonly unknown[]> &
            IndexMark<infer Ix extends UnionIx>
      ? Ix extends 'none'
          ? SplitRefusal<Options, P, Keep, true>
          : SplitRefusal<Options, P, Keep, false>
      : SplitRefusal<LiteralOptions<C>, P, Keep, true>
type SplitRefusal<
    Options extends readonly unknown[],
    P,
    Keep extends boolean,
    Splits extends boolean,
> = true extends ChangesRefused<Options, P, Keep, Splits>
    ? ErrorMessage<SplitText<Keep, Splits>>
    : unknown
type SplitText<
    Keep extends boolean,
    Splits extends boolean,
> = `[${Keep extends true ? 'extract' : 'exclude'}] ${Splits extends true
    ? 'a member has an open key entry, and a pattern splits declared names only'
    : 'a dissection keeps its members whole, and this pattern changes a member at a field that holds a union of objects. Slice the field first, or take the pattern from a union'}`
/** The members of a place, in the two forms of a place. A later selection gives the `path` form. */
type MembersAt<H> = H extends ['term', unknown, unknown, infer F, unknown]
    ? F
    : H extends ['path', unknown, infer F]
      ? F
      : unknown
/** The split flag of each member of a place that the run time refuses: `false` for a dissection. */
type PlaceRefused<F, P, Keep extends boolean> = F extends {
    readonly spec: infer S extends Record<string, ObjectSlot>
    readonly rest: infer R extends AnyCodec | undefined
}
    ? F extends { readonly whole: true }
        ? ChangesRefused<[ObjectCodec<S, R>], P, Keep, false> extends true
            ? false
            : never
        : ChangesRefused<[ObjectCodec<S, R>], P, Keep, true> extends true
          ? true
          : never
    : never
/** The run time throws at the first member that it refuses, and the dissection text names the rule. */
type PlaceRefusal<Refused, Keep extends boolean> = [Refused] extends [never]
    ? unknown
    : ErrorMessage<SplitText<Keep, false extends Refused ? false : true>>
/**
 * A member opens the check where the pattern does not hold the member whole. Where the union splits,
 * the member also needs an open key entry.
 */
type ChangesRefused<
    Options extends readonly unknown[],
    P,
    Keep extends boolean,
    Splits extends boolean,
> = Options extends readonly [
    infer Head,
    ...infer Rest extends readonly unknown[],
]
    ? Head extends Declares<infer Sp> & { readonly rest: infer R }
        ? [Splits, R] extends [true, undefined]
            ? ChangesRefused<Rest, P, Keep, Splits>
            : Sp extends readonly unknown[]
              ? ChangesRefused<Rest, P, Keep, Splits>
              : FitsCodec<Head, P> extends 'f'
                ? ChangesMember<Sp, PatternList<P>, Keep, Splits> extends true
                    ? true
                    : ChangesRefused<Rest, P, Keep, Splits>
                : ChangesRefused<Rest, P, Keep, Splits>
        : ChangesRefused<Rest, P, Keep, Splits>
    : false
/**
 * Whether the run time refuses the member `S` on the side `Keep`. The objects of the pattern cover in
 * turn, as `coverOf` does, and the run time refuses each part on that side that is no longer the
 * member. A part is a spec and a flag that says whether the part changed. A part of a changed part is
 * changed too. An undecided fit answers `false`, so the check is never wider than the run time.
 * `Splits` is the `splits` argument of the run time: `false` for a dissection, which splits no field
 * at presence.
 */
type ChangesMember<
    S,
    Members extends readonly unknown[],
    Keep extends boolean,
    Splits extends boolean,
    Parts extends readonly unknown[] = [[S, false]],
> = Members extends readonly [infer M, ...infer Tail extends readonly unknown[]]
    ? CoverParts<Parts, M, Keep, Splits, []> extends infer Out
        ? Out extends readonly unknown[]
            ? ChangesMember<S, Tail, Keep, Splits, Out>
            : Out
        : never
    : Keep extends true
      ? false
      : true extends ChangedOf<Parts[number]>
        ? true
        : false
type ChangedOf<Part> = Part extends readonly [unknown, infer C] ? C : never
/** The objects of a pattern in order. The run time covers with each object member, and skips the rest. */
type PatternList<P> = [OptionsOfCodec<P>] extends [never]
    ? [FieldSpecList<P>] extends [never]
        ? []
        : FieldSpecList<P>
    : PatternLists<OptionsOfCodec<P>>
type PatternLists<Os extends readonly unknown[]> = Os extends readonly [
    infer O,
    ...infer Rest extends readonly unknown[],
]
    ? [...PatternList<O>, ...PatternLists<Rest>]
    : []
/**
 * One object of the pattern slices each rejected part. The answer is `true` for a refusal, `false`
 * for an undecided fit, or the parts that stay rejected.
 */
type CoverParts<
    Parts extends readonly unknown[],
    M,
    Keep extends boolean,
    Splits extends boolean,
    Acc extends readonly unknown[],
> = Parts extends readonly [
    infer Part extends readonly [unknown, boolean],
    ...infer Tail extends readonly unknown[],
]
    ? SliceKeys<
          Part[0],
          KeyTuple<keyof M>,
          M,
          't',
          [],
          Splits
      > extends infer Info extends SliceInfo
        ? Info['leaf'] extends 'f'
            ? CoverParts<Tail, M, Keep, Splits, [...Acc, Part]>
            : Info['leaf'] extends 't'
              ? [
                    Keep,
                    NonEmptyAll<Lists<Info['nested'], 'keep'>>,
                    Part[1] extends true
                        ? true
                        : SomeChanged<Info['nested'], 'keep'>,
                ] extends [true, true, true]
                  ? true
                  : CoverParts<
                        Tail,
                        M,
                        Keep,
                        Splits,
                        [...Acc, ...RestParts<Part[0], Info['nested'], Part[1]>]
                    >
              : false
        : never
    : Acc
/**
 * The rejected parts of a part, each with its flag. Each split field gives one rejected part, with the
 * fields before it kept. The walk stops at an empty kept list, which leaves no part for a later field.
 */
type RestParts<
    S,
    Nested extends readonly unknown[],
    Changed extends boolean,
    Before extends readonly unknown[] = [],
> = Nested extends readonly [
    infer N extends {
        key: unknown
        rest: readonly unknown[]
        orig: readonly unknown[]
        opt: unknown
    },
    ...infer Tail extends readonly unknown[],
]
    ? [N['rest'], N['opt']] extends [readonly [], never]
        ? RestParts<S, Tail, Changed, [...Before, N]>
        : NonEmptyAll<Lists<Before, 'keep'>> extends true
          ? [
                ...([
                    Changed,
                    SomeChanged<Before, 'keep'>,
                    SomeChanged<[N], 'rest'>,
                ] extends [false, false, false]
                    ? [[S, false]]
                    : [[RestOf<S, Before, N>[0], true]]),
                ...RestParts<S, Tail, Changed, [...Before, N]>,
            ]
          : []
    : []
type SomeChanged<
    Nested extends readonly unknown[],
    Of extends 'keep' | 'rest',
> = Nested extends readonly [
    infer N extends { opt: unknown; orig: readonly unknown[] } & Record<
        Of,
        readonly unknown[]
    >,
    ...infer Tail extends readonly unknown[],
]
    ? [N['opt']] extends [never]
        ? true extends Same<N[Of], N['orig']>
            ? SomeChanged<Tail, Of>
            : true
        : true
    : false

/** A pattern that no member fits is an answer: the extraction keeps nothing, and the exclusion keeps all. */
const patternRefusal = (
    pattern: Term,
    seen: Set<Term> = new Set(),
): string | undefined => {
    // A walk through a recursive `ref` ends where it meets the node again. The check also prunes a
    // revisit through two refs to one node. The result is the same without it.
    const node = nodeOf(pattern)
    if (seen.has(node)) return undefined
    seen.add(node)
    for (const wanted of objectMembersOf(pattern)) {
        for (const [name, field] of Object.entries(wanted.body.fields)) {
            const why = slotRefusal(name, field.def, seen)
            if (why) return why
        }
    }
    return undefined
}

export const slotRefusal = (
    name: string,
    there: Term,
    seen: Set<Term>,
): string | undefined => {
    const node = nodeOf(there)
    if (node.kind === 'refine') {
        return `the pattern at '${name}' holds a refinement, and the host cannot decide whether a member lies inside a predicate. Pin the key to a literal, or slice the field first`
    }
    if (node.kind !== 'list') return patternRefusal(there, seen)
    for (const position of node.pre) {
        const why = slotRefusal(name, position, seen)
        if (why) return why
    }
    return undefined
}

/** Each member splits the parts that the earlier members left, so the kept parts do not overlap. */
const coverOf = (
    here: Piece,
    members: readonly Term[],
    splits: boolean,
): SpecSlice => {
    const keep: Piece[] = []
    let rest: readonly Piece[] = [here]
    for (const member of members) {
        if (member.kind !== 'object') continue
        rest = rest.flatMap((piece) => {
            const inner = sliceSpec(piece, member, splits)
            keep.push(...inner.keep)
            return inner.rest
        })
    }
    return { keep, rest }
}

/**
 * The part of an object that a pattern keeps, and the part that it rejects. The slice goes into the
 * field, so the kept set is a product over the keys. The rejected part is the cover of that product:
 * one object for each split key, with the keys before it kept and the keys after it as declared.
 *
 * An object with an open key entry is refused where a field changes, because the type of a part holds
 * the declared names only, and the type cannot state the refusal.
 *
 * `splits` is `true` where the caller can replace an option by parts. It is `false` for a
 * dissection: the tag table maps each literal to one member whole, and a part is a member that
 * changed, which the table cannot key. The dissection keeps its old answer: a member that does not fit
 * whole stays out of the extraction, and the exclusion keeps the member whole.
 */
const sliceSpec = (
    piece: Piece,
    wantedObject: TermNode<'object'>,
    splits: boolean,
): SpecSlice => {
    let leafFits = true
    type Entry = {
        name: string
        at: number | undefined
        keep: Piece[]
        rest: Piece[]
        original: Piece[]
        /**
         * The declared field, where the field may be absent and the pattern requires the key. The
         * kept part holds the present part, and the rejected part holds the absent part.
         */
        presence?: Field
    }
    const nested: Entry[] = []
    const whole: Piece = { fields: {} }
    /** Returns `'leaf'` where the slot holds no union of objects. */
    const sliceSlot = (
        mine: Term,
        wanted: Term,
    ): Omit<Entry, 'name' | 'at'> | 'leaf' => {
        const summands = summandsOf(mine)
        const members = summandsOf(wanted)
        const objects = summands.filter(
            (one): one is TermNode<'object'> => one.kind === 'object',
        )
        if (
            summands.length === 0 ||
            members.length === 0 ||
            objects.length < summands.length
        ) {
            return 'leaf'
        }
        const keep: Piece[] = []
        const rest: Piece[] = []
        const original: Piece[] = []
        for (const summand of objects) {
            const here = summand.body
            original.push(here)
            if (below(summand, wanted, 'value')) keep.push(here)
            else {
                const inner = coverOf(here, members, splits)
                keep.push(...inner.keep)
                rest.push(...inner.rest)
            }
        }
        return { keep, rest, original }
    }
    if (
        !below(
            blockOf(piece, 'written'),
            blockOf(wantedObject.body, 'written'),
            'value',
        )
    )
        leafFits = false
    for (const [name, mine, wanted, [ours, theirs]] of aligned(
        piece,
        wantedObject.body,
        asWritten,
    )) {
        // a name that one side holds at its open block splits nowhere: it fits whole or not
        if (!(ours && theirs)) {
            if (
                !absentBelow(mine, wanted, 'value') ||
                !below(mine.def, wanted.def, 'value')
            ) {
                leafFits = false
            }
            continue
        }
        // a slot whose absent row the pattern refuses splits into a present part and an absent
        // part, where the absent part has a codec: `optional` or `undefinable` at `never`. At the
        // `value` order a `fill` slot is required, so the pattern refuses no absent row
        if (!absentBelow(mine, wanted, 'value')) {
            const declared = own(piece.fields, name)
            if (!splits || declared === undefined || declared.mark === 'req') {
                leafFits = false
                continue
            }
            if (below(mine.def, wanted.def, 'value')) {
                nested.push({
                    name,
                    at: undefined,
                    keep: holdsNoValue(mine.def) ? [] : [whole],
                    rest: holdsNoValue(mine.def) ? [whole] : [],
                    original: [whole],
                    presence: declared,
                })
                continue
            }
            const one = sliceSlot(mine.def, wanted.def)
            if (one === 'leaf') {
                leafFits = false
                continue
            }
            nested.push({
                name,
                at: undefined,
                ...one,
                presence: declared,
            })
            continue
        }
        if (below(mine.def, wanted.def, 'value')) continue
        const slot = own(piece.fields, name)
        if (slot === undefined || slot.mark !== 'req') {
            leafFits = false
            continue
        }
        /** A list with a spread has no fixed positions: its length is free, so no finite product of slots states it. */
        const mineList = nodeOf(mine.def)
        const wantedList = nodeOf(wanted.def)
        if (mineList.kind === 'list' && wantedList.kind === 'list') {
            if (
                mineList.spread !== undefined ||
                wantedList.spread !== undefined ||
                mineList.suf.length > 0 ||
                wantedList.suf.length > 0 ||
                mineList.pre.length !== wantedList.pre.length
            ) {
                leafFits = false
                continue
            }
            for (const [at, position] of mineList.pre.entries()) {
                const there = wantedList.pre[at]
                if (there === undefined || below(position, there, 'value'))
                    continue
                const one = sliceSlot(position, there)
                if (one === 'leaf') {
                    leafFits = false
                    continue
                }
                nested.push({ name, at, ...one })
            }
            continue
        }
        const one = sliceSlot(mine.def, wanted.def)
        if (one === 'leaf') {
            leafFits = false
            continue
        }
        nested.push({ name, at: undefined, ...one })
    }
    if (!leafFits) return { keep: [], rest: [piece] }
    const rebuild = (replaced: ReadonlyMap<Entry, readonly Piece[]>): Piece => {
        const fields: Record<string, Field> = { ...piece.fields }
        const positions = new Map<string, Map<number, Term>>()
        let changed = false
        for (const [entry, list] of replaced) {
            const same =
                list.length === entry.original.length &&
                list.every((one, at) => one === entry.original[at])
            const { name, presence } = entry
            if (same && presence === undefined) continue
            changed = true
            if (presence !== undefined && same) {
                setOwn(
                    fields,
                    name,
                    list === entry.keep
                        ? markField('req', presence.def)
                        : underMark(presence.mark, presence.def),
                )
                continue
            }
            if (list.some((one) => one.rest !== undefined)) {
                throw new CodecError(
                    `'${name}' holds an object with an open key entry, and a pattern splits declared names only`,
                )
            }
            const objects = list.map(
                (one): Term => ({ kind: 'object', body: one }),
            )
            const part: Term =
                objects.length === 1 && objects[0] !== undefined
                    ? objects[0]
                    : joinOf(objects)
            if (entry.at === undefined) {
                setOwn(
                    fields,
                    name,
                    presence === undefined || list === entry.keep
                        ? markField('req', part)
                        : underMark(presence.mark, part),
                )
                continue
            }
            const at = positions.get(name) ?? new Map<number, Term>()
            at.set(entry.at, part)
            positions.set(name, at)
        }
        for (const [name, at] of positions) {
            const held = own(piece.fields, name)
            const declared = held === undefined ? undefined : nodeOf(held.def)
            if (declared?.kind !== 'list') {
                throw new Error(
                    `'${name}' was split by position and holds no list`,
                )
            }
            setOwn(
                fields,
                name,
                markField('req', {
                    kind: 'list',
                    pre: declared.pre.map((one, i) => at.get(i) ?? one),
                    suf: [],
                }),
            )
        }
        if (!changed) return piece
        return piece.rest === undefined
            ? { fields }
            : { fields, rest: piece.rest }
    }
    const keepAll = new Map(nested.map((one) => [one, one.keep] as const))
    // The kept part needs a kept part at every split field.
    const keep = nested.every((one) => one.keep.length > 0)
        ? [rebuild(keepAll)]
        : []
    const rest: Piece[] = []
    for (const [at, one] of nested.entries()) {
        // the absent part of a field that may be absent is rejected whatever the present part holds
        if (one.rest.length === 0 && one.presence === undefined) continue
        const before = nested.slice(0, at)
        // An earlier empty `keep` leaves no part for a later rest, so the walk stops.
        if (before.some((other) => other.keep.length === 0)) break
        const replaced = new Map<Entry, readonly Piece[]>()
        for (const other of before) replaced.set(other, other.keep)
        replaced.set(one, one.rest)
        rest.push(rebuild(replaced))
    }
    return { keep, rest }
}

/**
 * The options that fit a pattern. An option that fits whole stays whole. An option that an object
 * pattern slices keeps its place, and holds a narrower union at the fields that the pattern names.
 *
 * `splits` is `false` for a dissection, whose table is keyed by the literals of its members. A member
 * that changes has no key there, so a pattern that changes a member is refused, and the caller slices
 * the field first.
 */
export const picked = (
    options: readonly Term[],
    pattern: unknown,
    keep: boolean,
    splits: boolean,
): readonly Term[] => {
    const written = termOf(pattern as AnyCodec)
    const why = patternRefusal(written)
    if (why) throw new CodecError(why)
    const wanted = opened(written)
    return options.flatMap((term) => {
        if (below(term, wanted, 'value')) return keep ? [term] : []
        const node = nodeAs(term, 'object')
        if (node === undefined) return keep ? [] : [term]
        const sliced = coverOf(node.body, summandsOf(wanted), splits)
        return (keep ? sliced.keep : sliced.rest).map((one) => {
            if (one === node.body) return term
            if (!splits) {
                throw new CodecError(
                    'a dissection keeps its members whole, and this pattern changes a member at a field that holds a union of objects. Slice the field first, or take the pattern from a union',
                )
            }
            if (node.body.rest !== undefined) {
                throw new CodecError(
                    'a member has an open key entry, and a pattern splits declared names only',
                )
            }
            return { kind: 'object', body: one } satisfies Term
        })
    })
}

/** The options of a union that a selection keeps. A dissection keeps its members whole. */
type Pick = (options: readonly Term[], splits: boolean) => readonly Term[]

/**
 * The result is `unknown`: the selections cast it once, to the type of the call. A typed helper over
 * `sliced` fails with TS2375, because the `Slice` of its own arguments differs from the `Slice` of
 * the call. A dissection keeps every key, because each member still writes its tag.
 */
export const sliced = (codec: AnyCodec, pick: Pick): unknown => {
    const t = headOf(codec)
    // a slice of `never` keeps nothing, and leaves nothing to exclude
    if (t.kind === 'never') return codec
    const whole: TermNode<'union'> =
        t.kind === 'union' ? t : { kind: 'union', options: [t] }
    const ks = whole.keys
    return codecOfTerm(
        ks
            ? slicedDissection(ks, pick(whole.options, false))
            : joinOf(pick(whole.options, true)),
    )
}

/** Whether a codec carries a place that `at`, `narrow`, `extract` or `exclude` gave. */
export type HasPlace<C> = C extends {
    readonly [locatedFrom]?: [infer H, RootKind]
}
    ? unknown extends H
        ? false
        : true
    : false

/**
 * `extract` and `exclude` at the place of a located codec. A bare codec has no place, and slices as
 * `Slice`. At a place, the type is exact where the place holds the field codecs of each member, and
 * reads the decoded values elsewhere, as `narrow` does. A located item root writes a row, and is no
 * attribute codec, so the parameter refuses it: `item(extract(codec, pattern))` slices the row.
 */
export type Selected<C, P, Keep extends boolean> = HasPlace<C> extends true
    ? FocusAt<SelectAt<StartOf<C>, P, Keep>, RootOf<C>>
    : Slice<C, P, Keep>
type SelectAt<H, P, Keep extends boolean> = H extends Wide
    ? Wide
    : H extends ['term', unknown, infer T, infer F, unknown]
      ? SelectWith<NonNullable<T>, F, P, Keep>
      : H extends ['path', infer T, infer F]
        ? SelectWith<NonNullable<T>, F, P, Keep>
        : Refused
type SelectWith<T, F, P, Keep extends boolean> = unknown extends F
    ? ['path', SelectedValues<T, P, Keep>, unknown]
    : ['path', SelectedMembers<F, P, Keep>['t'], SelectedMembers<F, P, Keep>]
/**
 * The decoded types decide, and TypeScript assignability is not the value order at absence: an object
 * with `y?: string` is assignable to `{ y: 'p' } | { y: string }` and to neither member. So `extract`
 * keeps each member that the pattern does not separate, as `narrow` does, and `exclude` removes a
 * member only where the member fits one member of the pattern alone.
 */
type SelectedValues<T, P, Keep extends boolean> = Keep extends true
    ? T extends object
        ? NarrowedBy<T, P>
        : Extract<T, Decoded<P>>
    : T extends unknown
      ? true extends InsideMember<T, Decoded<P>>
          ? never
          : T
      : never
type InsideMember<T, D> = D extends unknown
    ? true extends ObjectUnionBelow<D>
        ? false
        : [T] extends [D]
          ? true
          : false
    : never
/**
 * Whether a field below the object holds a union of objects. TypeScript relates a value to such a
 * union by its discriminant keys, one level down as at the top. A walk that reaches the depth bound
 * answers `true`, so a recursive pattern keeps the member.
 */
type ObjectUnionBelow<
    D,
    Depth extends unknown[] = [],
> = Depth['length'] extends 8
    ? true
    : D extends readonly unknown[]
      ? ObjectUnionAt<D[number], Depth>
      : D extends Uint8Array
        ? false
        : D extends object
          ? { [K in keyof D]-?: ObjectUnionAt<D[K], Depth> }[keyof D]
          : false
type ObjectUnionAt<V, Depth extends unknown[]> = IsUnion<
    Extract<V, object>
> extends true
    ? true
    : ObjectUnionBelow<Extract<V, object>, [...Depth, unknown]>
/**
 * Each member slices alone, as each codec of the frontier slices alone at run time. A member of a
 * dissection stays whole, and so does its mark, because the slice of a dissection is a dissection.
 */
type SelectedMembers<F, P, Keep extends boolean> = F extends {
    readonly spec: infer S extends Record<string, ObjectSlot>
    readonly rest: infer R extends AnyCodec | undefined
}
    ? (F extends { readonly whole: true }
          ? KeptMembers<[ObjectCodec<S, R>], P, Keep>
          : KeptOptions<[ObjectCodec<S, R>], P, Keep>)[number] extends infer K
        ? K extends { readonly spec: infer KS; readonly rest: infer KR }
            ? {
                  readonly spec: KS
                  readonly rest: KR
                  readonly t: Decoded<K>
              } & (F extends { readonly whole: true }
                  ? { readonly whole: true }
                  : unknown)
            : never
        : never
    : never

/**
 * **The part of a codec that a pattern keeps**: TypeScript's `Extract`, on codecs. An option is kept
 * where every value that it holds lies inside what the pattern holds. An extraction that keeps
 * nothing is `never`.
 *
 * Every codec is a union of one option, so every codec takes a pattern. Any other codec slices as
 * `union([codec])`: one option stays whole or goes, and a pattern that splits the option gives
 * several.
 *
 * An option may declare more keys than the pattern names. The slice goes into a field that holds a
 * union of objects, so the result stays compact.
 */
export const extract = <const C extends AnyCodec, const P extends AnyCodec>(
    codec: C & Closed,
    pattern: P & ValidatePattern<P> & ValidateSplit<C, P, true>,
): Selected<C, P, true> =>
    selected(codec, pattern, 'extract') as Selected<C, P, true>

/**
 * **The part of a codec that a pattern does not keep**: TypeScript's `Exclude`, on codecs.
 *
 * A member with an open key entry is refused where the result changes the member at a declared name.
 * The part that lacks the name has no codec: the open key entry would admit the name again. The
 * exclusion keeps that part where the pattern requires the name, so the exclusion refuses a call that
 * the extraction accepts.
 */
export const exclude = <const C extends AnyCodec, const P extends AnyCodec>(
    codec: C & Closed,
    pattern: P & ValidatePattern<P> & ValidateSplit<C, P, false>,
): Selected<C, P, false> =>
    selected(codec, pattern, 'exclude') as Selected<C, P, false>

/**
 * **The options that `narrow` drops**: each option that the pattern separates, whole. `drop` reads
 * the apartness test of `narrow`, so `drop` is the negation of `narrow`, as `exclude` is the negation
 * of `extract`. The test is sound, so every value that `drop` keeps lies outside the pattern.
 *
 * The type removes an option where the type shows that the option shares a value with the pattern, so
 * the type holds each value that `drop` keeps. The type is exact where it decides the test. Where the
 * place holds an unbound `ref`, the type of `narrow` reads the decoded types, which show no shared
 * value, so the type is the type of `exclude` there.
 */
export const drop = <const C extends AnyCodec, const P extends AnyCodec>(
    codec: C & Closed,
    pattern: P & ValidatePattern<P>,
): Dropped<C, P> => selected(codec, pattern, 'drop') as Dropped<C, P>

export type Dropped<C, P> = HasPlace<C> extends true
    ? FocusAt<DropAt<StartOf<C>, P>, RootOf<C>>
    : C extends OptionsMark<infer Options extends readonly unknown[]> &
            IndexMark<infer Ix extends UnionIx>
      ? UnionSlice<TermOf<C>, Ix, DroppedOptions<Options, TermOf<P>>>
      : UnionSlice<
            OfParts,
            'none',
            DroppedOptions<LiteralOptions<C>, TermOf<P>>
        >
type DroppedOptions<Os, CT> = Os extends readonly [
    infer O,
    ...infer R extends readonly unknown[],
]
    ? [
          ...(SharesValue<Norm<TermOf<O>, []>, CT> extends true ? [] : [O]),
          ...DroppedOptions<R, CT>,
      ]
    : []
type DropAt<H, P> = H extends ['term', infer Fs, unknown, infer F, infer Root]
    ? HoldsFree<Fs> extends true
        ? SelectAt<H, P, false>
        : NarrowFrames<Fs, TermOf<P>, false> extends infer K
          ? K extends []
              ? // a drop that keeps no option leaves the bottom, as at run time
                ['path', never, never]
              : [
                    'term',
                    K,
                    DecodeFrames<K>,
                    MembersKept<F, TermOf<P>, false>,
                    Root,
                ]
          : never
    : SelectAt<H, P, false>

/**
 * A selection is a step of the location of the codec, as `narrow` is, so `at` continues from the
 * result and `preconditions` reads the step. A bare codec is located at itself.
 */
const selected = (
    codec: AnyCodec,
    pattern: unknown,
    name: Selection['name'],
): unknown => {
    const written = opened(termOf(pattern as AnyCodec))
    // `drop` reads the apartness test of `narrow`, which decides no containment, so the run time of
    // `drop` refuses no refinement in a pattern
    const pick: Pick =
        name === 'drop'
            ? (options) =>
                  options.filter((option) => callerApart(written, option))
            : (options, splits) =>
                  picked(options, pattern, name === 'extract', splits)
    return orThrow(
        selectResult(codec, {
            kind: 'slice',
            name,
            pattern: written,
            slice: (one) => sliced(one, pick) as AnyCodec,
        }),
    )
}
