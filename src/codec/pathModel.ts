import type {
    AttributeName,
    AttributeValue,
    Carrying,
    DynamoNumber as DynamoNumberOf,
} from './attribute'
import type { GroundKind, ground, ObjectTermOf, setMember } from './term'

type Some<X> = ['some', X]
type None = ['none']

type KindMember<K> = K extends GroundKind ? (typeof ground)[K]['member'] : never
type SetMember<M> = M extends keyof typeof setMember
    ? (typeof setMember)[M]
    : 'none'
/**
 * `'M'` is a named member, `'L'` a list position, and `'none'` no known member. An entry that reaches
 * its own name is a cycle and has no member. The emitter prints any other entry as its definition.
 *
 * `S` names the side of each `held` that the read follows, as `member` (term.ts) does. `'inner'`
 * gives the stored member. `'outer'` gives the member of the values that the term reads.
 */
export type StoredMember<
    T,
    Env = [],
    S extends 'inner' | 'outer' = 'inner',
> = T extends ['scope', infer D, infer K]
    ? StoredMemberEntry<D, K, S>
    : T extends ['ref', infer N]
      ? Lookup<Env, N> extends ['some', unknown, [['scope', infer D]]]
          ? StoredMemberEntry<D, N, S>
          : 'none'
      : T extends ['prim', ['base', infer K]]
        ? KindMember<K>
        : T extends ['prim', ['literal', infer K, unknown]]
          ? KindMember<K>
          : T extends ['set', infer E]
            ? StoredMember<E, Env, S> extends 'none'
                ? 'none'
                : SetMember<StoredMember<E, Env, S>>
            : T extends ['list', unknown, unknown, unknown]
              ? 'L'
              : T extends ['held', unknown, infer I, infer O, unknown, unknown]
                ? StoredMember<S extends 'inner' ? I : O, Env, S>
                : T extends ['refine', infer I, ...unknown[]]
                  ? StoredMember<I, Env, S>
                  : T extends ['legacy', infer I, infer F]
                    ? Unanimous<
                          [StoredMember<I, Env, S>, StoredMember<F, Env, S>]
                      >
                    : T extends ['object', unknown]
                      ? 'M'
                      : T extends ['union', infer Os]
                        ? Unanimous<StoredMemberList<Os, Env, S>>
                        : 'none'
type StoredMemberList<Os, Env, S extends 'inner' | 'outer'> = Os extends [
    infer H,
    ...infer R,
]
    ? [StoredMember<H, Env, S>, ...StoredMemberList<R, Env, S>]
    : []
type StoredMemberEntry<D, K, S extends 'inner' | 'outer'> = K extends Reached<
    D,
    VarsOf<D[K & keyof D]>,
    never
>
    ? 'none'
    : StoredMember<D[K & keyof D], [['scope', D]], S>
type VarsOf<T> = T extends ['ref', infer N]
    ? N
    : T extends ['scope', unknown, unknown]
      ? never
      : T extends readonly unknown[]
        ? VarsOf<T[number]>
        : T extends object
          ? VarsOf<T[keyof T]>
          : never
type Reached<D, New, Seen> = [Exclude<New, Seen>] extends [never]
    ? Seen
    : Reached<
          D,
          VarsOf<D[Exclude<New, Seen> & keyof D]>,
          Seen | (New & keyof D)
      >

type ScopesOf<T> = T extends ['scope', unknown, unknown]
    ? T
    : T extends readonly unknown[]
      ? ScopesOf<T[number]>
      : T extends object
        ? ScopesOf<T[keyof T]>
        : never
type CyclesFrom<D, New> = string extends keyof D
    ? never
    : CyclesAmong<D, Reached<D, New, never> & keyof D>
type CyclesAmong<D, R extends keyof D> = R extends unknown
    ? R extends Reached<D, VarsOf<D[R]>, never>
        ? R
        : CycleEntryOf<D[R]>
    : never
/** An entry is on a cycle where it reaches its own name. */
export type CycleEntryOf<T> = ScopesOf<T> extends infer S
    ? S extends ['scope', infer D, infer K]
        ? CyclesFrom<D, K>
        : never
    : never
/** A wall is a `held` or a `legacy`: its arguments reach no entry on a cycle. */
type WallArgsOf<T> = T extends [
    'held',
    unknown,
    infer I,
    infer O,
    unknown,
    unknown,
]
    ? I | O
    : T extends ['legacy', infer I, infer F]
      ? I | F
      : T extends ['scope', unknown, unknown]
        ? never
        : T extends readonly unknown[]
          ? WallArgsOf<T[number]>
          : T extends object
            ? WallArgsOf<T[keyof T]>
            : never
export type ScopeWallCycle<D, T> = CyclesFrom<D, VarsOf<WallArgsOf<T>>>
type Unanimous<L> = L extends [infer H, ...infer R]
    ? AllEq<R, H> extends true
        ? H
        : 'none'
    : 'none'
type AllEq<R, H> = R extends [infer X, ...infer Rs]
    ? Same<X, H> extends true
        ? AllEq<Rs, H>
        : false
    : true
/** Mutual assignability. Frame identity uses `FrameSame`, not `Same`. */
export type Same<A, B> = [A] extends [B]
    ? [B] extends [A]
        ? true
        : false
    : false

type SegMember<S> = S extends ['name', unknown] ? 'M' : 'L'
type ApartAt<S, T, Env> = StoredMember<T, Env> extends 'none'
    ? false
    : [StoredMember<T, Env>] extends [SegMember<S>]
      ? false
      : true
/** Apart gives no children. Not apart gives a refusal. */
type ApartOr<S, T, Env> = ApartAt<S, T, Env> extends true ? Some<[]> : None

export type Block<W> = W extends ['some', infer T] ? T : ['never']
export type SlotAt<F, W, N> = N extends keyof F ? F[N] : ['optional', Block<W>]
type SlotTerm<S> = S extends [
    'req' | 'optional' | 'undefinable' | 'fill',
    infer T,
]
    ? T
    : never

type At<L, I, C extends unknown[] = []> = L extends [infer H, ...infer R]
    ? C['length'] extends I
        ? Some<H>
        : At<R, I, [...C, 0]>
    : None
/** A position past the prefix reads the spread, or `never` when no spread exists. A suffix leaves it unknown. */
type ListChild<Pre, Sp, Suf, I> = At<Pre, I> extends ['some', infer T]
    ? Some<T>
    : Suf extends []
      ? Sp extends ['some', infer T]
          ? Some<T>
          : Some<['never']>
      : None

type Lookup<Env, N> = Env extends [infer H, ...infer R]
    ? H extends ['scope', infer D]
        ? // a record with an index signature is the erased scope, and binds no name
          string extends keyof D
            ? Lookup<R, N>
            : N extends keyof D
              ? ['some', D[N], [['scope', D]]]
              : Lookup<R, N>
        : Lookup<R, N>
    : None

type Listed<P, A> = A extends [infer Q, ...infer R]
    ? FrameSame<P, Q> extends true
        ? true
        : Listed<P, R>
    : false

/** A frame is `[Term, Env]`: a term with the scope stack that its names read. */
export type Norm<T, Env, Seen extends unknown[] = []> = EntryOf<
    T,
    Env
> extends ['some', infer E, infer M, infer ME]
    ? Listed<E, Seen> extends true
        ? [T, Env]
        : Norm<M, ME, [E, ...Seen]>
    : [T, Env]

export type NodeOf<T> = Norm<T, []>[0]

/**
 * The type reads one level, not the least fixed point. A list or an object with a part that holds no
 * value is refused at construction, so one level is exact for each accepted codec.
 */
export type HoldsNoValue<T, Env = []> = EmptyAt<T, Env, []>
type EmptyAt<T, Env, Seen extends unknown[]> = T extends ['never']
    ? true
    : T extends ['union', infer Os]
      ? EveryEmpty<Os, Env, Seen>
      : T extends ['held', unknown, infer I, ...unknown[]]
        ? EmptyAt<I, Env, Seen>
        : T extends ['refine', infer I, ...unknown[]]
          ? EmptyAt<I, Env, Seen>
          : T extends ['legacy', infer I, ...unknown[]]
            ? EmptyAt<I, Env, Seen>
            : EntryOf<T, Env> extends ['some', infer E, infer M, infer ME]
              ? Listed<E, Seen> extends true
                  ? false
                  : EmptyAt<M, ME, [E, ...Seen]>
              : false
type EveryEmpty<Os, Env, Seen extends unknown[]> = Os extends readonly []
    ? true
    : Os extends readonly [infer H, ...infer R]
      ? EmptyAt<H, Env, Seen> extends true
          ? EveryEmpty<R, Env, Seen>
          : false
      : false

/** An opaque term is its own child, so a name that the term does not declare reads as opaque. */
type ChildD<S, Env extends unknown[], T, Seen extends unknown[]> = T extends [
    'never',
]
    ? Some<[]>
    : T extends ['opaq']
      ? Some<[[T, Env]]>
      : EntryOf<T, Env> extends [
              'some',
              infer E,
              infer M,
              infer ME extends unknown[],
          ]
        ? Listed<E, Seen> extends true
            ? None
            : ChildD<S, ME, M, [E, ...Seen]>
        : T extends ['ref', unknown]
          ? Some<[]>
          : T extends ['union', infer Os]
            ? ChildDL<S, Env, Os, Seen>
            : T extends ['object', ['mk', infer F, infer W]]
              ? S extends ['name', infer N]
                  ? Some<[Norm<SlotTerm<SlotAt<F, W, N>>, Env>]>
                  : ApartOr<S, T, Env>
              : T extends ['list', infer Pre, infer Sp, infer Suf]
                ? S extends ['pos', infer I]
                    ? ListChild<Pre, Sp, Suf, I> extends ['some', infer C]
                        ? Some<[Norm<C, Env>]>
                        : None
                    : ApartOr<S, T, Env>
                : ApartOr<S, T, Env>
type ChildDL<
    S,
    Env extends unknown[],
    Os,
    Seen extends unknown[],
> = Os extends [infer H, ...infer R]
    ? ChildD<S, Env, H, Seen> extends ['some', infer A extends unknown[]]
        ? ChildDL<S, Env, R, Seen> extends ['some', infer B extends unknown[]]
            ? Some<[...A, ...B]>
            : None
        : None
    : Some<[]>
type FrameChild<S, F> = F extends [infer T, infer Env extends unknown[]]
    ? ChildD<S, Env, T, []>
    : None

type MapChild<S, Fs> = Fs extends [infer F, ...infer R]
    ? FrameChild<S, F> extends ['some', infer A extends unknown[]]
        ? MapChild<S, R> extends ['some', infer B extends unknown[]]
            ? Some<[...A, ...B]>
            : None
        : None
    : Some<[]>
type FrameNever<F> = F extends [infer T, infer Env]
    ? Norm<T, Env> extends [['never'], unknown]
        ? true
        : false
    : false

/** A term carries no closure and no fill value, so equal data gives equal types. */
type FrameSame<F, G> = (<X>() => X extends F ? 1 : 2) extends <
    X,
>() => X extends G ? 1 : 2
    ? true
    : false

/** The run time reads the same children with `reaches`. */
type ChildTerms<T> = T extends ['union', infer Os extends unknown[]]
    ? Os
    : T extends ['set', infer E]
      ? [E]
      : T extends [
              'list',
              infer Pre extends unknown[],
              infer Sp,
              infer Suf extends unknown[],
          ]
        ? [...Pre, ...(Sp extends ['some', infer E] ? [E] : []), ...Suf]
        : T extends ['object', ['mk', infer F, infer W]]
          ? [
                ...{ [K in keyof F]: SlotTerm<F[K]> }[keyof F][],
                ...(W extends ['some', infer E] ? [E] : []),
            ]
          : never

/**
 * The run time tells two caller functions apart by object identity, which no type carries. A `legacy`
 * counts as a caller function, because its older reader may be one.
 */
type HoldsCallerFunction<T> = T extends
    | ['refine', ...unknown[]]
    | ['legacy', unknown, unknown]
    ? true
    : T extends [
            'held',
            unknown,
            infer I,
            unknown,
            [infer G, unknown],
            ...unknown[],
        ]
      ? [G] extends [['caller']]
          ? true
          : HoldsCallerFunction<I>
      : [ChildTerms<T>] extends [never]
        ? false
        : true extends HoldsCallerFunction<ChildTerms<T>[number]>
          ? true
          : false

/** Whether a term reaches a `legacy` at any depth. The type answers `false` where the run time reads a ref's entry. */
export type WidensRead<T> = T extends ['legacy', unknown, unknown]
    ? true
    : T extends ['scope', infer D, infer K]
      ? WidensRead<D[K & keyof D]>
      : T extends ['held', unknown, infer I, infer O, ...unknown[]]
        ? Or<WidensRead<I>, WidensRead<O>>
        : T extends ['refine', infer I, ...unknown[]]
          ? WidensRead<I>
          : [ChildTerms<T>] extends [never]
            ? false
            : true extends WidensRead<ChildTerms<T>[number]>
              ? true
              : false
type Or<A, B> = A extends true ? true : B

export type IsLegacyElement<T> = T extends ['legacy', unknown, unknown]
    ? true
    : T extends ['scope', infer D, infer K]
      ? IsLegacyElement<D[K & keyof D]>
      : T extends ['refine', infer I, ...unknown[]]
        ? IsLegacyElement<I>
        : false

/**
 * A `legacy` is unknown, and a `held` is unknown unless both its terms own no null. The answer lies in
 * a function of the caller. A `ref` answers `false`, so a caller reads the free names for the open case.
 */
export type OwnsNull<T> = T extends ['prim', ['base', 'null']] | ['opaq']
    ? true
    : T extends ['refine', infer I, ...unknown[]]
      ? OwnsNull<I> extends false
          ? false
          : 'unknown'
      : T extends ['held', unknown, infer I, infer O, ...unknown[]]
        ? [OwnsNull<I>, OwnsNull<O>] extends [false, false]
            ? false
            : 'unknown'
        : T extends ['union', infer Os extends unknown[]]
          ? OwnsNullIn<Os>
          : T extends ['legacy', unknown, unknown]
            ? 'unknown'
            : T extends ['scope', infer D, infer K]
              ? OwnsNull<D[K & keyof D]>
              : false
type OwnsNullIn<Os extends unknown[]> = 'unknown' extends OwnsNull<Os[number]>
    ? 'unknown'
    : true extends OwnsNull<Os[number]>
      ? true
      : false

type AllNever<Fs> = Fs extends [infer F, ...infer R]
    ? FrameNever<F> extends true
        ? AllNever<R>
        : false
    : true
type AnyNever<Fs> = Fs extends [infer F, ...infer R]
    ? FrameNever<F> extends true
        ? true
        : AnyNever<R>
    : false
type AllSame<F, Fs> = Fs extends [infer G, ...infer R]
    ? FrameSame<F, G> extends true
        ? AllSame<F, R>
        : false
    : true

export type StepFrames<S, Fs> = Fs extends unknown[]
    ? MapChild<S, Fs> extends ['some', infer G]
        ? G
        : 'refused'
    : 'refused'

/**
 * `'someVariants'`: some frame holds no value and another does. `'ambiguous'`: the frames differ, or a
 * caller function decides the node.
 */
export type KindOfFrames<Fs> = Fs extends [infer F, ...infer R]
    ? AnyNever<Fs> extends true
        ? AllNever<Fs> extends true
            ? 'vacant'
            : 'someVariants'
        : AllSame<F, R> extends true
          ? R extends []
              ? 'resolved'
              : F extends [infer T, unknown]
                ? HoldsCallerFunction<T> extends true
                    ? 'ambiguous'
                    : 'resolved'
                : 'resolved'
          : 'ambiguous'
    : Fs extends []
      ? 'vacant'
      : 'refused'

/**
 * What a frame offers one step down: `['name', K]` for the names that a head declares, `['open']`
 * where a head holds a rest or is opaque, and `['pos']` where a head is a list or is opaque.
 */
type OffersD<Env extends unknown[], T, Seen extends unknown[]> = T extends [
    'opaq',
]
    ? ['open'] | ['pos']
    : EntryOf<T, Env> extends [
            'some',
            infer E,
            infer M,
            infer ME extends unknown[],
        ]
      ? Listed<E, Seen> extends true
          ? never
          : OffersD<ME, M, [E, ...Seen]>
      : T extends ['ref', unknown]
        ? never
        : T extends ['union', infer Os extends unknown[]]
          ? { [I in keyof Os]: OffersD<Env, Os[I], Seen> }[number]
          : T extends ['object', ['mk', infer F, infer W]]
            ?
                  | ['name', keyof F & string]
                  | (W extends ['some', unknown] ? ['open'] : never)
            : T extends ['list', unknown, unknown, unknown]
              ? ['pos']
              : never
export type OffersAt<Fs> = Fs extends unknown[]
    ? {
          [I in keyof Fs]: Fs[I] extends [infer T, infer Env extends unknown[]]
              ? OffersD<Env, T, []>
              : never
      }[number]
    : never

export type FirstFrame<Fs> = Fs extends [infer F, ...unknown[]] ? F : never

export type EncodedFrame<F> = F extends [infer T, infer Env]
    ? MembersAt<T, Env, []> extends infer M
        ? 'wide' extends M
            ? AttributeValue
            : Carrying<M & AttributeName>
        : never
    : AttributeValue
/** `'wide'` is any attribute, where the type computes no member. */
type MembersAt<T, Env, Seen extends unknown[]> = T extends ['never']
    ? never
    : EntryOf<T, Env> extends ['some', infer E, infer M, infer ME]
      ? Listed<E, Seen> extends true
          ? 'wide'
          : MembersAt<M, ME, [E, ...Seen]>
      : T extends ['ref', unknown]
        ? 'wide'
        : T extends ['union', infer Os extends unknown[]]
          ? { [I in keyof Os]: MembersAt<Os[I], Env, Seen> }[number]
          : T extends ['held', unknown, infer I, ...unknown[]]
            ? MembersAt<I, Env, Seen>
            : T extends ['refine', infer I, ...unknown[]]
              ? MembersAt<I, Env, Seen>
              : T extends ['legacy', infer I, infer F]
                ? MembersAt<I, Env, Seen> | MembersAt<F, Env, Seen>
                : StoredMember<T, Env> extends infer M
                  ? M extends 'none'
                      ? 'wide'
                      : M
                  : never

type Opt<S> = S extends ['optional', unknown] ? true : false
type FloatOf<S> = S extends `${infer N extends number}` ? N : number
type DecodeLit<K, V> = K extends 'string'
    ? V
    : K extends 'number'
      ? V extends string
          ? DynamoNumberOf<V>
          : never
      : K extends 'boolean'
        ? V
        : K extends 'binary'
          ? Uint8Array
          : never
interface GroundCarrier {
    string: string
    number: DynamoNumberOf<string>
    boolean: boolean
    binary: Uint8Array
    null: null
}
type DecodeBase<K> = K extends GroundKind ? GroundCarrier[K] : never
type FloatLits<T> = T extends ['prim', ['literal', 'number', infer S]]
    ? FloatOf<S>
    : T extends ['union', infer Os extends unknown[]]
      ? { [I in keyof Os]: FloatLits<Os[I]> }[number]
      : number

export type DecodeFrame<F> = F extends [infer T, infer Env extends unknown[]]
    ? DecodeT<T, Env>
    : never
export type DecodeTerm<T> = DecodeT<T, []>
/*
 * A guarded recursion starts a new chain at its container, where the decoded type is lazy. An
 * unguarded scope decodes to `never`, so the type does not recurse without end. The run time refuses it.
 */
/*
 * A held term: I is the inner term, O the outer term, and H the held type when the held side has no codec.
 * A legacy decodes to its current term, because the older reader returns the current type.
 */
type DecodeT<
    T,
    Env extends unknown[],
    Seen extends unknown[] = [],
> = T extends ['prim', ['base', infer K]]
    ? DecodeBase<K>
    : T extends ['prim', ['literal', infer K, infer V]]
      ? DecodeLit<K, V>
      : T extends ['never']
        ? never
        : T extends ['opaq']
          ? unknown
          : EntryOf<T, Env> extends [
                  'some',
                  infer E,
                  infer M,
                  infer ME extends unknown[],
              ]
            ? Listed<E, Seen> extends true
                ? never
                : DecodeT<M, ME, [E, ...Seen]>
            : T extends ['ref', unknown]
              ? unknown
              : T extends ['set', infer E]
                ? ReadonlySet<DecodeT<E, Env, Seen>>
                : T extends ['union', infer Os extends unknown[]]
                  ? { [I in keyof Os]: DecodeT<Os[I], Env, Seen> }[number]
                  : T extends [
                          'held',
                          unknown,
                          infer I,
                          infer O,
                          [infer G, unknown],
                          infer H,
                      ]
                    ? G extends ['caller', 'asFloat']
                        ? FloatLits<I>
                        : G extends ['caller', 'opaqueLossy' | 'opaqueRefuse']
                          ? unknown
                          : H extends [infer Out]
                            ? Out
                            : DecodeT<O, Env, Seen>
                    : T extends ['refine', infer I, () => infer N]
                      ? unknown extends N
                          ? DecodeT<I, Env, Seen>
                          : N
                      : T extends ['legacy', infer I, unknown]
                        ? DecodeT<I, Env, Seen>
                        : T extends [
                                'list',
                                infer Pre extends unknown[],
                                infer Sp,
                                infer Suf extends unknown[],
                            ]
                          ? DecodeList<Pre, Sp, Suf, Env>
                          : T extends ['object', ['mk', infer Fd, infer W]]
                            ? DecodeObject<Fd, W, Env>
                            : unknown
type DecodeList<
    Pre extends unknown[],
    Sp,
    Suf extends unknown[],
    Env extends unknown[],
> = Sp extends ['some', infer E]
    ? [Pre, Suf] extends [[], []]
        ? readonly DecodeT<E, Env>[]
        : readonly [
              ...DecodeTuple<Pre, Env>,
              ...DecodeT<E, Env>[],
              ...DecodeTuple<Suf, Env>,
          ]
    : readonly [...DecodeTuple<Pre, Env>]
type DecodeTuple<L extends unknown[], Env extends unknown[]> = {
    [I in keyof L]: DecodeT<L[I], Env>
}
/*
 * An empty half is not `{}`: an intersection with `{}` drops the weak type that keeps two union members apart.
 */
type SlotValue<S, Env extends unknown[]> = S extends ['undefinable', infer T]
    ? DecodeT<T, Env> | undefined
    : DecodeT<SlotTerm<S>, Env>
type ReqNames<Fd> = {
    [K in keyof Fd]: Opt<Fd[K]> extends true ? never : K
}[keyof Fd]
type OptNames<Fd> = {
    [K in keyof Fd]: Opt<Fd[K]> extends true ? K : never
}[keyof Fd]
export type DecodeObject<Fd, W, Env extends unknown[]> = ([
    ReqNames<Fd>,
] extends [never]
    ? [OptNames<Fd>] extends [never]
        ? Record<never, never>
        : unknown
    : { readonly [K in ReqNames<Fd>]: SlotValue<Fd[K], Env> }) &
    ([OptNames<Fd>] extends [never]
        ? unknown
        : { readonly [K in OptNames<Fd>]?: DecodeT<SlotTerm<Fd[K]>, Env> }) &
    (W extends ['some', infer R]
        ? {
              // TypeScript requires each declared field to fit the index signature.
              readonly [name: string]:
                  | DecodeT<R, Env>
                  | {
                        [K in keyof Fd]: SlotValue<Fd[K], Env>
                    }[keyof Fd]
                  | ([OptNames<Fd>] extends [never] ? never : undefined)
          }
        : unknown)

/** A reader of a union option keeps the scope stack of the enclosing frame. An empty stack reads the names wrong. */
type OptionsOf<F> = F extends [['union', infer Os extends unknown[]], infer Env]
    ? { [I in keyof Os]: [Os[I], Env] }
    : [F]

type EntryOf<T, Env> = T extends ['scope', infer D, infer K]
    ? ['some', ['entry', D, K], D[K & keyof D], [['scope', D]]]
    : T extends ['ref', infer N]
      ? Lookup<Env, N> extends ['some', infer M, [['scope', infer D]]]
          ? ['some', ['entry', D, N], M, [['scope', D]]]
          : None
      : None
/**
 * Apart means the two terms share no value. `true` says that the terms are apart, and `false` says
 * that they share a value. `Undecided` says that the type knows less than the run time there: the
 * bytes of two binary literals, the values of a wide literal type, a spread, or a `ref` that the type
 * does not bind. A reader that needs one side of the answer reads `true` or `false` alone.
 */
export type ApartG<L, LE, R, RE, A extends unknown[]> = RowG<L, LE, R, RE, A>
export type Undecided = 'undecided'
/** Apart where one part is apart, and sharing a value where each part shares one. */
type AnyApart<U> = true extends U
    ? true
    : Undecided extends U
      ? Undecided
      : false
/** Apart where each part is apart, and sharing a value where one part shares one. */
type AllApart<U> = false extends U
    ? false
    : Undecided extends U
      ? Undecided
      : true
type RowG<L, LE, R, RE, A extends unknown[]> = EntryOf<L, LE> extends [
    'some',
    unknown,
    infer M,
    infer ME,
]
    ? ApartG<M, ME, R, RE, A>
    : L extends ['ref', unknown]
      ? RightG<L, LE, R, RE, A, ['ref']>
      : L extends ['never']
        ? true
        : L extends ['held', unknown, infer I, ...unknown[]]
          ? RowG<I, LE, R, RE, A>
          : L extends ['refine', infer I, ...unknown[]]
            ? RowG<I, LE, R, RE, A>
            : L extends ['legacy', unknown, unknown] | ['opaq']
              ? RightG<L, LE, R, RE, A, ['none']>
              : L extends ['union', infer Os extends unknown[]]
                ? AllApart<
                      {
                          [I in keyof Os]: RowG<Os[I], LE, R, RE, A>
                      }[number]
                  >
                : L extends ['prim', infer G]
                  ? RightG<L, LE, R, RE, A, ['prim', G]>
                  : L extends ['set', infer E]
                    ? RightG<L, LE, R, RE, A, ['set', E, LE]>
                    : L extends ['list', infer LP, infer LS, infer LU]
                      ? RightG<L, LE, R, RE, A, ['list', LP, LS, LU, LE]>
                      : L extends ['object', ['mk', infer CF, infer CW]]
                        ? RightG<L, LE, R, RE, A, ['obj', CF, CW, LE]>
                        : Undecided
type RightG<L, LE, R, RE, A extends unknown[], Fam> = EntryOf<R, RE> extends [
    'some',
    unknown,
    infer M,
    infer ME,
]
    ? ApartG<L, LE, M, ME, A>
    : R extends ['ref', unknown]
      ? Undecided
      : R extends ['never']
        ? true
        : R extends ['held', unknown, infer I, ...unknown[]]
          ? RightG<L, LE, I, RE, A, Fam>
          : R extends ['refine', infer I, ...unknown[]]
            ? RightG<L, LE, I, RE, A, Fam>
            : R extends ['union', infer Os extends unknown[]]
              ? AllApart<
                    {
                        [I in keyof Os]: RightG<L, LE, Os[I], RE, A, Fam>
                    }[number]
                >
              : R extends ['legacy', infer I, infer F]
                ? AllApart<
                      | RightG<L, LE, I, RE, A, Fam>
                      | RightG<L, LE, F, RE, A, Fam>
                  >
                : FamG<Fam, R, RE, A>
type FamG<Fam, R, RE, A extends unknown[]> = Fam extends ['prim', infer G]
    ? R extends ['prim', infer G2]
        ? PrimsApartT<G, G2>
        : R extends
                | ['set', unknown]
                | ['list', unknown, unknown, unknown]
                | ['object', unknown]
          ? true
          : false
    : Fam extends ['set', infer E, infer LE]
      ? R extends ['set', infer E2]
          ? ApartG<E, LE, E2, RE, []>
          : R extends
                  | ['prim', unknown]
                  | ['list', unknown, unknown, unknown]
                  | ['object', unknown]
            ? true
            : false
      : Fam extends ['list', infer LP, infer LS, infer LU, infer LE]
        ? R extends ['prim', unknown] | ['set', unknown] | ['object', unknown]
            ? true
            : R extends ['list', infer RP, infer RS, infer RU]
              ? ListApart<LP, LS, LU, LE, RP, RS, RU, RE, A>
              : false
        : Fam extends ['obj', infer CF, infer CW, infer LE]
          ? R extends ['object', ['mk', infer F2, infer W2]]
              ? AnyApart<
                    | {
                          [K in keyof CF]: IsReqT<CF[K]> extends true
                              ? PairG<
                                    SlotTerm<CF[K]>,
                                    LE,
                                    SlotTerm<SlotAt<F2, W2, K>>,
                                    RE,
                                    A
                                >
                              : IsReqT<SlotAt<F2, W2, K>> extends true
                                ? PairG<
                                      SlotTerm<CF[K]>,
                                      LE,
                                      SlotTerm<SlotAt<F2, W2, K>>,
                                      RE,
                                      A
                                  >
                                : false
                      }[keyof CF]
                    | {
                          [K in keyof F2]: K extends keyof CF
                              ? false
                              : IsReqT<F2[K]> extends true
                                ? CW extends ['some', infer B]
                                    ? PairG<B, LE, SlotTerm<F2[K]>, RE, A>
                                    : true
                                : false
                      }[keyof F2]
                >
              : R extends
                      | ['prim', unknown]
                      | ['set', unknown]
                      | ['list', unknown, unknown, unknown]
                ? true
                : false
          : Fam extends ['ref']
            ? Undecided
            : false
/** A spread gives many lengths, and the type reads no length, so the type cannot decide there. */
type ListApart<LP, LS, LU, LE, RP, RS, RU, RE, A extends unknown[]> = [
    LS,
    RS,
] extends [['none'], ['none']]
    ? [LP, LU, RP, RU] extends [
          infer P extends unknown[],
          infer U extends unknown[],
          infer Q extends unknown[],
          infer V extends unknown[],
      ]
        ? [...P, ...U]['length'] extends [...Q, ...V]['length']
            ? AnyApart<ZipApart<[...P, ...U], LE, [...Q, ...V], RE, A>>
            : true
        : Undecided
    : Undecided
/** The answer of each pair of positions. Two empty lists share the empty list. */
type ZipApart<Xs, XE, Ys, YE, A extends unknown[]> = Xs extends [
    infer X,
    ...infer XR,
]
    ? Ys extends [infer Y, ...infer YR]
        ? PairG<X, XE, Y, YE, A> | ZipApart<XR, XE, YR, YE, A>
        : false
    : false
/** A `fill` may lack its name, so only `req` holds it. */
type IsReqT<S> = S extends ['req', unknown] ? true : false
type PairG<X, XE, Y, YE, A extends unknown[]> = EntryOf<X, XE> extends [
    'some',
    infer I,
    infer XM,
    infer XME,
]
    ? EntryOf<Y, YE> extends ['some', infer J, infer YM, infer YME]
        ? Listed<[I, J], A> extends true
            ? true
            : ApartG<XM, XME, YM, YME, [[I, J], ...A]>
        : ApartG<X, XE, Y, YE, A>
    : ApartG<X, XE, Y, YE, A>
/**
 * The type reads no value of a wide literal type, so it cannot decide there. A binary literal carries
 * its bytes as `string`, so two binary literals are undecided.
 */
type PrimsApartT<G, G2> = G extends ['base' | 'literal', infer K, ...unknown[]]
    ? G2 extends ['base' | 'literal', infer K2, ...unknown[]]
        ? Same<K, K2> extends true
            ? G extends ['literal', unknown, infer V]
                ? G2 extends ['literal', unknown, infer V2]
                    ? string extends V | V2
                        ? Undecided
                        : FrameSame<V, V2> extends true
                          ? false
                          : true
                    : false
                : false
            : true
        : Undecided
    : Undecided
/**
 * An object without a declared rest opens to `opaq` at each undeclared name, as the run time opens a
 * pattern. `Raw` is the node that a declared `opaque` writes. The order of the meet writes `['raw']`
 * there, because the open block states nothing and a declared `opaque` is the identity.
 */
export type OpenT<T, Raw = ['opaq']> = T extends [
    'object',
    ['mk', infer F, infer W],
]
    ? [
          'object',
          [
              'mk',
              {
                  [K in keyof F]: F[K] extends [infer M, infer S]
                      ? [M, OpenT<S, Raw>]
                      : F[K]
              },
              W extends ['some', infer R]
                  ? ['some', OpenT<R, Raw>]
                  : ['some', ['opaq']],
          ],
      ]
    : T extends ['union', infer Os]
      ? ['union', { [I in keyof Os]: OpenT<Os[I], Raw> }]
      : T extends ['list', infer Pre, infer Sp, infer Suf]
        ? [
              'list',
              { [I in keyof Pre]: OpenT<Pre[I], Raw> },
              Sp extends ['some', infer S] ? ['some', OpenT<S, Raw>] : Sp,
              { [I in keyof Suf]: OpenT<Suf[I], Raw> },
          ]
        : T extends ['held', infer S, infer I, infer O, ...infer R]
          ? [
                'held',
                S,
                OpenT<I, Raw>,
                true extends ReachesMap<I> ? OpenT<O, Raw> : O,
                ...R,
            ]
          : T extends ['refine', infer I, ...infer R]
            ? ['refine', OpenT<I, Raw>, ...R]
            : T extends ['legacy', infer I, infer F]
              ? ['legacy', OpenT<I, Raw>, OpenT<F, Raw>]
              : T extends ['scope', infer D, infer K]
                ? ['scope', { [N in keyof D]: OpenT<D[N], Raw> }, K]
                : T extends ['opaq']
                  ? Raw
                  : T

/**
 * Whether a term reaches an object, as `reaches` reads it at run time. The type reads no target of a
 * name, so a name and a scope answer `true`. The answer is a union, and a reader asks for `true`.
 */
type ReachesMap<T> = T extends
    | ['object', unknown]
    | ['ref', unknown]
    | ['scope', unknown, unknown]
    ? true
    : T extends ['held', unknown, infer I, ...unknown[]]
      ? ReachesMap<I>
      : T extends ['refine', infer I, ...unknown[]]
        ? ReachesMap<I>
        : T extends ['legacy', infer I, infer F]
          ? ReachesMap<I> | ReachesMap<F>
          : T extends ['union', infer Os extends unknown[]]
            ? ReachesMap<Os[number]>
            : T extends [
                    'list',
                    infer Pre extends unknown[],
                    infer Sp,
                    infer Suf extends unknown[],
                ]
              ?
                    | ReachesMap<Pre[number] | Suf[number]>
                    | (Sp extends ['some', infer S] ? ReachesMap<S> : false)
              : false

/**
 * The caller view of a term, as `viewAt` reads it at run time: a `held` node is its outer term, the
 * value that the caller holds, and an older reader is its current form. A `fill` name is required,
 * because the caller writes it. The view maps the scopes of the stack too, so a name resolves to the
 * view of its entry.
 */
type CallerT<T> = T extends ['held', unknown, unknown, infer O, ...unknown[]]
    ? CallerT<O>
    : T extends ['legacy', infer I, unknown]
      ? CallerT<I>
      : T extends ['object', ['mk', infer F, infer W]]
        ? [
              'object',
              [
                  'mk',
                  {
                      [K in keyof F]: F[K] extends [infer M, infer S]
                          ? [M extends 'fill' ? 'req' : M, CallerT<S>]
                          : F[K]
                  },
                  W extends ['some', infer R] ? ['some', CallerT<R>] : W,
              ],
          ]
        : T extends ['union', infer Os]
          ? ['union', { [I in keyof Os]: CallerT<Os[I]> }]
          : T extends ['list', infer Pre, infer Sp, infer Suf]
            ? [
                  'list',
                  { [I in keyof Pre]: CallerT<Pre[I]> },
                  Sp extends ['some', infer S] ? ['some', CallerT<S>] : Sp,
                  { [I in keyof Suf]: CallerT<Suf[I]> },
              ]
            : T extends ['set', infer E]
              ? ['set', CallerT<E>]
              : T extends ['refine', infer I, ...infer R]
                ? ['refine', CallerT<I>, ...R]
                : T extends ['scope', infer D, infer K]
                  ? ['scope', { [N in keyof D]: CallerT<D[N]> }, K]
                  : T
type CallerEnv<E> = {
    [I in keyof E]: E[I] extends ['scope', infer D]
        ? ['scope', { [N in keyof D]: CallerT<D[N]> }]
        : E[I]
}

/**
 * The answer of the apartness test for an option and a clause, on their caller views, as at run
 * time. The clause is the opened term of the pattern, of any kind. The test is sound and not complete
 * on each side, so narrowing contains `∃_π` on the values (`narrowV` of `Alg/Select.lean`), and
 * dropping contains its complement.
 */
type Separates<H, CT> = H extends [infer T0, infer E0 extends unknown[]]
    ? ApartG<CallerT<OpenT<CT>>, [], CallerT<T0>, CallerEnv<E0>, []>
    : Undecided
/**
 * `Out` is the answer that removes an option: `narrow` removes an option apart from the clause
 * (`true`), and `drop` removes an option that shares a value with the clause (`false`). An undecided
 * option stays on each side, so each type holds every value that the run time keeps.
 */
type KeptBySeparation<Hs, CT, Out extends boolean> = Hs extends [
    infer H,
    ...infer R,
]
    ? [Separates<H, CT>] extends [Out]
        ? KeptBySeparation<R, CT, Out>
        : [H, ...KeptBySeparation<R, CT, Out>]
    : []
/** Whether the test shows that the option shares a value with the clause. */
export type SharesValue<H, CT> = [Separates<H, CT>] extends [false]
    ? true
    : false

/**
 * The members of a place that a narrow keeps: the test of the frames, on the term of each member. An
 * undecided member stays, as an undecided option does, so a later selection reads each member that the
 * run time keeps.
 */
export type MembersKept<F, CT, Out extends boolean> = F extends {
    readonly spec: infer S
    readonly rest: infer R
}
    ? KeptBySeparation<[[ObjectTermOf<S, R>, []]], CT, Out> extends []
        ? never
        : F
    : F

export type NarrowFrames<
    Fs,
    CT,
    Out extends boolean = true,
> = Fs extends unknown[] ? NarrowEach<Fs, CT, Out> : 'refused'
type NarrowEach<Fs, CT, Out extends boolean> = Fs extends [
    [infer T, infer Env extends unknown[]],
    ...infer R,
]
    ? [
          ...PlaceOf<KeptBySeparation<OptionsOf<Norm<T, Env>>, CT, Out>>,
          ...NarrowEach<R, CT, Out>,
      ]
    : []
/**
 * **A narrow keeps one frame of the place**: the union of the kept options, as at run time. One kept
 * option keeps the union too, so an option that is a union stays one option of a second narrow.
 */
type PlaceOf<Ks> = Ks extends [[unknown, infer Env], ...unknown[]]
    ? [
          [
              [
                  'union',
                  {
                      [I in keyof Ks]: Ks[I] extends [infer T, unknown]
                          ? T
                          : never
                  },
              ],
              Env,
          ],
      ]
    : Ks

export type HoldsFree<Fs> = Fs extends unknown[]
    ? [
          Extract<
              {
                  [I in keyof Fs]: Fs[I] extends [
                      infer T,
                      infer Env extends unknown[],
                  ]
                      ? Unbound<OptionsOf<Norm<T, Env>>[number]>
                      : never
              }[number],
              [['ref', unknown], unknown]
          >,
      ] extends [never]
        ? false
        : true
    : true

type Unbound<O> = O extends [['ref', infer N], infer Env]
    ? Lookup<Env, N> extends ['some', unknown, unknown]
        ? never
        : O
    : never
