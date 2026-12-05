/*
 * **The selector of `at`, read from the term of a codec.** The walk of a path at the type level:
 * each segment steps each frame to its children (`StepFrames`), and the frontier names a decision
 * (`KindOfFrames`). Two frames are one frame where their types are equal (`FrameSame`), with no
 * depth: the term in a type carries no closure and no fill value, so equal data is equal types.
 *
 * A term is a tuple. `['scope', D, K]` is the entry `K` of the record `D` of the terms of a scope,
 * and `['ref', N]` is a name of the scope that holds it. A frame is `[Term, Env]`: the type keeps
 * its own stack of scopes, head first, and `Lookup` resolves a name against the stack. A segment
 * is `['name', K]` or `['pos', I]`.
 */
import type {
    AttributeName,
    AttributeValue,
    Carrying,
    DynamoNumber as DynamoNumberOf,
} from './attribute'
import type { GroundKind, ground, setMember } from './term'

type Some<X> = ['some', X]
type None = ['none']

// ── μG (Lang/ScopePath.lean) at DynamoDB ──
type KindMember<K> = K extends GroundKind ? (typeof ground)[K]['member'] : never
type SetMember<M> = M extends keyof typeof setMember
    ? (typeof setMember)[M]
    : 'none'
/**
 * An entry of a scope is the model's \`ref\` where the entry reaches its own name, and its definition
 * elsewhere: the emitter prints an entry that closes no cycle as its body. So the member of an
 * entry is \`none\` on a cycle, and the member of the definition otherwise.
 */
export type StoredMember<T, Env = []> = T extends ['scope', infer D, infer K]
    ? StoredMemberEntry<D, K>
    : T extends ['ref', infer N]
      ? Lookup<Env, N> extends ['some', unknown, [['scope', infer D]]]
          ? StoredMemberEntry<D, N>
          : 'none'
      : T extends ['prim', ['base', infer K]]
        ? KindMember<K>
        : T extends ['prim', ['literal', infer K, unknown]]
          ? KindMember<K>
          : T extends ['set', infer E]
            ? StoredMember<E, Env> extends 'none'
                ? 'none'
                : SetMember<StoredMember<E, Env>>
            : T extends ['list', unknown, unknown, unknown]
              ? 'L'
              : T extends ['held', unknown, infer I, unknown, unknown, unknown]
                ? StoredMember<I, Env>
                : T extends ['refine', infer I, ...unknown[]]
                  ? StoredMember<I, Env>
                  : T extends ['legacy', infer I, infer F]
                    ? Unanimous<[StoredMember<I, Env>, StoredMember<F, Env>]>
                    : T extends ['object', unknown]
                      ? 'M'
                      : T extends ['union', infer Os]
                        ? Unanimous<StoredMemberList<Os, Env>>
                        : 'none'
type StoredMemberList<Os, Env> = Os extends [infer H, ...infer R]
    ? [StoredMember<H, Env>, ...StoredMemberList<R, Env>]
    : []
type StoredMemberEntry<D, K> = K extends Reached<
    D,
    VarsOf<D[K & keyof D]>,
    never
>
    ? 'none'
    : StoredMember<D[K & keyof D], [['scope', D]]>
/** The names that a term reads and that no scope inside the term binds. */
type VarsOf<T> = T extends ['ref', infer N]
    ? N
    : T extends ['scope', unknown, unknown]
      ? never
      : T extends readonly unknown[]
        ? VarsOf<T[number]>
        : T extends object
          ? VarsOf<T[keyof T]>
          : never
/** The names of \`D\` that the names \`New\` reach, through the definitions of \`D\`. */
type Reached<D, New, Seen> = [Exclude<New, Seen>] extends [never]
    ? Seen
    : Reached<
          D,
          VarsOf<D[Exclude<New, Seen> & keyof D]>,
          Seen | (New & keyof D)
      >

// ── a wall reaches no cycle ──
/** The scope terms that a term holds, at any depth. */
type ScopesOf<T> = T extends ['scope', unknown, unknown]
    ? T
    : T extends readonly unknown[]
      ? ScopesOf<T[number]>
      : T extends object
        ? ScopesOf<T[keyof T]>
        : never
/**
 * The entries on a cycle that the names \`New\` of \`D\` reach, and the entries on a cycle of each
 * earlier scope that a reached definition holds. An entry is on a cycle where it reaches its own
 * name. A record with an index signature is the erased scope, and holds no cycle that the type reads.
 */
type CyclesFrom<D, New> = string extends keyof D
    ? never
    : CyclesAmong<D, Reached<D, New, never> & keyof D>
type CyclesAmong<D, R extends keyof D> = R extends unknown
    ? R extends Reached<D, VarsOf<D[R]>, never>
        ? R
        : CycleEntryOf<D[R]>
    : never
/** **The entries on a cycle that a term reaches**, through each scope term that the term holds. */
export type CycleEntryOf<T> = ScopesOf<T> extends infer S
    ? S extends ['scope', infer D, infer K]
        ? CyclesFrom<D, K>
        : never
    : never
/** The argument of each wall that a term holds, at any depth, above each scope term. */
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
/** The entries on a cycle of the scope \`D\` that a wall of the definition \`T\` reads through a \`ref\`. */
export type ScopeWallCycle<D, T> = CyclesFrom<D, VarsOf<WallArgsOf<T>>>
/** `unanimous`: the first member when every member equals it (`none` included), else `none`. */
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
/** Whether two types are mutually assignable. */
export type Same<A, B> = [A] extends [B]
    ? [B] extends [A]
        ? true
        : false
    : false

// ── the segment, and the store's refusal (`Seg.member`, `apartG`) ──
type SegMember<S> = S extends ['name', unknown] ? 'M' : 'L'
type ApartAt<S, T, Env> = StoredMember<T, Env> extends 'none'
    ? false
    : [StoredMember<T, Env>] extends [SegMember<S>]
      ? false
      : true
type ApartOr<S, T, Env> = ApartAt<S, T, Env> extends true ? Some<[]> : None

// ── the body (`slotAtG`) ──
export type Block<W> = W extends ['some', infer T] ? T : ['never']
export type SlotAt<F, W, N> = N extends keyof F ? F[N] : ['optional', Block<W>]
type SlotTerm<S> = S extends [
    'req' | 'optional' | 'undefinable' | 'fill',
    infer T,
]
    ? T
    : never

// ── `listChildG` ──
type At<L, I, C extends unknown[] = []> = L extends [infer H, ...infer R]
    ? C['length'] extends I
        ? Some<H>
        : At<R, I, [...C, 0]>
    : None
type ListChild<Pre, Sp, Suf, I> = At<Pre, I> extends ['some', infer T]
    ? Some<T>
    : Suf extends []
      ? Sp extends ['some', infer T]
          ? Some<T>
          : Some<['never']>
      : None

/**
 * The scope of the name `N` in the stack, and the stack under it (`env[i]?`, `env.drop (i + 1)`).
 * A scope `['scope', D]` binds each name of the record `D`. The name `N` reads the definition
 * `D[N]`, by one lookup in `D`, under the scope alone: a scope is closed.
 */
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

/**
 * A chain of names reads each entry of a scope at most one time. `Seen` holds the entries that the
 * chain read, as `['entry', D, K]`. An entry that `Seen` holds again closes a cycle that holds no
 * container, and the chain stops there.
 */
type Listed<P, A> = A extends [infer Q, ...infer R]
    ? FrameSame<P, Q> extends true
        ? true
        : Listed<P, R>
    : false

/**
 * **One frame for one entry.** An entry of a scope, or a `ref` that a scope binds, is the frame
 * of the definition of the entry, under the scope alone. So two paths to one entry give one frame,
 * as two paths to one term object give one term.
 *
 * A reader that goes into the options of a union reads each option under the scope stack of the
 * frame that holds the union, and not under an empty stack.
 */
export type Norm<T, Env, Seen extends unknown[] = []> = EntryOf<
    T,
    Env
> extends ['some', infer E, infer M, infer ME]
    ? Listed<E, Seen> extends true
        ? [T, Env]
        : Norm<M, ME, [E, ...Seen]>
    : [T, Env]

/**
 * **The node that a term names**: the term, or the definition at the end of its chain of entries
 * and names, under the scope that binds each name. A former that inspects an argument reads this.
 */
export type NodeOf<T> = Norm<T, []>[0]

/**
 * **Whether a term holds no value**, the type of `holdsNoValue`: `never`, a union whose every
 * option holds no value, and a `held`, a `refine` or a `legacy` whose inner term holds no value,
 * each read at the node that a name names. An array of options with no fixed length decides
 * nothing. A repeated entry closes a cycle with no container, which the guard refuses, and holds a
 * value. `Env` is the scope that binds the names of `T`: a term that a walk reached inside a scope
 * reads its names there.
 *
 * **The type reads one level, and is exact at each accepted codec.** `holdsNoValue` reads the
 * least fixed point. The two differ at a list or an object that has a part that holds no value,
 * and the judgment refuses each such list and object where it is built. So a node that holds no
 * value is a bottom form, and the one level reads it.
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

// ── `childG`, `joinAll`, `childN`, `GFrame.child` ──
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

// ── `Term.at`, one segment ──
type MapChild<S, Fs> = Fs extends [infer F, ...infer R]
    ? FrameChild<S, F> extends ['some', infer A extends unknown[]]
        ? MapChild<S, R> extends ['some', infer B extends unknown[]]
            ? Some<[...A, ...B]>
            : None
        : None
    : Some<[]>
// ── `pathHeadC`, `frameNeverC` ──
type FrameNever<F> = F extends [infer T, infer Env]
    ? Norm<T, Env> extends [['never'], unknown]
        ? true
        : false
    : false

/** `frameSameC`: one datum at each position, as an exact type equality. */
type FrameSame<F, G> = (<X>() => X extends F ? 1 : 2) extends <
    X,
>() => X extends G ? 1 : 2
    ? true
    : false

/**
 * The child terms of a node that the walks of a caller function and of a read widening share: the
 * options of a union, the element of a set, the positions of a list and the fields and the rest of an
 * object. `never` where the node has no child. The run time reads the same children with `reaches`.
 */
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
 * **Whether a term holds a function of the caller** at any depth: a `held` of a caller's adapter, a
 * `refine` or a `legacy`. The run time tells two such functions apart by object identity, which no
 * type carries. A `ref` is one entry in one scope, so a `ref` holds no function of its own. A
 * library adapter reads through to its inner term.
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

/**
 * **Whether a term reaches a `legacy`** at any depth, the type of `widensRead`. The walk reads
 * through a `held` on both sides and through a `refine`. A `ref` is no node here: the term names an
 * entry that the type cannot read, so the answer is `false` where the run time reads the entry.
 */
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

/**
 * **Whether the node of a term, read through each `refine`, is a `legacy`**, the type of
 * `isLegacyElement`. A `ref` is no node here, and the entry of a scope is read as its term.
 */
export type IsLegacyElement<T> = T extends ['legacy', unknown, unknown]
    ? true
    : T extends ['scope', infer D, infer K]
      ? IsLegacyElement<D[K & keyof D]>
      : T extends ['refine', infer I, ...unknown[]]
        ? IsLegacyElement<I>
        : false

/**
 * **Whether a term owns the null point**, the type of `ownsNullOf`: `true`, `false`, or `'unknown'`
 * where no term decides it. A `legacy` and a `held` that does not exclude null on both sides are
 * unknown, because the answer lies in a function of the caller. A `ref` is no node here, so it
 * answers `false`, and the caller reads the free names for the open case.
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

/*
 * A node of the selector holds the frames of `Term.at` at its path, or `'refused'` where the store
 * refuses the path. The node offers a name that some head declares, an open name where a head
 * holds a rest or an opaque term, and a position where a head is a list. The decision at the node
 * is `pathKindC` of its frames.
 */

/** The frames one segment down, or `'refused'`. */
export type StepFrames<S, Fs> = Fs extends unknown[]
    ? MapChild<S, Fs> extends ['some', infer G]
        ? G
        : 'refused'
    : 'refused'

/** `pathKindC` of the frames of a node. */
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

/** The first frame of a node: the frame that a resolved path reads. */
export type FirstFrame<Fs> = Fs extends [infer F, ...unknown[]] ? F : never

/**
 * **The attribute that the codec at a frame writes**: the member that `μG` answers, as the one
 * attribute of that member. Where `μG` answers no member, the attribute is the union of the
 * attributes of the options, and the wide `AttributeValue` where an option has no member that the
 * type computes: `opaque`, a cycle with no container, a set whose element has no member.
 */
export type EncodedFrame<F> = F extends [infer T, infer Env]
    ? MembersAt<T, Env, []> extends infer M
        ? 'wide' extends M
            ? AttributeValue
            : Carrying<M & AttributeName>
        : never
    : AttributeValue
/**
 * The members that a term writes, or `'wide'`: a name, an entry, a wall and a refinement write
 * what the term under them writes, a union writes what its options write, and `never` writes
 * nothing.
 */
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

/**
 * The decoded type of the codec at a frame, as a function of the term. An adapter of a caller
 * decodes to the decoded type of its outer term. A refinement decodes to the type that its
 * predicate proves, and to the decoded type of its inner term where the predicate proves nothing.
 */
export type DecodeFrame<F> = F extends [infer T, infer Env extends unknown[]]
    ? DecodeT<T, Env>
    : never
/** The decoded type of a closed term, as of an entry of a scope. */
export type DecodeTerm<T> = DecodeT<T, []>
/*
 * `Seen` holds the entries that a chain of names with no list and no object between them read. A
 * guarded recursion starts a new chain at its container, where the decoded type is lazy. An
 * unguarded scope, which the run time refuses, decodes to `never` and does not recurse without end.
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
 * An empty half is no `{}`. A `{}` in the intersection makes an object of optional names
 * no weak type, and a weak type is what keeps two members of a union apart.
 */
/** The value of a name: an `undefinable` name stays present and can hold `undefined`. */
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
              // the index admits the declared fields too, as `DerivedItem` does
              readonly [name: string]:
                  | DecodeT<R, Env>
                  | {
                        [K in keyof Fd]: SlotValue<Fd[K], Env>
                    }[keyof Fd]
                  | ([OptNames<Fd>] extends [never] ? never : undefined)
          }
        : unknown)

/*
 * **The clause of `narrow`, read on the terms**, as the walk of `at` reads it. A frame gives the
 * options of its union, or itself, through names. The frames of the narrowed node are the options
 * that the clause keeps ({@link Separates}).
 */
type OptionsOf<F> = F extends [['union', infer Os extends unknown[]], infer Env]
    ? { [I in keyof Os]: [Os[I], Env] }
    : [F]

/*
 * **The graph decision of `narrow`, read on the terms**: the model's `Scoped.disjoint` at the
 * stored views of the clause and of an option, as `narrowAcross` reads it. The left operand is the
 * clause, and the right operand is the option. A `held` reads its inner term, an older reader on
 * the left reads any attribute, an older reader on the right is apart where both its terms are apart, as a union is, and a `fill` slot is optional. Below a guard a pair of entries is assumed apart
 * while the walk compares the two bodies: `A` holds the assumed pairs. `false` states nothing.
 * Two list shapes with no spread are ported ({@link ListApart}). A list with a spread reads as not apart.
 */
/** An entry of a scope, as `['entry', D, K]` with its body and scope stack, or `None`. */
type EntryOf<T, Env> = T extends ['scope', infer D, infer K]
    ? ['some', ['entry', D, K], D[K & keyof D], [['scope', D]]]
    : T extends ['ref', infer N]
      ? Lookup<Env, N> extends ['some', infer M, [['scope', infer D]]]
          ? ['some', ['entry', D, N], M, [['scope', D]]]
          : None
      : None
export type ApartG<L, LE, R, RE, A extends unknown[]> = RowG<L, LE, R, RE, A>
type RowG<L, LE, R, RE, A extends unknown[]> = EntryOf<L, LE> extends [
    'some',
    unknown,
    infer M,
    infer ME,
]
    ? ApartG<M, ME, R, RE, A>
    : L extends ['ref', unknown]
      ? RightG<L, LE, R, RE, A, ['none']>
      : L extends ['never']
        ? true
        : L extends ['held', unknown, infer I, ...unknown[]]
          ? RowG<I, LE, R, RE, A>
          : L extends ['refine', infer I, ...unknown[]]
            ? RowG<I, LE, R, RE, A>
            : L extends ['legacy', unknown, unknown] | ['opaq']
              ? RightG<L, LE, R, RE, A, ['none']>
              : L extends ['union', infer Os extends unknown[]]
                ? false extends {
                      [I in keyof Os]: RowG<Os[I], LE, R, RE, A>
                  }[number]
                    ? false
                    : true
                : L extends ['prim', infer G]
                  ? RightG<L, LE, R, RE, A, ['prim', G]>
                  : L extends ['set', infer E]
                    ? RightG<L, LE, R, RE, A, ['set', E, LE]>
                    : L extends ['list', infer LP, infer LS, infer LU]
                      ? RightG<L, LE, R, RE, A, ['list', LP, LS, LU, LE]>
                      : L extends ['object', ['mk', infer CF, infer CW]]
                        ? RightG<L, LE, R, RE, A, ['obj', CF, CW, LE]>
                        : false
/** The rows of the right operand alone (`rightC`), then the family `Fam` of the left row. */
type RightG<L, LE, R, RE, A extends unknown[], Fam> = EntryOf<R, RE> extends [
    'some',
    unknown,
    infer M,
    infer ME,
]
    ? ApartG<L, LE, M, ME, A>
    : R extends ['ref', unknown]
      ? false
      : R extends ['never']
        ? true
        : R extends ['held', unknown, infer I, ...unknown[]]
          ? RightG<L, LE, I, RE, A, Fam>
          : R extends ['refine', infer I, ...unknown[]]
            ? RightG<L, LE, I, RE, A, Fam>
            : R extends ['union', infer Os extends unknown[]]
              ? false extends {
                    [I in keyof Os]: RightG<L, LE, Os[I], RE, A, Fam>
                }[number]
                  ? false
                  : true
              : R extends ['legacy', infer I, infer F]
                ? false extends
                      | RightG<L, LE, I, RE, A, Fam>
                      | RightG<L, LE, F, RE, A, Fam>
                    ? false
                    : true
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
              ? true extends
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
                  ? true
                  : false
              : R extends
                      | ['prim', unknown]
                      | ['set', unknown]
                      | ['list', unknown, unknown, unknown]
                ? true
                : false
          : false
/**
 * **Two list shapes** (`listRowG`): one position is apart in the aligned rows at each common
 * length. Two lists with no spread have one length each. Two lengths that differ share no row, so
 * the lists are apart, and two equal lengths are apart where one position pair is apart. A spread
 * on either side shares rows at many lengths, and the type answers `false` there: not apart.
 */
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
            ? ZipApart<[...P, ...U], LE, [...Q, ...V], RE, A>
            : true
        : false
    : false
type ZipApart<Xs, XE, Ys, YE, A extends unknown[]> = Xs extends [
    infer X,
    ...infer XR,
]
    ? Ys extends [infer Y, ...infer YR]
        ? PairG<X, XE, Y, YE, A> extends true
            ? true
            : ZipApart<XR, XE, YR, YE, A>
        : false
    : false
/** Whether a slot holds its name in the stored view: `req` only, as a `fill` may lack it. */
type IsReqT<S> = S extends ['req', unknown] ? true : false
/** `pairX`: a pair of entries already assumed is apart, a new pair is assumed, and any other pair runs the row at the same fuel. */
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
/** `primsApart`: two kinds, or two literals of one kind with two texts. Bytes are not compared. */
type PrimsApartT<G, G2> = G extends ['base' | 'literal', infer K, ...unknown[]]
    ? G2 extends ['base' | 'literal', infer K2, ...unknown[]]
        ? Same<K, K2> extends true
            ? G extends ['literal', unknown, infer V]
                ? G2 extends ['literal', unknown, infer V2]
                    ? K extends 'binary'
                        ? false
                        : string extends V | V2
                          ? false
                          : FrameSame<V, V2> extends true
                            ? false
                            : true
                    : false
                : false
            : true
        : false
    : false
/**
 * A term of a pattern, open at every object, as `opened` reads a pattern at run time: an object
 * without a declared rest holds `opaque` at every undeclared name, and the opening reads through
 * a union, a list, a `held`, an older reading and each entry of a scope. It stops at a set and at a
 * refinement. A `ref` stays a name, and the entry that the scope binds to the name is open.
 */
export type OpenT<T> = T extends ['object', ['mk', infer F, infer W]]
    ? [
          'object',
          [
              'mk',
              {
                  [K in keyof F]: F[K] extends [infer M, infer S]
                      ? [M, OpenT<S>]
                      : F[K]
              },
              W extends ['some', infer R]
                  ? ['some', OpenT<R>]
                  : ['some', ['opaq']],
          ],
      ]
    : T extends ['union', infer Os]
      ? ['union', { [I in keyof Os]: OpenT<Os[I]> }]
      : T extends ['list', infer Pre, infer Sp, infer Suf]
        ? [
              'list',
              { [I in keyof Pre]: OpenT<Pre[I]> },
              Sp extends ['some', infer S] ? ['some', OpenT<S>] : Sp,
              { [I in keyof Suf]: OpenT<Suf[I]> },
          ]
        : T extends ['held', infer S, infer I, ...infer R]
          ? ['held', S, OpenT<I>, ...R]
          : T extends ['legacy', infer I, infer F]
            ? ['legacy', OpenT<I>, OpenT<F>]
            : T extends ['scope', infer D, infer K]
              ? ['scope', { [N in keyof D]: OpenT<D[N]> }, K]
              : T

/** The clause as a term: each key required at the open term of its codec, and an opaque block. */
type ClauseT<CT> = [
    'object',
    ['mk', { [K in keyof CT]: ['req', OpenT<CT[K]>] }, ['some', ['opaq']]],
]

/** Whether the clause separates an option. `CT` holds the term of the codec at each key. */
type Separates<H, CT> = H extends [infer T0, infer E0 extends unknown[]]
    ? ApartG<ClauseT<CT>, [], T0, E0, []>
    : false
type KeptOptions<Hs, CT> = Hs extends [infer H, ...infer R]
    ? Separates<H, CT> extends true
        ? KeptOptions<R, CT>
        : [H, ...KeptOptions<R, CT>]
    : []

/**
 * The frames of a node after `narrow`, or `'refused'`: the options that the clause keeps, each one
 * a frame, as the walk of `at` carries each kept option as one codec.
 */
export type NarrowFrames<Fs, CT> = Fs extends unknown[]
    ? NarrowEach<Fs, CT>
    : 'refused'
type NarrowEach<Fs, CT> = Fs extends [
    [infer T, infer Env extends unknown[]],
    ...infer R,
]
    ? [...KeptOptions<OptionsOf<Norm<T, Env>>, CT>, ...NarrowEach<R, CT>]
    : []

/**
 * Whether an option of the frames is an unbound `ref`: a codec whose type carries no term, which a
 * clause cannot read.
 */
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

/** An option that is a `ref` that no scope of its stack binds. */
type Unbound<O> = O extends [['ref', infer N], infer Env]
    ? Lookup<Env, N> extends ['some', unknown, unknown]
        ? never
        : O
    : never
