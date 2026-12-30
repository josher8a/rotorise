import type { Marks } from './build'
import { opened } from './clause'
import type { InexactValue, IsUnion, UnionToIntersection } from './derivedItem'
import type {
    Block,
    HoldsNoValue,
    Norm,
    OpenT,
    Same,
    SlotAt,
} from './pathModel'
import { never } from './prisms'
import { alignedRows } from './scoped'
import type {
    Body,
    Field,
    ObjectTermOf,
    Order,
    RefSlot,
    SlotOf,
    Term,
    TermNode,
    TermOf,
} from './term'
import {
    absentBelow,
    alwaysWritten,
    holdsNoValue,
    isBase,
    markField,
    nodeOf,
    openBlock,
    readsRaw,
    sameAdapter,
    sameTerm,
    withDef,
} from './term'
import { own, sameLiteral } from './value'

export type IsRefine<N> = N extends ['refine', ...unknown[]] ? true : false

/**
 * `written` reads a side as declared. `open` reads a closed object's undeclared names at `opaque`,
 * and keeps a declared open block. The composition reads both sides open, as TypeScript reads `A & B`.
 */
export type MeetReading = 'written' | 'open'

/** The reading of each side of a meet, the left side first. */
type MeetReadings = readonly [MeetReading, MeetReading]

/** Both sides as declared: the reading of `below`, whose pattern side is an opened term. */
export const asWritten: MeetReadings = ['written', 'written']

export const asComposed: MeetReadings = ['open', 'open']

/** The reading of the order and of the overlap: the option as written, the pattern open. */
export const asOrdered: MeetReadings = ['written', 'open']

/** The state of one meet. `entered` holds the pairs on the walk path, each with the `ref` slot that names its meet. */
export type MeetWalk = {
    readonly readings: MeetReadings
    readonly order: Order
    readonly entered: Map<Term, Map<Term, RefSlot>>
}

export const walkAt = (readings: MeetReadings, order: Order): MeetWalk => ({
    readings,
    order,
    entered: new Map(),
})

/** The block of a body at a reading. A closed body holds nothing there as written, and states nothing there when open. */
export const blockOf = (body: Body, reading: MeetReading): Term =>
    body.rest ?? (reading === 'open' ? openBlock : never.def)

/**
 * Each name that a side declares, with the slot of each side: the declared field, or `optional` of
 * the open block. `declared` says which side declares the name.
 */
export const aligned = (
    a: Body,
    b: Body,
    [left, right]: MeetReadings,
): readonly (readonly [
    string,
    Field,
    Field,
    declared: readonly [boolean, boolean],
])[] =>
    [...new Set([...Object.keys(a.fields), ...Object.keys(b.fields)])].map(
        (name) => {
            const mine = own(a.fields, name)
            const theirs = own(b.fields, name)
            return [
                name,
                mine ?? markField('optional', blockOf(a, left)),
                theirs ?? markField('optional', blockOf(b, right)),
                [mine !== undefined, theirs !== undefined],
            ] as const
        },
    )

/** The keys of a union as a tuple, in the checker's order. No reader relies on that order. */
export type KeyTuple<U, Last = LastOf<U>> = [U] extends [never]
    ? []
    : [...KeyTuple<Exclude<U, Last>>, Last]
type LastOf<U> = UnionToIntersection<
    U extends unknown ? () => U : never
> extends () => infer R
    ? R
    : never

/**
 * The type bounds the parts at 64, and the run time at 1024. A term at the type bound has the fit
 * `'u'`, so the slice keeps the option.
 */
type PartsCap = Repeat<64>
type Repeat<
    N extends number,
    T extends readonly unknown[] = [],
> = T['length'] extends N ? T : Repeat<N, [...T, unknown]>

/**
 * `'t'` fits, and `'f'` does not. `'u'` marks a case that the type cannot decide. Each result type
 * admits that option. The pattern is open at every object.
 */
export type Fit = 't' | 'f' | 'u'
/** A codec carries its marks, which `Marks` strips. `EveryFits` takes member specs, which carry none. */
export type FitsCodec<A, P> = BelowT<
    TermOf<Marks<A>>,
    OpenT<TermOf<Marks<P>>>,
    [],
    [],
    []
>
/** The walk stops at this depth, and answers `'u'` there. The compiler fails a deeper walk with TS5115, so the bound stays below that limit. */
type BelowDepth = Repeat<14>
/**
 * Rule for rule the `below` order of the run time. `A` is the option and `P` the pattern, each under
 * its scope (`EA`, `EP`). A pair on `Seen` is below, because the order is a greatest fixed point.
 * The caller opens `P` with `OpenT`.
 */
export type BelowT<A, P, EA, EP, Seen extends readonly unknown[]> = [
    Norm<A, EA>,
    Norm<P, EP>,
] extends [[infer NA, infer EA2], [infer NP, infer EP2]]
    ? [IsRef<A>, IsRef<P>] extends [false, false]
        ? BelowStep<NA, NP, EA2, EP2, Seen>
        : SeenPair<Seen, RefKey<A, NA, EA2>, RefKey<P, NP, EP2>> extends true
          ? 't'
          : Seen extends BelowDepth
            ? 'u'
            : BelowStep<
                  NA,
                  NP,
                  EA2,
                  EP2,
                  [[RefKey<A, NA, EA2>, RefKey<P, NP, EP2>], ...Seen]
              >
    : 'u'
export type IsRef<T> = T extends ['ref', unknown] | ['scope', unknown, unknown]
    ? true
    : false
/**
 * A cycle passes through a name. The walk records a pair at a name step only, and keys a name by its
 * text and scope.
 */
type RefKey<T, N, E> = IsRef<T> extends true ? [T, E] : N
/**
 * The rules at two nodes. On equal node types the answer is `'u'`, because `Same` cannot tell one
 * codec from two equal codecs.
 */
type BelowStep<NA, NP, EA, EP, Seen extends readonly unknown[]> = BelowN<
    NA,
    NP,
    EA,
    EP,
    Seen
> extends 'f'
    ? Same<NA, NP> extends true
        ? 'u'
        : 'f'
    : BelowN<NA, NP, EA, EP, Seen>
type SeenPair<Seen extends readonly unknown[], A, P> = Seen extends readonly [
    [infer SA, infer SP],
    ...infer Rest extends readonly unknown[],
]
    ? Same<SA, A> extends true
        ? Same<SP, P> extends true
            ? true
            : SeenPair<Rest, A, P>
        : SeenPair<Rest, A, P>
    : false
type BelowN<A, P, EA, EP, Seen extends readonly unknown[]> = HoldsNoValue<
    A,
    EA
> extends true
    ? 't'
    : P extends ['opaq'] | ['raw']
      ? // the open block admits every pair, and a declared `opaque` in a meet admits a raw value
        P extends ['raw']
          ? ReadsRaw<A>
          : 't'
      : // a ref that no scope binds: the type cannot read its term
        A extends ['ref', unknown]
        ? 'u'
        : P extends ['ref', unknown]
          ? 'u'
          : A extends ['union', infer Os extends unknown[]]
            ? AllOf<
                  {
                      [I in keyof Os]: BelowT<Os[I], P, EA, EP, Seen>
                  }[number]
              >
            : // as at run time, a refinement reads its inner term before a union splits it, because
              // the split keeps a refinement as one part
              A extends ['refine', infer I, ...unknown[]]
              ? SomeOf<
                    | (P extends ['union', infer Ps extends unknown[]]
                          ? {
                                [J in keyof Ps]: BelowT<A, Ps[J], EA, EP, Seen>
                            }[number]
                          : 'f')
                    | BelowT<I, P, EA, EP, Seen>
                >
              : // as at run time, an older reading reads the join of its two terms, an option of a
                // union pattern, and the two terms of an older reading
                A extends ['legacy', infer AI, infer AF]
                ? SomeOf<
                      | AllOf<
                            | BelowT<AI, P, EA, EP, Seen>
                            | BelowT<AF, P, EA, EP, Seen>
                        >
                      | (P extends ['union', infer Ps extends unknown[]]
                            ? {
                                  [J in keyof Ps]: BelowT<
                                      A,
                                      Ps[J],
                                      EA,
                                      EP,
                                      Seen
                                  >
                              }[number]
                            : P extends ['legacy', infer I, infer F]
                              ?
                                    | AllOf<
                                          | BelowT<AI, I, EA, EP, Seen>
                                          | BelowT<AF, F, EA, EP, Seen>
                                      >
                                    | BelowT<A, I, EA, EP, Seen>
                              : 'f')
                  >
                : P extends ['union', infer Ps extends unknown[]]
                  ? JoinParts<A, PatternNodes<Ps, EP>, EP> extends infer Parts
                      ? Parts extends readonly unknown[]
                          ? AllOf<
                                {
                                    [I in keyof Parts]: SomeOf<
                                        {
                                            [J in keyof Ps]: BelowT<
                                                Parts[I],
                                                Ps[J],
                                                EA,
                                                EP,
                                                Seen
                                            >
                                        }[number]
                                    >
                                }[number]
                            >
                          : 'u'
                      : 'u'
                  : P extends ['legacy', infer I, unknown]
                    ? BelowT<A, I, EA, EP, Seen>
                    : P extends ['prim', ['literal', infer PK, infer PV]]
                      ? A extends ['prim', ['literal', infer AK, infer AV]]
                          ? Same<AK, PK> extends true
                              ? BelowLiteral<AV, PV>
                              : 'f'
                          : 'f'
                      : BelowShape<A, P, EA, EP, Seen>
/**
 * Whether a term reads each row as its raw value, as `readsRaw` reads it at run time. The term is
 * open, so `['opaq']` is an open block, and `['raw']` is a declared `opaque`. The type reads no target
 * of a name, so it cannot decide there.
 */
type ReadsRaw<T> = T extends ['raw'] | ['never'] | ['prim', unknown]
    ? 't'
    : T extends ['opaq'] | ['held', ...unknown[]]
      ? 'f'
      : T extends ['legacy', infer I, infer F]
        ? AllOf<ReadsRaw<I> | ReadsRaw<F>>
        : T extends ['refine' | 'set', infer I, ...unknown[]]
          ? ReadsRaw<I>
          : T extends ['union', infer Os extends unknown[]]
            ? AllOf<ReadsRaw<Os[number]>>
            : T extends [
                    'list',
                    infer Pre extends unknown[],
                    infer Sp,
                    infer Suf extends unknown[],
                ]
              ? AllOf<
                    | ReadsRaw<Pre[number] | Suf[number]>
                    | (Sp extends ['some', infer E] ? ReadsRaw<E> : 't')
                >
              : T extends ['object', ['mk', infer F, ['some', infer W]]]
                ? AllOf<
                      | ReadsRaw<W>
                      | {
                            [K in keyof F]: F[K] extends [
                                'req' | 'optional',
                                infer S,
                            ]
                                ? ReadsRaw<S>
                                : 'f'
                        }[keyof F]
                  >
                : 'u'
type SomeOf<U extends Fit> = 't' extends U ? 't' : 'u' extends U ? 'u' : 'f'
export type AllOf<U extends Fit> = 'f' extends U
    ? 'f'
    : 'u' extends U
      ? 'u'
      : 't'
/** A literal whose value type is not one value gives `'u'`, or `'f'` where the value types are disjoint. */
type BelowLiteral<AV, PV> = true extends InexactValue<AV> | InexactValue<PV>
    ? [AV & PV] extends [never]
        ? 'f'
        : 'u'
    : [AV] extends [PV]
      ? 't'
      : 'f'
type BelowShape<A, P, EA, EP, Seen extends readonly unknown[]> = P extends [
    'object',
    ['mk', infer PF, infer PW],
]
    ? A extends ['object', ['mk', infer AF, infer AW]]
        ? AllOf<
              | {
                    [K in keyof AF | keyof PF]: BelowSlot<
                        SlotAt<AF, AW, K>,
                        SlotAt<PF, PW, K>,
                        EA,
                        EP,
                        Seen
                    >
                }[keyof AF | keyof PF]
              | BelowT<Block<AW>, Block<PW>, EA, EP, Seen>
          >
        : 'f'
    : P extends [
            'list',
            infer PP extends unknown[],
            infer PS,
            infer PU extends unknown[],
        ]
      ? A extends [
            'list',
            infer AP extends unknown[],
            infer AS,
            infer AU extends unknown[],
        ]
          ? BelowList<AP, AS, AU, PP, PS, PU, EA, EP, Seen>
          : 'f'
      : P extends [
              'held',
              unknown,
              infer PI,
              unknown,
              [infer PG, unknown],
              ...unknown[],
          ]
        ? A extends [
              'held',
              unknown,
              infer AI,
              unknown,
              [infer AG, unknown],
              ...unknown[],
          ]
            ? Same<AG, PG> extends true
                ? BelowT<AI, PI, EA, EP, Seen> extends infer F extends Fit
                    ? // a caller's adapter: the type cannot tell two adapters apart, so the inner
                      // terms can refuse the fit and cannot grant it
                      [AG, F] extends [['caller'], 't']
                        ? 'u'
                        : F
                    : 'u'
                : 'f'
            : 'f'
        : P extends ['set', infer PE]
          ? A extends ['set', infer AE]
              ? BelowT<AE, PE, EA, EP, Seen>
              : 'f'
          : A extends ['prim', ['literal', infer K, unknown]]
            ? P extends ['prim', ['base', K]]
                ? 't'
                : 'f'
            : A extends ['prim', ['base', infer K]]
              ? P extends ['prim', ['base', K]]
                  ? 't'
                  : 'f'
              : 'f'
/** The type level encodes the `value` order only, so a `fill` slot reads as `req`: a fill value counts no absent row. */
type BelowSlot<M, W, EA, EP, Seen extends readonly unknown[]> = [M, W] extends [
    [infer MM extends string, infer MT],
    [infer WM extends string, infer WT],
]
    ? AllOf<
          | AbsentBelow<
                MM extends 'fill' ? 'req' : MM,
                WM extends 'fill' ? 'req' : WM
            >
          | BelowT<MT, WT, EA, EP, Seen>
      >
    : 'u'
export type SlotMarkOf<F> = SlotOf<F> extends [infer M extends string, unknown]
    ? M extends 'fill'
        ? 'req'
        : M
    : never
export type AbsentBelow<M extends string, W extends string> = W extends 'req'
    ? M extends 'req'
        ? 't'
        : 'f'
    : W extends 'undefinable'
      ? M extends 'req' | 'undefinable'
          ? 't'
          : 'f'
      : 't'
/**
 * Two lists compare at each length that the option writes, as `alignedRows` aligns them. The lengths up
 * to one past the excess of the pattern reach each pair of positions.
 */
type BelowList<
    AP extends unknown[],
    AS,
    AU extends unknown[],
    PP extends unknown[],
    PS,
    PU extends unknown[],
    EA,
    EP,
    Seen extends readonly unknown[],
> = AllOf<
    AS extends ['some', infer S]
        ? BelowLengths<
              AP,
              S,
              AU,
              [unknown, ...Excess<PP, AP>, ...Excess<PU, AU>],
              PP,
              PS,
              PU,
              EA,
              EP,
              Seen
          >
        : BelowRow<[...AP, ...AU], PP, PS, PU, EA, EP, Seen>
>
/** The elements of `X` past the length of `Y`. */
type Excess<X extends unknown[], Y extends unknown[]> = X extends [
    unknown,
    ...infer XR,
]
    ? Y extends [unknown, ...infer YR]
        ? Excess<XR, YR>
        : X
    : []
/** The row with no spread element, then one row more for each element of `More`. */
type BelowLengths<
    AP extends unknown[],
    S,
    AU extends unknown[],
    More extends unknown[],
    PP extends unknown[],
    PS,
    PU extends unknown[],
    EA,
    EP,
    Seen extends readonly unknown[],
> =
    | BelowRow<[...AP, ...AU], PP, PS, PU, EA, EP, Seen>
    | (More extends [unknown, ...infer Fewer]
          ? BelowLengths<[...AP, S], S, AU, Fewer, PP, PS, PU, EA, EP, Seen>
          : never)
/** The fit of a fixed row: the prefix from the start, the suffix from the end, then the spread, or no element more. */
type BelowRow<
    Xs extends unknown[],
    PP extends unknown[],
    PS,
    PU extends unknown[],
    EA,
    EP,
    Seen extends readonly unknown[],
> = PP extends [infer P, ...infer PR]
    ? Xs extends [infer X, ...infer XR]
        ? BelowT<X, P, EA, EP, Seen> | BelowRow<XR, PR, PS, PU, EA, EP, Seen>
        : 'f'
    : PU extends [...infer PR, infer P]
      ? Xs extends [...infer XR, infer X]
          ? BelowT<X, P, EA, EP, Seen> | BelowRow<XR, [], PS, PR, EA, EP, Seen>
          : 'f'
      : PS extends ['some', infer E]
        ? { [I in keyof Xs]: BelowT<Xs[I], E, EA, EP, Seen> }[number]
        : Xs extends []
          ? never
          : 'f'
export type PatternNodes<Ps extends readonly unknown[], EP> = {
    [I in keyof Ps]: Norm<Ps[I], EP> extends [infer N, infer E]
        ? N extends ['union', infer Os extends readonly unknown[]]
            ? PatternNodes<Os, E>
            : N
        : never
}[number]
/** A split at a name that no pattern option declares changes no fit, because the pattern is open there. */
export type JoinParts<A, Ps, EP> = A extends [
    'union',
    infer Os extends readonly unknown[],
]
    ? FlatParts<Os, Ps, EP>
    : A extends ['prim', ['base', 'boolean']]
      ? [
            ['prim', ['literal', 'boolean', true]],
            ['prim', ['literal', 'boolean', false]],
        ]
      : A extends ['object', ['mk', infer F, infer W]]
        ? ObjectParts<
              F,
              W,
              KeyTuple<
                  Ps extends ['object', ['mk', infer PF, unknown]]
                      ? keyof PF
                      : never
              >,
              Ps,
              EP,
              [Record<never, never>]
          >
        : A extends [
                'list',
                infer Pre extends readonly unknown[],
                infer Sp,
                infer Suf extends readonly unknown[],
            ]
          ? ListParts<Pre, Sp, Suf, PatternElems<Ps, EP>, EP>
          : [A]
type FlatParts<Os extends readonly unknown[], Ps, EP> = Os extends readonly [
    infer H,
    ...infer R extends readonly unknown[],
]
    ? JoinParts<H, Ps, EP> extends infer HP extends readonly unknown[]
        ? FlatParts<R, Ps, EP> extends infer RP extends readonly unknown[]
            ? Capped<[...HP, ...RP]>
            : 'over'
        : 'over'
    : []
/** A string marks a parts list over the bound. `BelowN` reads it as `'u'`. */
type Capped<T extends readonly unknown[]> = T extends readonly [
    ...PartsCap,
    ...unknown[],
]
    ? 'over'
    : T
type ObjectParts<
    F,
    W,
    Keys extends readonly unknown[],
    Ps,
    EP,
    Rows extends readonly unknown[],
> = Keys extends readonly [infer K, ...infer Rest extends readonly unknown[]]
    ? K extends keyof F
        ? F[K] extends [infer M, infer T]
            ? JoinParts<
                  T,
                  PatternSlotNodes<Ps, K, EP>,
                  EP
              > extends infer Parts extends readonly unknown[]
                ? Capped<
                      CrossFields<Rows, K, PresenceSlots<M, Parts>>
                  > extends infer Next extends readonly unknown[]
                    ? ObjectParts<F, W, Rest, Ps, EP, Next>
                    : 'over'
                : 'over'
            : ObjectParts<F, W, Rest, Ps, EP, Rows>
        : ObjectParts<F, W, Rest, Ps, EP, Rows>
    : {
          [I in keyof Rows]: [
              'object',
              ['mk', Omit<F, keyof Rows[I]> & Rows[I], W],
          ]
      }
type CrossFields<
    Rows extends readonly unknown[],
    K,
    Slots extends readonly unknown[],
> = Rows extends readonly [infer Row, ...infer Rest extends readonly unknown[]]
    ? [
          ...{ [I in keyof Slots]: Row & { [P in K & string]: Slots[I] } },
          ...CrossFields<Rest, K, Slots>,
      ]
    : []

type PresenceSlots<M, Parts extends readonly unknown[]> = M extends
    | 'optional'
    | 'undefinable'
    ? [[M, ['never']], ...{ [I in keyof Parts]: ['req', Parts[I]] }]
    : { [I in keyof Parts]: [M, Parts[I]] }
type PatternSlotNodes<Ps, K, EP> = Ps extends [
    'object',
    ['mk', infer F, unknown],
]
    ? K extends keyof F
        ? F[K] extends [unknown, infer T]
            ? PatternNodes<[T], EP>
            : never
        : never
    : never
type PatternElems<Ps, EP> = Ps extends [
    'list',
    infer Pre extends readonly unknown[],
    infer Sp,
    infer Suf extends readonly unknown[],
]
    ? PatternNodes<
          [...Pre, ...(Sp extends ['some', infer E] ? [E] : []), ...Suf],
          EP
      >
    : never
type ListParts<
    Pre extends readonly unknown[],
    Sp,
    Suf extends readonly unknown[],
    Ps,
    EP,
> = PositionRows<Pre, Ps, EP, [[]]> extends infer PreRows extends
    readonly unknown[]
    ? PositionRows<Suf, Ps, EP, [[]]> extends infer SufRows extends
          readonly unknown[]
        ? Capped<CrossLists<PreRows, SufRows, Sp>>
        : 'over'
    : 'over'
type PositionRows<
    Items extends readonly unknown[],
    Ps,
    EP,
    Rows extends readonly unknown[],
> = Items extends readonly [infer H, ...infer R extends readonly unknown[]]
    ? JoinParts<H, Ps, EP> extends infer Parts extends readonly unknown[]
        ? Capped<CrossRows<Rows, Parts>> extends infer Next extends
              readonly unknown[]
            ? PositionRows<R, Ps, EP, Next>
            : 'over'
        : 'over'
    : Rows
type CrossRows<
    Rows extends readonly unknown[],
    Parts extends readonly unknown[],
> = Rows extends readonly [
    infer Row extends readonly unknown[],
    ...infer Rest extends readonly unknown[],
]
    ? [...{ [I in keyof Parts]: [...Row, Parts[I]] }, ...CrossRows<Rest, Parts>]
    : []
type CrossLists<
    PreRows extends readonly unknown[],
    SufRows extends readonly unknown[],
    Sp,
> = PreRows extends readonly [
    infer Pre,
    ...infer Rest extends readonly unknown[],
]
    ? [
          ...{ [I in keyof SufRows]: ['list', Pre, Sp, SufRows[I]] },
          ...CrossLists<Rest, SufRows, Sp>,
      ]
    : []

type SpecTerm<S> = ObjectTermOf<S, undefined>
type SpecsTerm<P> = true extends IsUnion<P>
    ? ['union', SpecTerms<KeyTuple<P>>]
    : SpecTerm<P>
type SpecTerms<Ps extends readonly unknown[]> = {
    [I in keyof Ps]: SpecTerm<Ps[I]>
}
export type EveryFits<A, P> = BelowT<
    SpecTerm<A>,
    OpenT<SpecsTerm<P>>,
    [],
    [],
    []
>

/** `Keep` true is the extraction: it keeps each fit but `'f'`. The exclusion keeps each fit but `'t'`. `'u'` survives both. */
export type KeepsFit<Keep extends boolean, F extends Fit> = Keep extends true
    ? F extends 'f'
        ? false
        : true
    : F extends 't'
      ? false
      : true

/**
 * The meet of `a` as written and `p` open equals `a`, up to a refinement. The host cannot read the
 * predicate of a refinement.
 */
export const fits = (a: Term, p: Term): boolean => below(a, opened(p), 'value')

/**
 * The order of the meet, on terms as they are written, on the fragment that the host decides. The
 * `relation` order compares a stored row with a decoded value. The `value` order compares decoded
 * values, and the two differ only at the absent row of a `fill` slot. `narrow`, `disjoint` and
 * `storedApart` use their own walk. A refinement on the option side reads through, because it holds
 * a part of the pairs of its inner term. The host cannot read a predicate, so no other option is below
 * a refinement of the pattern. An older reading on the pattern side reads through, because it holds
 * each pair of its current form. A pair that no rule covers is below only where the two terms are one
 * term, so the answer errs towards no fit.
 *
 * **A pair on the path of the walk is below.** The order on recursive terms is the greatest fixed point
 * of the rules, so a walk through a recursive `ref` ends.
 */
export const below = (
    a: Term,
    p: Term,
    order: Order,
    assumed: Map<Term, Set<Term>> = new Map(),
): boolean => {
    const A = nodeOf(a)
    const P = nodeOf(p)
    if (A === P) return true
    const pending = assumed.get(A) ?? new Set<Term>()
    if (pending.has(P)) return true
    assumed.set(A, pending.add(P))
    try {
        return fitsNode(A, P, order, (x, y) => below(x, y, order, assumed))
    } finally {
        pending.delete(P)
    }
}

/**
 * Splits a slot that may be absent into its absent row and its present values. This is the one place
 * that states the split: `joinParts` reads it as terms, and `underMark` writes a held part as a field.
 */
const presenceParts = (
    field: Field,
): { readonly absent?: Field; readonly present: Field } =>
    alwaysWritten(field)
        ? { present: field }
        : {
              absent: withDef(field, { kind: 'never' }),
              present: markField('req', field.def),
          }

/** The input is a declared mark that is not `req`. `undefinable` keeps its mark, and every other input becomes `optional`. */
export const underMark = (mark: Field['mark'], held: Term): Field =>
    markField(mark === 'undefinable' ? 'undefinable' : 'optional', held)

/**
 * `n` boolean fields give `2^n` parts, and the union rule walks each part against each option. A term
 * past the limit stays one part, so `fits` errs towards no fit.
 */
const PARTS_LIMIT = 1024

/**
 * The parts of the normal form in the value order: a finite join of join-prime terms. The union rule
 * of `fitsNode` needs join-prime parts, because `a ≤ ⋁ pᵢ` gives `a ≤ pᵢ` for some `i` only where `a`
 * is join-prime. A refinement, an older reading, an adapter, a `ref` and a set are one part: the host
 * cannot read the first two, and the others hold no split of their own.
 */
const joinParts = (t: Term): Term[] => {
    const product = <T>(slots: readonly T[][]): T[][] | undefined => {
        let count = 1
        for (const one of slots) {
            count *= one.length
            if (count > PARTS_LIMIT) return undefined
        }
        return slots.reduce<T[][]>(
            (rows, one) => rows.flatMap((row) => one.map((x) => [...row, x])),
            [[]],
        )
    }
    switch (t.kind) {
        case 'union':
            return t.options.flatMap(joinParts)
        case 'prim':
            return t.base === 'boolean' && t.v === undefined
                ? [true, false].map(
                      (v): Term => ({ kind: 'prim', base: 'boolean', v }),
                  )
                : [t]
        case 'object': {
            const rows = product(
                Object.entries(t.body.fields).map(([name, field]) => {
                    const { absent, present } = presenceParts(field)
                    return [
                        ...(absent === undefined ? [] : [[name, absent]]),
                        ...joinParts(present.def).map(
                            (part): [string, Field] => [
                                name,
                                { ...present, def: part },
                            ],
                        ),
                    ]
                }),
            )
            return rows === undefined
                ? [t]
                : rows.map(
                      (row): Term => ({
                          kind: 'object',
                          body: { ...t.body, fields: Object.fromEntries(row) },
                      }),
                  )
        }
        case 'list': {
            const rows = product([...t.pre, ...t.suf].map(joinParts))
            return rows === undefined
                ? [t]
                : rows.map(
                      (row): Term => ({
                          ...t,
                          pre: row.slice(0, t.pre.length),
                          suf: row.slice(t.pre.length),
                      }),
                  )
        }
        case 'ref':
        case 'set':
        case 'held':
        case 'refine':
        case 'legacy':
        case 'opaq':
        case 'never':
            return [t]
        // the arm for a kind that has no row is the build error, so a new container is split in its parts
        default:
            return t satisfies never
    }
}

const fitsNode = (
    A: Term,
    P: Term,
    order: Order,
    fits: (a: Term, p: Term) => boolean,
): boolean => {
    if (holdsNoValue(A) || P === openBlock) return true
    if (P.kind === 'opaq' && (order !== 'pairs' || readsRaw(A))) return true
    if (A.kind === 'union') return A.options.every((one) => fits(one, P))
    if (A.kind === 'refine') {
        return (
            // `sameTerm` of the two refinements over one inner term compares the predicates and no more
            (P.kind === 'refine' &&
                sameTerm({ ...A, inner: P.inner }, P) &&
                fits(A.inner, P.inner)) ||
            (P.kind === 'union' && P.options.some((one) => fits(A, one))) ||
            fits(A.inner, P)
        )
    }
    // an older reading holds the pairs of its current form and a part of the pairs of its older
    // form: it is below a join of the two, and below an older reading whose two forms hold its two
    if (A.kind === 'legacy') {
        return (
            (fits(A.inner, P) && fits(A.from, P)) ||
            (P.kind === 'union' && P.options.some((one) => fits(A, one))) ||
            (P.kind === 'legacy' &&
                ((fits(A.inner, P.inner) && fits(A.from, P.from)) ||
                    fits(A, P.inner)))
        )
    }
    if (P.kind === 'union') {
        const { options } = P
        return joinParts(A).every((part) =>
            options.some((one) => fits(part, one)),
        )
    }
    // an older reading holds each pair of its current form
    if (P.kind === 'legacy') return fits(A, P.inner)
    if (P.kind === 'prim' && P.v !== undefined) {
        return (
            A.kind === 'prim' &&
            A.v !== undefined &&
            A.base === P.base &&
            sameLiteral(A.v, P.v)
        )
    }
    if (P.kind === 'object') {
        if (A.kind !== 'object') return false
        return (
            aligned(A.body, P.body, asWritten).every(
                ([, mine, wanted]) =>
                    absentBelow(mine, wanted, order) &&
                    fits(mine.def, wanted.def),
            ) && fits(blockOf(A.body, 'written'), blockOf(P.body, 'written'))
        )
    }
    if (P.kind === 'list') {
        if (A.kind !== 'list') return false
        const arity = A.pre.length + A.suf.length
        const least = P.pre.length + P.suf.length
        return (
            (P.spread === undefined
                ? A.spread === undefined && least === arity
                : least <= arity) &&
            alignedRows(A.pre, A.spread, A.suf, P.pre, P.spread, P.suf).every(
                ([ones, others]) =>
                    ones.every((one, at) => {
                        const there = others[at]
                        return there !== undefined && fits(one, there)
                    }),
            )
        )
    }
    if (A.kind === 'held' && P.kind === 'held') {
        return sameAdapter(A, P) && fits(A.inner, P.inner)
    }
    if (A.kind === 'set' && P.kind === 'set') return fits(A.elem, P.elem)
    return A.kind === 'prim' && isBase(P, A.base)
}

export const objectMembersOf = (t: Term): readonly TermNode<'object'>[] =>
    summandsOf(t).filter(
        (node): node is TermNode<'object'> => node.kind === 'object',
    )

export type Piece = Body
export type SpecSlice = {
    readonly keep: readonly Piece[]
    readonly rest: readonly Piece[]
}

/**
 * The nodes that the nested unions of `t` hold, each read through its `ref`s. A chain of `ref`s that
 * names no node gives none.
 */
export const summandsOf = (t: Term): readonly Term[] => {
    const node = nodeOf(t)
    return node.kind === 'union' ? node.options.flatMap(summandsOf) : [node]
}
