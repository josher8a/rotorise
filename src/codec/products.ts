import type { ErrorMessage } from '../utils'
import type { AttributeValue, L } from './attribute'
import type {
    AnyCodec,
    AnySpread,
    AttributeCodec,
    AttributeOf,
    Decoded,
    Free,
    FreeOf,
    IsNeverSlot,
    ListTermOf,
    SetAttribute,
} from './build'
import { codecOfPair, codecOfTerm } from './capabilities'
import {
    judgedBy,
    judgeList,
    judgeSet,
    listPair,
    pairOfCodec,
    setPair,
    termOf,
} from './denote'
import type { IsLegacyElement, StoredMember, WidensRead } from './pathModel'
import { CodecError } from './result'
import type {
    ElementMark,
    markedCodec,
    PositionsMark,
    positionsMarker,
    Term,
    TermMark,
    TermNode,
    TermOf,
} from './term'

type ListTerm = TermNode<'list'>

export type FixedElements<C> = C extends {
    readonly [positionsMarker]?: infer Cs extends readonly unknown[]
}
    ? true extends HasSpreadIn<Cs>
        ? never
        : Cs
    : never
/** The run time reads the same positions: `pre` of the term. */
export type LeadingElements<C> = C extends {
    readonly [positionsMarker]?: infer Cs extends readonly unknown[]
}
    ? Leading<Cs>
    : never
type Leading<Cs extends readonly unknown[]> = Cs extends readonly [
    infer Head,
    ...infer Tail,
]
    ? Head extends AnySpread
        ? []
        : [Head, ...Leading<Tail>]
    : []
type HasSpreadIn<Cs extends readonly unknown[]> = Cs[number] extends infer E
    ? E extends AnySpread
        ? true
        : false
    : false

/**
 * A `never` element is admitted. The spread is not a slot, so the empty list is a value.
 */
export const array = <const C extends AnyCodec>(element: C): ArrayOver<C> => {
    type T = Decoded<C>
    const def: ListTerm = {
        kind: 'list',
        pre: [],
        spread: termOf(element),
        suf: [],
    }
    // the judgment and the pair come from the kind alone, so a bundle of `array` holds no switch
    // over the other kinds
    judgedBy(def, judgeList(def))
    return codecOfPair<readonly T[], L<AttributeOf<C>>>(
        def,
        listPair([], pairOfCodec(element), []),
    )
}

/** A scope rebuilds this codec below a `ref`. */
export type ArrayOver<C extends AnyCodec> = AttributeCodec<
    readonly Decoded<C>[],
    L<AttributeOf<C>>
> &
    TermMark<['list', [], ['some', TermOf<C>], []]> &
    Free<FreeOf<C>> &
    ElementMark<C>

/**
 * The spread is not asked: it is not a slot. A value of exactly the declared length omits every
 * spread position.
 */
type ListNeverSlot<Cs extends readonly unknown[]> = Cs extends readonly [
    infer H,
    ...infer T extends readonly unknown[],
]
    ? H extends AnySpread
        ? ListNeverSlot<T>
        : IsNeverSlot<H> extends true
          ? true
          : ListNeverSlot<T>
    : false

/**
 * The host refuses a declared position of `never`. A position that nothing fills makes the list
 * unconstructible, and `never` already names that term. Two spellings, one a trap, is the shape a
 * constructor should not have.
 */
type NoNeverSlot<Cs extends readonly unknown[]> = ListNeverSlot<Cs> extends true
    ? ErrorMessage<'[list] a declared position is `never`, so nothing fills it and the list holds no value at all. Use `never` itself if that is what you meant'>
    : unknown

export const list = <const Cs extends readonly (AnyCodec | AnySpread)[]>(
    // asked of the union of the elements, not mapped per position: one instantiation. The
    // diagnostic lands on the call either way.
    ...elements: Cs & SpreadOnce<Cs> & NoNeverSlot<Cs>
): ListCodec<Cs> => {
    const all = elements

    /**
     * `SpreadOnce` refuses a second spread in the type, and a cast defeats the type. Without this
     * check, the second spread reads as a fixed element.
     */
    const spreads = all.filter(isSpread)
    if (spreads.length > 1) {
        throw new CodecError(
            'a list has at most one spread, and this one has ' +
                `${spreads.length} — the positions after the spread are fixed elements`,
        )
    }

    const at = all.findIndex(isSpread)
    // `findIndex` carries no guard, so the cast is needed (TS2339). The check above refuses a second
    // spread, so the two slices below hold no spread (TS2345).
    const marked = at === -1 ? undefined : (all[at] as AnySpread)

    const pre = (at === -1 ? all : all.slice(0, at)) as readonly AnyCodec[]
    const suf = (at === -1 ? [] : all.slice(at + 1)) as readonly AnyCodec[]
    const def: ListTerm = {
        kind: 'list',
        pre: pre.map(termOf),
        ...(marked ? { spread: marked.def } : {}),
        suf: suf.map(termOf),
    }
    judgedBy(def, judgeList(def))
    return codecOfPair(
        def,
        listPair(
            pre.map(pairOfCodec),
            marked && pairOfCodec(codecOfTerm(marked.def)),
            suf.map(pairOfCodec),
        ),
    )
}

/** A slice at a position rebuilds this codec. */
export type ListCodec<Cs extends readonly unknown[]> = AttributeCodec<
    ListOf<Cs>,
    L<ListWrites<Cs>>
> &
    TermMark<ListTermOf<Cs>> &
    Free<FreeOf<Cs[number]>> &
    PositionsMark<Cs>

/**
 * The accumulator keeps the recursion tail-recursive. TypeScript unrolls that form to a thousand
 * elements, not fifty.
 */
export type Split<
    Cs extends readonly unknown[],
    Pre extends readonly unknown[] = [],
> = Cs extends readonly [infer H, ...infer T]
    ? H extends AnySpread
        ? H extends { readonly [markedCodec]: infer S }
            ? { pre: Pre; spread: S; suf: T }
            : never
        : Split<T, [...Pre, H]>
    : { pre: Pre; spread: undefined; suf: [] }

/**
 * Two branches, not one type with an empty rest: `...never[]` in a tuple middle is a tuple no value
 * inhabits.
 */
export type ListOf<Cs extends readonly unknown[]> = Split<Cs> extends {
    pre: infer P extends readonly unknown[]
    spread: infer S
    suf: infer F extends readonly unknown[]
}
    ? S extends AnyCodec
        ? readonly [
              ...{ [I in keyof P]: Decoded<P[I]> },
              ...Decoded<S>[],
              ...{ [I in keyof F]: Decoded<F[I]> },
          ]
        : readonly [
              ...{ [I in keyof P]: Decoded<P[I]> },
              ...{ [I in keyof F]: Decoded<F[I]> },
          ]
    : never

/**
 * Match the marker, then extract, and do not infer through `SpreadCodec`. An inferred match falls to
 * the fixed-arity branch without an error: a fixed tuple assigns to the spread type.
 */
export type ListWrites<Cs extends readonly unknown[]> = Split<Cs> extends {
    pre: infer P extends readonly unknown[]
    spread: infer S
    suf: infer F extends readonly unknown[]
}
    ? S extends AnyCodec
        ? readonly [
              ...{ [I in keyof P]: AttributeOf<P[I]> },
              ...(AttributeOf<S> & AttributeValue)[],
              ...{ [I in keyof F]: AttributeOf<F[I]> },
          ]
        : readonly [
              ...{ [I in keyof P]: AttributeOf<P[I]> },
              ...{ [I in keyof F]: AttributeOf<F[I]> },
          ]
    : never

/**
 * An item member has a name and no position, so `spread` is the one marker it cannot take.
 */
export type NoSpreadMember<Spec> = [
    Extract<Spec[keyof Spec], { readonly kind: 'spread' }>,
] extends [never]
    ? unknown
    : ErrorMessage<'`spread(...)` is a position in a list, not an attribute: an item has names and not positions'>

export type NoNeverField<Spec> = [
    {
        [K in keyof Spec]: IsNeverSlot<Spec[K]> extends true ? K : never
    }[keyof Spec],
] extends [never]
    ? unknown
    : ErrorMessage<`[object] '${{
          [K in keyof Spec]: IsNeverSlot<Spec[K]> extends true ? K : never
      }[keyof Spec] &
          string}' is declared at \`never\` and the row always writes it, so the object holds no value at all. Mark it \`optional\`, or use \`never\` itself`>

/**
 * A second spread has no reading: the positions between two spreads belong to both. The check
 * splits at the first spread, so it costs one instantiation, not one per position.
 */
export type SpreadOnce<Cs extends readonly unknown[]> = Split<Cs> extends {
    suf: infer F extends readonly unknown[]
}
    ? [Extract<F[number], { readonly kind: 'spread' }>] extends [never]
        ? unknown
        : ErrorMessage<'a list has at most one `spread(...)` — the positions after it are fixed elements'>
    : unknown

/** Only a list accepts a spread. Every other place refuses it at the type, not at run time. */
export const spread = <const C extends AnyCodec>(element: C): SpreadOver<C> =>
    // the run time object omits the type-only `markedCodec` key, and the cast states the type
    ({ kind: 'spread', def: termOf(element) }) as SpreadCodec<
        Decoded<C>,
        AttributeOf<C> & AttributeValue
    >

export const isSpread = (element: unknown): element is AnySpread =>
    typeof element === 'object' &&
    element !== null &&
    'kind' in element &&
    // a codec has no `kind`. A spread and a field each carry `kind` beside the term at `def`.
    element.kind === 'spread'

/** `markedCodec` is a type-only key. The run time object has none. */
export type SpreadCodec<T, A extends AttributeValue = AttributeValue> = {
    readonly kind: 'spread'
    readonly def: Term
    readonly [markedCodec]: AttributeCodec<T, A>
}

/** A scope rebuilds this marker below a `ref`. */
export type SpreadOver<C extends AnyCodec> = SpreadCodec<
    Decoded<C>,
    AttributeOf<C> & AttributeValue
> &
    TermMark<TermOf<C>> &
    Free<FreeOf<C>> &
    ElementMark<C>

/**
 * `set` refuses the same elements at run time. A `ref` in the term names an entry that the type
 * cannot read, so the run time decides there.
 *
 * Each member is asked on its own, with `[A] extends [...]`, not distributed. A distributed or
 * tuple-free test admits `set(refine(union([string, number]), p))`, a set that cannot exist.
 *
 * The refusal sits in the constraint of `C`, not in an intersection with the parameter. An
 * intersection makes inference drop the alias of the codec, and a consumer then names
 * `ErrorMessage`, which no entry publishes.
 */
type SetElement<C> = [SetAttribute<AttributeOf<C>>] extends [never]
    ? ErrorMessage<'[set] the element writes no `S`, `N` or `B`, and a stored set holds only those. Use `array(...)` for the list `L`'>
    : WidensRead<TermOf<C>> extends true
      ? IsLegacyElement<TermOf<C>> extends true
          ? StoredMember<TermOf<C>> extends 'none'
              ? ErrorMessage<'[set] the current term and the older term of the `legacy` element read two members, or none. A set holds elements of one carrier, as a set over a union does. Put `legacy` around the whole set'>
              : SetElementRead<C>
          : ErrorMessage<'[set] the element reaches a `legacy` and is not one: a merge through the adapter of a `held` cannot be told from an adapter that breaks `IsoCancels`. Make the element the `legacy` itself, or put `legacy` around the whole set'>
      : SetElementRead<C>

/**
 * The element reads values of one member of `S`, `N` or `B`, because a set value holds one kind.
 * Where the type reads no stored member (a `ref`), the run time decides.
 */
type SetElementRead<C> = StoredMember<TermOf<C>> extends 'none'
    ? unknown
    : StoredMember<TermOf<C>, [], 'outer'> extends 'S' | 'N' | 'B'
      ? unknown
      : ErrorMessage<'[set] the element reads values of no single member of `S`, `N` or `B`, and a set value holds one kind. Give each option of a union one kind of value, and give a `held` element the codec of its held side. Use `array(...)` for values of another kind'>

/**
 * Both directions sort. DynamoDB chooses the order of a set, so `decode ∘ encode` is the identity
 * only for canonical values. For the rest, the law is `checkStable`. Use `array` where order carries
 * meaning. Empty is not representable: `encode` throws where the service refuses.
 */
export const set = <const C extends AnyCodec & SetElement<C>>(
    element: C,
): SetOver<C> => {
    const def: TermNode<'set'> = {
        kind: 'set',
        elem: termOf(element),
    }
    judgedBy(def, judgeSet(def))
    return codecOfPair<ReadonlySet<Decoded<C>>, SetAttribute<AttributeOf<C>>>(
        def,
        setPair(def.elem, element),
    )
}

/** A scope rebuilds this codec below a `ref`. */
export type SetOver<C extends AnyCodec> = AttributeCodec<
    ReadonlySet<Decoded<C>>,
    SetAttribute<AttributeOf<C>>
> &
    TermMark<['set', TermOf<C>]> &
    Free<FreeOf<C>>
