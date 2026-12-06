import type { ErrorMessage } from '../utils'
import type {
    Attribute,
    AttributeMap,
    AttributeValue,
    StoredItem,
} from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    AttributeOf,
    Free,
    freeMarker,
    ObjectSlot,
} from './build'
import { codecOfPair, codecOfTerm } from './capabilities'
import type { Option } from './denote'
import {
    altSem,
    judgedBy,
    judgeUnion,
    membersTooDeeply,
    optionFrom,
    optionOfTerm,
    pairOfCodec,
    termOf,
} from './denote'
import type {
    AnyObjectCodec,
    DecodedTags,
    DerivedUnion,
    ItemOf,
    SpecsOf,
    TagIntersection,
} from './derivedItem'
import type { DecodeTerm, OwnsNull } from './pathModel'
import { never, nullValue } from './prisms'
import type { Result } from './result'
import { CodecError, failed, orThrow } from './result'
import type {
    ItemCodec,
    ObjectCodec,
    ObjectFree,
    Reading,
    UnionCodec,
} from './scope'
import { dissectionOf, itemMark, objectItem } from './scope'
import type {
    BaseT,
    FreeTerm,
    Itemable,
    OptionsMark,
    ReadingOf,
    Term,
    TermMark,
    TermNode,
    TermOf,
    termMarker,
} from './term'
import {
    holdsNoValue,
    nodeAs,
    nodeOf,
    openRefusal,
    ownsNullOf,
    unboundRefs,
    unionNodeOf,
} from './term'
import { itemRefusal, namesOf } from './value'

/**
 * The type refuses a term whose null point no term decides. A free name leaves the question open
 * until a scope binds it.
 */
export type NullPointOver<Tm, F extends string> = [F] extends [never]
    ? [OwnsNull<Tm>] extends ['unknown']
        ? ErrorMessage<'[nullable] this term decides the null point by running a function, so whether the union would be certified is unknown. Write the wrapper inside instead, as in held(nullable(inner), outer, adapter)'>
        : unknown
    : unknown

/**
 * A value that may be null, stored as `NULL` when it is. An `inner` that owns the null point keeps its
 * own pair, untouched. Without that guard, the `NULL` branch shadows `inner`, and a round trip fails.
 *
 * The question is asked once, at construction. A {@link ref} that no scope binds yet leaves it open.
 * The scope that binds the name then checks the union.
 */
export const nullable = <
    T,
    A extends AttributeValue,
    Tm = FreeTerm,
    F extends string = never,
>(
    inner: AttributeCodec<T, A> & TermMark<Tm> & Free<F> & NullPointOver<Tm, F>,
): AttributeCodec<T | null, A | Attribute<'NULL'>> &
    TermMark<['union', [Tm, BaseT<'null'>]]> &
    Free<F> => {
    const t = termOf(inner)
    const owns = ownsNullOf(t)
    const withNull = () =>
        joined<T | null, A | Attribute<'NULL'>>(
            unionNodeOf([t, termOf(nullValue)]),
            [inner, nullValue],
        )
    // An unbound `ref` leaves the answer open. The scope that binds the name checks the union.
    if (owns === undefined && unboundRefs([t]).size > 0) return withNull()
    if (owns === undefined) {
        throw new CodecError(
            `nullable: ${t.kind} decides the null point by running a function this cannot read, ` +
                'so whether the union would be certified is unknown. ' +
                'Write the wrapper inside instead, as in held(nullable(inner), outer, adapter).',
        )
    }
    if (owns) return inner as AttributeCodec<T | null, A | Attribute<'NULL'>>
    if (holdsNoValue(t)) {
        return nullValue as AttributeCodec<T | null, A | Attribute<'NULL'>>
    }
    return withNull()
}

/** The run time slices a union of literals by its options, so each literal is one option. */
export type LiteralOptions<C> = TermOf<C> extends [
    'union',
    infer Ts extends readonly ['prim', ['literal', string, unknown]][],
]
    ? {
          -readonly [I in keyof Ts]: AttributeCodec<
              DecodeTerm<Ts[I]>,
              AttributeOf<C> & AttributeValue
          > &
              TermMark<Ts[I]>
      }
    : [C]

export const readingOf = (t: Term): Reading | undefined => {
    const node = nodeOf(t)
    if (node.kind === 'object') return objectItem(node)
    if (node.kind !== 'union') return undefined
    return unionReadingOf(node)
}

// A key set indexes a dissection. `dissect` resolves the index, so a union holds no code of it.
const unionReadingOf = (node: TermNode<'union'>): Reading => {
    const ks = node.keys
    return ks ? dissectionOf(node, ks).self : unionOf(node)
}

type ItemRefusal<C> = C extends Itemable<infer X>
    ? X extends ErrorMessage<string>
        ? X
        : unknown
    : unknown

const nonMapOption = (t: Term): number | undefined => {
    const node = nodeAs(t, 'union')
    if (node === undefined) return undefined
    for (const [at, option] of node.options.entries()) {
        const one = nodeOf(option)
        if (one.kind === 'ref' || one.kind === 'object') continue
        // a nested union of maps reads as a map, so it passes
        if (one.kind === 'union' && nonMapOption(one) === undefined) continue
        return at
    }
    return undefined
}

/**
 * A DynamoDB item is a map that is never written as one. The top-level codec differs from a nested
 * codec only by where it is used, so an item is a reading of one codec, not a second constructor.
 *
 * A free function, because a member would be typed on each codec type that carries it.
 */
export function item<
    Spec extends Record<string, ObjectSlot>,
    Rest extends AnyCodec | undefined,
    T,
    Tm,
>(
    codec: ObjectCodec<Spec, Rest, T, Tm>,
): ItemCodec<ItemOf<T, Spec, Rest>, Spec, Rest, Tm> &
    Free<ObjectFree<Spec, Rest, Tm>>
export function item<C extends Itemable<unknown>>(
    codec: C & ItemRefusal<C>,
): ReadingOf<C>
export function item(codec: object): unknown {
    const term = termOf(codec as AnyCodec)
    const node = nodeOf(term)
    const reading =
        node.kind === 'object'
            ? objectItem(node)
            : node.kind === 'union'
              ? unionReadingOf(node)
              : undefined
    const stray = nonMapOption(term)
    // An option behind a `ref` that no scope binds is read where the scope binds it.
    if (stray !== undefined) {
        throw new CodecError(
            `this union has no whole-item reading: option ${stray} is not an object, and an item is always a map`,
        )
    }
    if (reading === undefined) {
        throw new CodecError(
            'this codec has no whole-item reading: `item` takes an object or a union',
        )
    }
    return reading
}

/**
 * Structural, so a signature asks for a tagged codec without naming its discriminator.
 * `UnionItemCodec` carries the discriminator contravariantly, so naming it would accept one guess only.
 */
export type TaggedCodec<T, Spec = unknown> = {
    readonly encode: (item: T) => Result<AttributeMap>
    readonly decode: (item: StoredItem) => Result<T>
    readonly unsafeEncode: (item: T) => AttributeMap
    readonly unsafeDecode: (item: StoredItem) => T
    readonly discriminator: keyof T & string
    readonly spec: Spec
    readonly [freeMarker]?: [never]
}

/** A `ref` that a scope binds is read on the closed copy, so the index can hold it. */
export const indexable = (option: Term): boolean => {
    const node = nodeOf(option)
    return node.kind === 'object' || node.kind === 'ref'
}

/**
 * Discriminated, not a bare `oneOf`. Trying each member is ambiguous and order-dependent, and can
 * break `decode ∘ encode = id`. A discriminator makes decode a lookup.
 */
export const dissect = <T extends Record<string, unknown>>(
    ks: readonly string[],
    options: readonly (AnyObjectCodec | AnyCodec)[],
): UnionCodec<T, readonly AnyCodec[], readonly ['keys', readonly string[]]> => {
    // Over no discriminator, every value carries the empty assignment, and the first member answers
    // for all. A `readonly string[]` cannot say non-empty, so this check is the gate.
    if (ks.length === 0) {
        throw new CodecError(
            'a discriminated union needs at least one discriminator, and this one has none — every value carries the empty assignment, so the first variant would answer for all of them',
        )
    }
    // An option behind an unbound `ref` is read by the scope. `termOf` refuses a non-codec, so this
    // loop runs before the empty check reads the first option.
    const all = options as readonly AnyCodec[]
    for (const option of all) {
        if (!indexable(termOf(option))) {
            throw new CodecError(
                'every option must be an object codec, and one of them is not',
            )
        }
    }
    // An empty option list is a mistake, not the bottom. `never` is the bottom. The type refuses this
    // too, so only a cast or plain JavaScript reaches this check.
    const [first, ...rest] = all
    if (first === undefined) {
        throw new CodecError(
            'a discriminated union needs at least one option, and this one has none — no tag reaches a variant, so nothing can be written or read. If a codec that admits no value is what you meant, that is \`never\`',
        )
    }
    // The key set is a lookup for `encodePartial` and the item path. No term carries it.
    const node: TermNode<'union'> = {
        ...unionNodeOf([termOf(first), ...rest.map(termOf)]),
        keys: ks,
    }
    // A tag behind an unbound `ref` is indexed by the scope, on the closed copy.
    if (unboundRefs(node.options).size === 0)
        orThrow(dissectionOf(node, ks).resolution())
    // The run time holds a term. This cast is the one place that types the codec.
    return joined(node, all) as unknown as UnionCodec<
        T,
        readonly AnyCodec[],
        readonly ['keys', readonly string[]]
    >
}

export const optionOf = (
    t: Term,
): Option<ItemCodec<Record<string, unknown>, unknown>> => {
    // Test the definition, not the presence of a reading: a nested union has a reading too.
    const base = optionOfTerm(t)
    const asObject = readingOf(t)
    return asObject
        ? {
              ...base,
              item: asObject as ItemCodec<Record<string, unknown>, unknown>,
          }
        : base
}

export type StoredLiterals<T> = T extends ['prim', ['literal', string, infer V]]
    ? V extends string
        ? V
        : never
    : T extends ['union', infer Os extends readonly unknown[]]
      ? StoredLiterals<Os[number]>
      : never

// Reads the inner term of a `held` marker whose adapter is the caller.
export type HeldStored<Field> = Field extends {
    readonly [termMarker]?: infer M
}
    ? Unrefined<M> extends [
          'held',
          false,
          infer Inner,
          unknown,
          [['caller'], false],
          ...unknown[],
      ]
        ? StoredLiterals<Inner>
        : never
    : never

// Strips the wrapper tags `refine`, `optional`, `undefinable` and `fill` from a term marker.
export type Unrefined<M> = M extends ['refine', infer I, ...unknown[]]
    ? Unrefined<I>
    : M extends ['optional' | 'undefinable' | 'fill', infer J]
      ? Unrefined<J>
      : M

export type CallerHeld<Field> = Field extends {
    readonly [termMarker]?: infer M
}
    ? Unrefined<M> extends [
          'held',
          false,
          unknown,
          unknown,
          [['caller'], false],
          ...unknown[],
      ]
        ? true
        : false
    : false

/**
 * A single attribute key reads this type too, because an entry that holds a `Date` cannot be stored.
 * A caller-held key that pins no stored type falls back to `string`. `null` and `undefined` stay in the
 * key, because the run time reads them as missing.
 */
export type KeyText<Value, Field> = [Field] extends [never]
    ? Value
    : true extends CallerHeld<Field>
      ?
            | ([HeldStored<Field>] extends [never] ? string : HeldStored<Field>)
            | Extract<Value, null | undefined>
      : Value

/**
 * A variant may span several tags, so {@link VariantOf} asks whether a tag is among a member's tags.
 */
export type TagsOf<Spec, D extends PropertyKey> = Spec extends unknown
    ? // distributed over the variants: a union of specs handed in whole would answer nothing
      D extends keyof Spec
        ? [HeldStored<Spec[D]>] extends [never]
            ? true extends CallerHeld<Spec[D]>
                ? // an adapter of a caller whose inner term pins no literal names no tag. The run
                  // time refuses the codec at construction.
                  never
                : Spec[D] extends AttributeCodec<infer Tag, AttributeValue>
                  ? // A tag is stored as S or N, so a numeric enum indexes variants too.
                    Tag extends string | number
                      ? Tag
                      : never
                  : never
            : HeldStored<Spec[D]>
        : never
    : never

/**
 * Derived, not declared. A record keyed by tag repeats the option's own literal, so the two can disagree.
 * Reading the tag off the option makes that unrepresentable.
 */
export type ByTag<Specs extends readonly unknown[], D extends PropertyKey> = {
    [Spec in Specs[number] as TagsOf<Spec, D>]: Spec
}

/** One option at a time, not a pair: the defect lies in a single option. */
export type MultiTagged<
    Specs extends readonly unknown[],
    D extends PropertyKey,
    Cursor extends readonly unknown[] = [],
> = Specs extends readonly [
    infer Head,
    ...infer Rest extends readonly unknown[],
]
    ?
          | ([TagsOf<Head, D>] extends [TagIntersection<TagsOf<Head, D>>]
                ? never
                : `option ${Cursor['length']}`)
          | MultiTagged<Rest, D, [...Cursor, unknown]>
    : never

/**
 * A key that **some** option names with no tag: that option cannot be found at it.
 *
 * Asked of each option in turn. Asked of the union of the specs, a neighbour would answer for an
 * option that names no tag.
 */
export type UntaggedKey<
    Specs extends readonly unknown[],
    Ks extends readonly PropertyKey[],
> = Specs extends readonly [
    infer Head,
    ...infer Rest extends readonly unknown[],
]
    ?
          | {
                [K in Ks[number]]: [TagsOf<Head, K>] extends [never] ? K : never
            }[Ks[number]]
          | UntaggedKey<Rest, Ks>
    : never

export type MultiTaggedAnywhere<
    Specs extends readonly unknown[],
    Ks extends readonly PropertyKey[],
> = { [K in Ks[number]]: MultiTagged<Specs, K> }[Ks[number]]

/**
 * Whether two options differ at some key. Asking every key at once makes the answer independent of key order.
 *
 * A tag is its text, as the lookup keys it. The type spells a number as a template does, so a number
 * with an exponent form differs from its stored text here.
 */
export type DiffersSomewhere<
    A,
    B,
    Ks extends readonly PropertyKey[],
> = true extends {
    [K in Ks[number]]: [`${TagsOf<A, K>}` & `${TagsOf<B, K>}`] extends [never]
        ? true
        : false
}[Ks[number]]
    ? true
    : false

/**
 * `true` when the pair decodes one value and stores two texts. The run time refuses that pair.
 *
 * The type does not state the lookup law of the run time. A caller adapter that does not write its
 * own literal stays a refusal at construction. An adapter with a wider decoded type overlaps every
 * tag, so the type refuses a pair that the run time admits.
 */
export type DecodesTogether<
    A,
    B,
    Ks extends readonly PropertyKey[],
> = true extends {
    [K in Ks[number]]: [DecodedTags<A, K> & DecodedTags<B, K>] extends [never]
        ? false
        : [`${TagsOf<A, K>}` & `${TagsOf<B, K>}`] extends [never]
          ? true
          : false
}[Ks[number]]
    ? true
    : false

/** Read only where the texts overlap at every key. */
type SharedTag<A, B, Ks extends readonly PropertyKey[]> = Ks extends readonly [
    infer K extends PropertyKey,
    ...infer Rest extends readonly PropertyKey[],
]
    ? `'${K & string}' = '${`${TagsOf<A, K>}` & `${TagsOf<B, K>}`}'${Rest extends readonly [] ? '' : ` and ${SharedTag<A, B, Rest>}`}`
    : never

export type SharedAssignmentsFrom<
    Head,
    Rest extends readonly unknown[],
    Ks extends readonly PropertyKey[],
    At extends number,
    Cursor extends readonly unknown[],
> = Rest extends readonly [infer Next, ...infer Tail extends readonly unknown[]]
    ?
          | (DiffersSomewhere<Head, Next, Ks> extends true
                ? DecodesTogether<Head, Next, Ks> extends true
                    ? `options ${At} and ${Cursor['length']}`
                    : never
                : `options ${At} and ${Cursor['length']} (${SharedTag<Head, Next, Ks>})`)
          | SharedAssignmentsFrom<Head, Tail, Ks, At, [...Cursor, unknown]>
    : never

/**
 * Which pairs of options carry one assignment, as `options i and j`.
 *
 * Two options with one assignment write one table key twice, and the second write wins in silence.
 */
export type SharedAssignments<
    Specs extends readonly unknown[],
    Ks extends readonly PropertyKey[],
    Cursor extends readonly unknown[] = [],
> = Specs extends readonly [
    infer Head,
    ...infer Rest extends readonly unknown[],
]
    ?
          | SharedAssignmentsFrom<
                Head,
                Rest,
                Ks,
                Cursor['length'],
                [...Cursor, unknown]
            >
          | SharedAssignments<Rest, Ks, [...Cursor, unknown]>
    : never

/** The arity check runs first, because the sharing question is posed for one tag per option. */
export type MembersTagged<
    Specs extends readonly unknown[],
    Ks extends readonly PropertyKey[],
> = Specs extends readonly []
    ? ErrorMessage<'[discriminatedUnion] a discriminated union needs at least one option, and this one has none — no tag reaches a variant, so nothing can be written or read. If a codec that admits no value is what you meant, that is `never`'>
    : [UntaggedKey<Specs, Ks>] extends [never]
      ? [MultiTaggedAnywhere<Specs, Ks>] extends [never]
          ? [SharedAssignments<Specs, Ks>] extends [never]
              ? unknown
              : ErrorMessage<`[discriminatedUnion] ${SharedAssignments<Specs, Ks>} answer to the same discriminator value, and a lookup reaches only one of them — give them distinct values`>
          : ErrorMessage<`[discriminatedUnion] ${MultiTaggedAnywhere<Specs, Ks>} names the discriminator with a literal admitting several values, and a variant answers to exactly one tag — split it into one option per value`>
      : ErrorMessage<'[discriminatedUnion] every option must name the discriminator with a literal at `string`, `number` or `decimal`, or a lookup cannot find it'>

type KeysOf<K extends string | readonly string[]> = K extends string
    ? readonly [K]
    : K

/**
 * A lookup, not a search: the stored value of the discriminator selects one option, so decoding
 * cannot be ambiguous. A patch is a partial write of a subset of the attributes. Only this union
 * encodes a patch, because a subset of the attributes names no option.
 */
export const discriminatedUnion = <
    const K extends string | readonly [string, ...string[]],
    const Options extends readonly AnyObjectCodec[],
>(
    key: K,
    options: Options & MembersTagged<SpecsOf<Options>, KeysOf<K>>,
): UnionCodec<DerivedUnion<Options>, Options, readonly ['keys', KeysOf<K>]> =>
    // The one cast: the builder takes `readonly string[]`, and the return type reads the arity that
    // the caller wrote.
    dissect(typeof key === 'string' ? [key] : key, options) as never

/**
 * The union is the join of its options. The first option that admits a value writes it, and the first
 * option that reads an attribute reads it.
 *
 * The declaration refuses a pair that it cannot show compatible. There the order would choose an
 * owner of the overlap that nobody named.
 */
export function union<const Options extends readonly AnyCodec[]>(
    options: Options,
): UnionOf<Options>
export function union(options: readonly AnyCodec[]): AnyCodec {
    const [first, ...rest] = options
    // the join of no element is the bottom, so a union of no option is `never`
    if (first === undefined) return never
    return joined(unionNodeOf([termOf(first), ...rest.map(termOf)]), options)
}

/**
 * A scope entry stays one option, because the entry may close a cycle. The run time keeps such a
 * union whole, so the type is wider, never narrower.
 */
export type UnionOf<Options extends readonly unknown[]> =
    Options extends readonly [infer Only]
        ? TermOf<Only> extends ['union', unknown]
            ? Only
            : UnionCodec<DerivedUnion<Options>, Options>
        : UnionCodec<DerivedUnion<Options>, SplicedOptions<Options>>
// The type splices a nested union into its options. `unionNodeOf` keeps the nested union as one option.
type SplicedOptions<Os extends readonly unknown[]> = number extends Os['length']
    ? Os
    : Os extends readonly [infer H, ...infer R]
      ? [...SplicedOption<H>, ...SplicedOptions<R>]
      : []
type SplicedOption<H> = TermOf<H> extends ['union', unknown]
    ? H extends OptionsMark<infer Os extends readonly unknown[]>
        ? Os
        : [H]
    : [H]

const joined = <T, A extends AttributeValue>(
    declared: TermNode<'union'>,
    options: readonly AnyCodec[],
): AttributeCodec<T, A> => {
    // The caller's codec keeps its own pair. A spliced option has no caller codec, so `codecOfTerm` builds it.
    const operands = declared.options.map((term) => {
        const own = options.find((one) => termOf(one) === term)
        return own ?? codecOfTerm(term)
    })
    judgedBy(declared, judgeUnion(declared))
    return codecOfPair<T, A>(
        declared,
        altSem(operands.map((o) => optionFrom(termOf(o), o, pairOfCodec(o))))
            .pair,
    )
}

/** The memo is a cache only. */
export const unions = new WeakMap<Term, Reading>()

export const unionOf = (declared: TermNode<'union'>): Reading => {
    const built = unions.get(declared)
    if (built) return built
    // The judgment checks each two options at the declaration, or at the first scope that binds their
    // names. Resolution reads each option through its `ref`s, so it runs at first use.
    const settle = () => {
        const all: readonly Option<
            ItemCodec<Record<string, unknown>, unknown>
        >[] = declared.options.map(optionOf)
        return { all, ...altSem(all) }
    }
    let settled: ReturnType<typeof settle> | undefined
    const resolution = (): ReturnType<typeof settle> => {
        settled ??= settle()
        return settled
    }
    type T = Record<string, unknown>

    // The names present select nothing, so each option is attempted.
    const readItem = (item: StoredItem): Result<T> => {
        const open = openRefusal(declared)
        if (open) return open
        const refused = itemRefusal(item)
        if (refused) return refused
        // Before the dispatch. A member that nests too deep is a fact about the item, not one option.
        const deep = membersTooDeeply(item, 0)
        if (deep) return deep
        const names = namesOf(item)
        const { only, naming, named } = resolution()
        // The cast drops the `undefined` that `StoredItem` admits: a lookup reads it as missing.
        const hit = named({ M: item } as AttributeValue)
        // The named option decodes first. A failure falls back to trying each option.
        if (hit?.item) {
            const direct = (
                hit.item as ItemCodec<Record<string, unknown>, unknown>
            ).decode(item)
            if (!failed(direct)) return direct
        }
        // the filter keeps every option, so each option is tried
        return only(
            () => true,
            naming('this item', names),
            (option) =>
                (
                    option.item as ItemCodec<Record<string, unknown>, unknown>
                ).decode(item),
        )
    }

    const writeItem = (item: T): Result<AttributeMap> => {
        const open = openRefusal(declared)
        if (open) return open
        const names = namesOf(item)
        const { onlyAdmitting, naming } = resolution()
        // the filter keeps every option, and the admission check picks the writer
        return onlyAdmitting(
            () => true,
            naming('this entity', names),
            item,
            (option) =>
                (
                    option.item as ItemCodec<Record<string, unknown>, unknown>
                ).encode(item),
        )
    }

    /**
     * An item is a map, so an option that writes anything else has no reading here.
     * The reading is built for any union, because `optionOf` reads a nested union.
     */
    const self = {
        [itemMark]: true as const,
        encode: writeItem,
        decode: readItem,
        unsafeEncode: (item: T) => orThrow(self.encode(item)),
        unsafeDecode: (item: StoredItem) => orThrow(self.decode(item)),
        // read by the `spec` getter of `capabilities.ts`; an option with no reading gives `undefined`
        spec: declared.options.map((option) => readingOf(option)?.spec),
        def: declared,
    }

    unions.set(declared, self)
    return self
}
