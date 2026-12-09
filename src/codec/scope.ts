import type { ErrorMessage } from '../utils'
import type { MissingCodec } from './adapters'
import type {
    Attribute,
    AttributeMap,
    AttributeValue,
    M,
    StoredItem,
} from './attribute'
import type {
    AnyCodec,
    AnySpread,
    AttributeCodec,
    AttributeOf,
    Closed,
    Decoded,
    EncodedBy,
    EncodedPatch,
    EncodedVariants,
    Free,
    FreeOf,
    freeMarker,
    Nestable,
    ObjectSlot,
    WritesPin,
} from './build'
import { codecOfTerm, slotsOf } from './capabilities'
import { compiledRead, compiledWrite } from './compile'
import {
    byTagSem,
    guard,
    itemSem,
    judged,
    membersOf,
    pairOf,
    termOf,
} from './denote'
import type { AnyObjectCodec, ItemOf, KnownKeys, SpecsOf } from './derivedItem'
import type { DecodeTerm, ScopeWallCycle } from './pathModel'
import { checkFill } from './prisms'
import type { ArrayOver, ListCodec, SpreadOver } from './products'
import type { Result } from './result'
import {
    andThen,
    CodecError,
    everyEntry,
    failed,
    orThrow,
    setOwn,
} from './result'
import { pathReads } from './scopePath'
import type { ByTag } from './sums'
import type {
    Body,
    DefOf,
    ElementMark,
    IndexMark,
    Itemable,
    indexMarker,
    itemMarker,
    itemTermMarker,
    MarkedField,
    markedCodec,
    ObjectTermOf,
    OfParts,
    OptionsMark,
    optionsMarker,
    PositionsMark,
    ScopeTerms,
    sliceKey,
    Term,
    TermMark,
    TermNode,
    TermOf,
    TermsOf,
    termMarker,
    writesMarker,
} from './term'
import {
    closedCopy,
    isCallerPin,
    kindName,
    nodeAs,
    nodeOf,
    openRefusal,
    readSlot,
    storedPin,
    unboundRefs,
} from './term'
import { itemRefusal, own, readTags } from './value'

export type ObjectFree<Spec, Rest, Tm> = [Tm] extends [OfParts]
    ? FreeOf<Spec[keyof Spec]> | FreeOf<Rest>
    : never

/**
 * **Not a codec.** The object owns the name, so the field stratum refuses a codec here.
 */
export type OptionalCodec<
    T,
    A extends AttributeValue = AttributeValue,
    C = AttributeCodec<T, A>,
> = MarkedField<'optional', C>

/**
 * A reader of the stored row reads `optional` and `undefinable` as one. The object type reads
 * `undefinable` alone, so the key stays required.
 */
export type UndefinableCodec<
    T,
    A extends AttributeValue = AttributeValue,
    C = AttributeCodec<T, A>,
> = MarkedField<'undefinable', C>

/*
 * A cycle passes through a `ref`. The type substitutes nothing and copies nothing, so a cycle of
 * entries is no cycle of types. Each former that runs before `scope` reads the `ref` as unbound.
 */
export type Ref<N extends string> = AttributeCodec<unknown> &
    TermMark<['ref', N]> &
    Free<N>
type ScopeTerm<Defs, K> = ['scope', ScopeTerms<Defs>, K]
type ScopeOf<Defs> = {
    readonly [K in keyof Defs]: EntryOf<
        DefOf<Defs, Defs[K]>,
        ScopeTerm<Defs, K>,
        Defs
    >
}
/** A reader of the term resolves the name where the run time resolves it. */
type ClosedRef<Defs, N extends keyof Defs> = AttributeCodec<
    DecodeTerm<ScopeTerm<Defs, N>>,
    AttributeOf<DefOf<Defs, Defs[N]>> & AttributeValue
> &
    TermMark<ScopeTerm<Defs, N>> &
    SpecOfEntry<Defs, DefOf<Defs, Defs[N]>>
type SpecOfEntry<Defs, C> = C extends {
    readonly spec: infer Spec extends Record<string, ObjectSlot>
}
    ? EntrySpec<Spec, Defs>
    : C extends OptionsMark<infer Os extends readonly unknown[]>
      ? EntryOptionSpecs<Defs, Os>
      : unknown
/** An interface, so that a declaration prints the name and not the cycle. */
export interface EntrySpec<Spec extends Record<string, ObjectSlot>, Defs> {
    readonly spec: SpecInScope<Spec, Defs>
}
/** An interface, so that a declaration prints the name and not the cycle. */
export interface EntryOptionSpecs<Defs, Os extends readonly unknown[]> {
    readonly spec: OptionSpecs<Defs, Os>
}
type OptionSpecs<Defs, Os extends readonly unknown[]> = Os extends readonly [
    infer H,
    ...infer R extends readonly unknown[],
]
    ? OptionSpec<Defs, DefOf<Defs, H>> extends infer S extends
          readonly unknown[]
        ? OptionSpecs<Defs, R> extends infer T extends readonly unknown[]
            ? [...S, ...T]
            : false
        : false
    : []
type OptionSpec<Defs, D> = D extends {
    readonly spec: infer Spec extends Record<string, ObjectSlot>
}
    ? [SpecInScope<Spec, Defs>]
    : D extends OptionsMark<infer Os extends readonly unknown[]>
      ? OptionSpecs<Defs, Os>
      : false
type SlotInScope<S, Defs> = [FreeOf<S>] extends [never]
    ? S
    : S extends { readonly [markedCodec]: infer C }
      ? TermOf<C> extends ['ref', infer N extends keyof Defs]
          ? S extends { readonly mark: 'fill'; readonly v: infer T }
              ? MissingCodec<
                    T,
                    AttributeOf<ClosedRef<Defs, N>> & AttributeValue,
                    ClosedRef<Defs, N>
                > &
                    TermMark<['fill', ScopeTerm<Defs, N>]>
              : MarkLike<S, ClosedRef<Defs, N>>
          : S extends { readonly mark: 'fill' }
            ? S
            : Deep<C, Defs> extends infer D extends AnyCodec
              ? MarkLike<S, D>
              : S
      : Deep<S, Defs>
export type Deep<C, Defs> = TermOf<C> extends [
    'ref',
    infer N extends keyof Defs,
]
    ? ClosedRef<Defs, N>
    : C extends OptionsMark<infer Os extends readonly unknown[]>
      ? UnionInScope<{ [I in keyof Os]: SlotInScope<Os[I], Defs> }>
      : C extends {
              readonly spec: infer Spec extends Record<string, ObjectSlot>
              readonly rest: infer Rest extends AnyCodec | undefined
          }
        ? ObjectCodec<SpecInScope<Spec, Defs>, Rest>
        : C extends PositionsMark<infer Cs extends readonly unknown[]>
          ? [readonly unknown[]] extends [Cs]
              ? C
              : ListCodec<{
                    [I in keyof Cs]: Cs[I] extends AnySpread
                        ? SpreadInScope<Cs[I], Defs>
                        : SlotInScope<Cs[I], Defs>
                }>
          : C extends ElementMark<infer E>
            ? Deep<E, Defs> extends infer D extends AnyCodec
                ? ArrayOver<D>
                : C
            : C
type SpreadInScope<S, Defs> = S extends ElementMark<infer E>
    ? Deep<E, Defs> extends infer D extends AnyCodec
        ? SpreadOver<D>
        : S
    : S
type UnionInScope<Os extends readonly unknown[]> = UnionCodec<
    DecodeTerm<['union', TermsOf<Os>]>,
    Os
>
type SpecInScope<Spec extends Record<string, ObjectSlot>, Defs> = {
    [K in keyof Spec]: SlotInScope<Spec[K], Defs>
} extends infer S extends Record<string, ObjectSlot>
    ? S
    : never
type OptionInScope<O, Defs> = O extends {
    readonly spec: infer Spec extends Record<string, ObjectSlot>
    readonly rest: infer Rest extends AnyCodec | undefined
}
    ? ObjectCodec<SpecInScope<Spec, Defs>, Rest>
    : O
export type EntryOf<C, Tm, Defs> = C extends {
    readonly spec: infer Spec extends Record<string, ObjectSlot>
    readonly rest: infer Rest extends AnyCodec | undefined
}
    ? ObjectCodec<SpecInScope<Spec, Defs>, Rest, DecodeTerm<Tm>, Tm>
    : C extends OptionsMark<infer Options extends readonly unknown[]> &
            IndexMark<infer Ix extends UnionIx>
      ? UnionCodec<
            DecodeTerm<Tm>,
            {
                [I in keyof Options]: OptionInScope<
                    DefOf<Defs, Options[I]>,
                    Defs
                >
            },
            Ix,
            Tm
        >
      : AttributeCodec<DecodeTerm<Tm>, AttributeOf<C> & AttributeValue> &
            TermMark<Tm>
type ScopeNamed<Defs> = {
    readonly [K in keyof Defs]: K extends typeof sliceKey
        ? ErrorMessage<`[scope] the name '${typeof sliceKey}' is reserved for the slice of a union entry`>
        : [Exclude<FreeOf<Defs[K]>, keyof Defs>] extends [never]
          ? unknown
          : ErrorMessage<`[scope] a ref names '${Exclude<FreeOf<Defs[K]>, keyof Defs> & string}', which this scope does not declare`>
}

type ScopeWalls<Defs> = {
    readonly [K in keyof Defs]: [
        ScopeWallCycle<ScopeTerms<Defs>, TermOf<Defs[K]>>,
    ] extends [never]
        ? unknown
        : ErrorMessage<`[scope] a wall in '${K & string}' reads '${ScopeWallCycle<ScopeTerms<Defs>, TermOf<Defs[K]>> & string}', an entry on a cycle. A wall reaches no cycle`>
}

export function ref<const N extends string>(name: N): Ref<N>
export function ref(name: string): unknown {
    return codecOfTerm({ kind: 'ref', slot: { name } })
}

/**
 * Each former ran before the names were bound, so the guard runs here. A recursion with no
 * container on its path, or with an adapter on its path, is refused.
 *
 * A scope closes a copy, by lexical scope. A cycle is a recursive binding of the record (`letrec`),
 * not a slot written in place. A fragment stays open, so each use of a fragment refuses.
 */
export function scope<const Defs extends Readonly<Record<string, AnyCodec>>>(
    defs: Defs & ScopeNamed<Defs> & ScopeWalls<Defs>,
): ScopeOf<Defs>
export function scope(defs: Readonly<Record<string, AnyCodec>>): unknown {
    const reserved: typeof sliceKey = ' sliceKey'
    if (Object.hasOwn(defs, reserved))
        throw new CodecError(
            `[scope] the name '${reserved}' is reserved for the slice of a union entry`,
        )
    const terms = Object.fromEntries(
        Object.entries(defs).map(([name, def]) => [name, termOf(def)]),
    )
    for (const slot of unboundRefs(Object.values(terms)))
        if (!Object.hasOwn(defs, slot.name))
            throw new CodecError(
                `[scope] a ref names '${slot.name}', which this scope does not declare`,
            )
    const record: Record<string, Term> = {}
    const [close, copies] = closedCopy(record)
    for (const [name, t] of Object.entries(terms))
        setOwn(record, name, close(t))
    // The guard refusal carries the term of the entry, so a checker reads the guard on that term.
    for (const [name, t] of Object.entries(record)) {
        const refused = guard(t, name)
        if (refused) throw refused
    }
    for (const copy of copies.values()) {
        judged(copy, false)
        if (copy.kind === 'object')
            for (const f of Object.values(copy.body.fields))
                if (f.mark === 'fill') checkFill(codecOfTerm(f.def), f.v)
        if (copy.kind === 'union' && copy.keys !== undefined)
            orThrow(dissectionOf(copy, copy.keys).resolution())
    }
    return Object.fromEntries(
        Object.entries(defs).map(([name, def]) => {
            const t = record[name]
            if (t === undefined || t === terms[name]) return [name, def]
            const codec: AnyCodec = codecOfTerm(t)
            if (t.kind !== 'object') return [name, codec]
            const { spec, rest } = objectItem(t)
            return [name, { ...codec, spec, rest }]
        }),
    )
}

/**
 * Each whole-item reading carries the marker. An object codec has a `spec` too, so `spec` does not
 * tell a reading from a codec.
 */
export const itemMark = Symbol('item reading')

/**
 * A plain codec at an optional attribute is a type error here, and `tableEntry` accepts that record.
 */
export type ItemSpec<T> = T extends unknown
    ? {
          // distributed explicitly: `KnownKeys` is computed, so the mapped type is no longer
          // homomorphic and a union entity would otherwise collapse to the keys its members share
          [K in KnownKeys<T>]-?: undefined extends T[K]
              ? OptionalCodec<Exclude<T[K], undefined>>
              : Nestable<T[K]>
      }
    : never

/**
 * The item-shaped codecs spell their members out, not one shared record. As an intersection, the
 * type costs more to instantiate, and a caller's `as` that bypasses a declaration-time check no
 * longer compiles.
 */
export type ObjectCodec<
    Spec extends Record<string, ObjectSlot>,
    Rest extends AnyCodec | undefined = undefined,
    T = OfParts,
    Tm = OfParts,
> = {
    readonly encode: (
        this: Closed,
        value: ItemOf<T, Spec, Rest>,
    ) => Result<M<EncodedBy<Spec, Rest>>>
    readonly decode: (
        this: Closed,
        attribute: AttributeValue,
    ) => Result<ItemOf<T, Spec, Rest>>
    readonly unsafeEncode: (
        this: Closed,
        value: ItemOf<T, Spec, Rest>,
    ) => M<EncodedBy<Spec, Rest>>
    readonly unsafeDecode: (
        this: Closed,
        attribute: AttributeValue,
    ) => ItemOf<T, Spec, Rest>
    readonly def: Term
    readonly spec: Spec
    readonly rest: Rest
    readonly [writesMarker]?: WritesPin<Spec, EncodedBy<Spec, Rest>>
    readonly [termMarker]?: [Tm] extends [OfParts]
        ? ObjectTermOf<Spec, Rest>
        : Tm
    readonly [freeMarker]?: [ObjectFree<Spec, Rest, Tm>]
}

export type UnionIx = 'none' | readonly ['keys', readonly string[]]

export type UnionCodec<
    T,
    Options extends readonly unknown[],
    Ix extends UnionIx = 'none',
    Tm = OfParts,
> = {
    readonly encode: (
        this: Closed,
        value: T,
    ) => Result<UnionWrittenBy<Options, Ix>>
    readonly decode: (this: Closed, attribute: AttributeValue) => Result<T>
    readonly unsafeEncode: (
        this: Closed,
        value: T,
    ) => UnionWrittenBy<Options, Ix>
    readonly unsafeDecode: (this: Closed, attribute: AttributeValue) => T
    readonly def: Term
    readonly [itemMarker]: [UnionItem<T, Options, Ix, Tm>]
    readonly [writesMarker]?: WritesPin<
        SpecsOf<Options>,
        EncodedVariants<SpecsOf<Options>>
    >
    readonly [termMarker]?: [Tm] extends [OfParts]
        ? ['union', TermsOf<Options>]
        : Tm
    readonly [freeMarker]?: [UnionFree<Options, Tm>]
    readonly [optionsMarker]?: Options
    readonly [indexMarker]?: Ix
}

type UnionWrittenBy<
    Options extends readonly unknown[],
    Ix extends UnionIx,
> = Ix extends 'none' ? WrittenBy<Options> : Attribute<'M'>

type UnionItem<
    T,
    Options extends readonly unknown[],
    Ix extends UnionIx,
    Tm,
> = AllObjects<Options> extends true
    ? UnionItemCodec<T, Options, Ix> & Free<UnionFree<Options, Tm>>
    : ErrorMessage<'[union] this union can hold an attribute that is not a map, so it has no whole-item reading — an item is always a map'>

/**
 * One mapped type, so the declaration emitter keeps the name where the reading meets `Free`.
 * An intersection of the record and the members that the index adds loses the name there.
 */
export type UnionItemCodec<
    T,
    Options extends readonly unknown[],
    Ix extends UnionIx,
> = {
    [K in keyof UnionItemMembers<T, Options, Ix> as UnionItemGate<
        K,
        Ix
    >]: UnionItemMembers<T, Options, Ix>[K]
}

type UnionItemArity<Ix extends UnionIx> = Ix extends readonly [
    'keys',
    infer Ks extends readonly string[],
]
    ? Ks extends readonly [string]
        ? 'one'
        : 'many'
    : 'none'

type UnionItemGate<K, Ix extends UnionIx> = K extends
    | 'encodePartial'
    | 'unsafeEncodePartial'
    ? UnionItemArity<Ix> extends 'none'
        ? never
        : K
    : K extends 'discriminator'
      ? UnionItemArity<Ix> extends 'one'
          ? K
          : never
      : K extends 'keys'
        ? UnionItemArity<Ix> extends 'many'
            ? K
            : never
        : K

type UnionItemMembers<
    T,
    Options extends readonly unknown[],
    Ix extends UnionIx,
> = {
    readonly [itemMark]: true
    readonly encode: (this: Closed, item: T) => Result<AttributeMap>
    readonly unsafeEncode: (this: Closed, item: T) => AttributeMap
    /** The keys are required in a patch, because they choose the member. */
    readonly encodePartial: (
        this: Closed,
        patch: Partial<T> & Pick<T, UnionKeysOf<Ix> & keyof T>,
    ) => Result<AttributeMap>
    readonly unsafeEncodePartial: (
        this: Closed,
        patch: Partial<T> & Pick<T, UnionKeysOf<Ix> & keyof T>,
    ) => AttributeMap
    readonly decode: (this: Closed, item: StoredItem) => Result<T>
    readonly unsafeDecode: (this: Closed, item: StoredItem) => T
    readonly discriminator: UnionKeysOf<Ix>
    readonly keys: Ix extends readonly ['keys', infer Ks] ? Ks : never
    readonly spec: UnionItemSpec<Options, Ix>
    readonly def: Term
    readonly [writesMarker]?: WritesPin<
        UnionItemSpec<Options, Ix>,
        EncodedVariants<UnionItemSpec<Options, Ix>>
    >
}

type UnionKeysOf<Ix extends UnionIx> = Ix extends readonly [
    'keys',
    infer Ks extends readonly string[],
]
    ? Ks[number]
    : never

type UnionItemSpec<
    Options extends readonly unknown[],
    Ix extends UnionIx,
> = Ix extends readonly ['keys', readonly [infer D extends string]]
    ? ByTag<SpecsOf<Options>, D>
    : SpecsOf<Options>

type UnionFree<Options extends readonly unknown[], Tm> = [Tm] extends [OfParts]
    ? FreeOf<Options[number]>
    : never

export type ItemCodec<T, Spec = unknown, Rest = undefined, Tm = OfParts> = {
    readonly [itemMark]: true
    readonly encode: (this: Closed, item: T) => Result<EncodedBy<Spec, Rest>>
    readonly unsafeEncode: (this: Closed, item: T) => EncodedBy<Spec, Rest>
    /** A whole-value codec does not fit DynamoDB `UpdateItem`, which addresses attributes one at a time. */
    readonly encodePartial: <const Patch extends Partial<T>>(
        this: Closed,
        patch: Patch,
    ) => Result<EncodedPatch<Spec, Patch>>
    readonly unsafeEncodePartial: <const Patch extends Partial<T>>(
        this: Closed,
        patch: Patch,
    ) => EncodedPatch<Spec, Patch>
    readonly decode: (this: Closed, item: StoredItem) => Result<T>
    readonly unsafeDecode: (this: Closed, item: StoredItem) => T
    readonly spec: Spec
    readonly rest: Rest
    readonly def: Term
    readonly [writesMarker]?: WritesPin<Spec, EncodedBy<Spec, Rest>>
    readonly [itemTermMarker]?: [Tm]
}

const objectReadings = new WeakMap<TermNode<'object'>, ObjectItem>()

export const objectItem = (itemDef: TermNode<'object'>): ObjectItem => {
    const built = objectReadings.get(itemDef)
    if (built) return built
    // The top-level map belongs to the view, not to the codec. The pair is shared per term.
    const body = itemSem(itemDef)
    const read = compiledRead(itemDef, itemDef.body, body)
    const write = compiledWrite(itemDef, itemDef.body, body)
    const { spec, rest } = slotsOf(itemDef.body)
    // The pair is erased, and answers a map of attribute values.
    // A term that reads a name that no scope binds refuses each use.
    const self: ObjectItem = {
        [itemMark]: true,
        encode: (item) =>
            openRefusal(itemDef) ?? itemRefusal(item) ?? (write(item) as never),

        encodePartial: (patch) =>
            openRefusal(itemDef) ??
            itemRefusal(patch) ??
            (body.encode(patch, 0, true) as never),

        decode: (item) =>
            openRefusal(itemDef) ??
            itemRefusal(item) ??
            read(item as Readonly<Record<string, AttributeValue>>),

        unsafeEncode: (item) => orThrow(self.encode(item)),
        unsafeDecode: (item) => orThrow(self.decode(item)),
        unsafeEncodePartial: (patch) => orThrow(self.encodePartial(patch)),

        spec,
        rest,
        def: itemDef,
    }
    // the codec carries the readers of a path
    Object.assign(self, { [readSlot]: pathReads })
    objectReadings.set(itemDef, self)
    return self
}

export type Marked = { readonly [itemMark]: true }

export type Reading = Marked & { readonly spec: unknown }

type ObjectItem = ItemCodec<
    Record<string, unknown>,
    Record<string, ObjectSlot>,
    AnyCodec | undefined
>

const objectNamed = (t: Term): ObjectItem | undefined => {
    const node = nodeAs(t, 'object')
    return node && objectItem(node)
}

type Dissecting = {
    readonly self: Reading
    readonly resolution: () => Result<unknown>
}
export const dissections = new WeakMap<Term, Dissecting>()

export const dissectionOf = (
    unionDef: TermNode<'union'>,
    ks: readonly string[],
): Dissecting => {
    const built = dissections.get(unionDef)
    if (built) return built
    type T = Record<string, unknown>
    const memberTerms = unionDef.options
    // Both rules belong to the index. The union's own gate does not replace them: a duplicated
    // index key is a different fact from two members that are not disjoint.
    // The index reads each tag through its `ref`, so the closed copy of the scope indexes it.
    const index = () => {
        // a tag is written through its field only where a caller's adapter holds one: a plain
        // literal is its own stored text
        const callerMembers = new Map<unknown, Set<string>>()
        const bodies = new Map<unknown, Body>()
        const written = (
            variant: ItemCodec<T, unknown>,
            patch: Readonly<Record<string, unknown>>,
            scope: 'member' | 'adapter',
        ) => {
            // A plain key is its own literal, so the `adapter` scope writes only a caller's adapter.
            // The `member` scope writes the whole member when it holds an adapter at some key.
            const names = callerMembers.get(variant)
            const body = bodies.get(variant)
            if (
                !names ||
                !body ||
                (scope === 'adapter' &&
                    !Object.keys(patch).every((name) => names.has(name)))
            )
                return undefined
            // the item writes each field through the pair of its term
            return everyEntry(patch, (value, name) => {
                const field = own(body.fields, name)
                // `membersOf` refuses an option that lacks a key first, so each name is declared
                if (!field) {
                    throw new CodecError(
                        `the index wrote '${name}', which this option does not declare`,
                    )
                }
                return pairOf(field.def).encode(value as never, 0)
            })
        }
        const parts: (readonly [Body, ItemCodec<T, unknown>])[] = []
        for (const [at, term] of memberTerms.entries()) {
            const node = nodeOf(term)
            const item = objectNamed(node)
            if (node.kind !== 'object' || !item) {
                return new CodecError(
                    `every option must be an object codec, and option ${at} is a \`${kindName(node)}\``,
                )
            }
            for (const name of ks) {
                const field = own(node.body.fields, name)
                if (field && isCallerPin(storedPin(field.def))) {
                    const names = callerMembers.get(item) ?? new Set()
                    callerMembers.set(item, names.add(name))
                }
            }
            bodies.set(item, node.body)
            parts.push([node.body, item as ItemCodec<T, unknown>] as const)
        }
        const members = membersOf(
            ks,
            parts,
            callerMembers.size > 0 ? written : undefined,
        )
        if (failed(members)) return members
        const { pick, tagOf } = byTagSem(
            ks,
            members,
            callerMembers.size > 0 ? written : undefined,
        )
        return { members, pick, tagOf }
    }
    type Index = Exclude<ReturnType<typeof index>, CodecError>
    let indexed: Index | undefined
    const resolution = (): Result<Index> => {
        if (indexed !== undefined) return indexed
        const built = index()
        if (!failed(built)) indexed = built
        return built
    }
    // A refusal of the index is a refusal at construction. The readers below run after that
    // construction, so a refusal there is a broken invariant, and it throws.
    const resolved = () => orThrow(resolution())
    const pick = (assignment: Readonly<Record<string, string>>) =>
        resolved().pick(assignment)
    const tagOf = (item: Partial<T>) => resolved().tagOf(item)

    // The one-key surface carries `discriminator`. Several keys have no such name, so the codec
    // carries `keys` instead.
    const [only, ...rest] = ks
    const oneKey = rest.length === 0 ? only : undefined

    // a term that reads a name that no scope binds refuses each use
    const self = {
        [itemMark]: true as const,
        encode: (item: T) =>
            openRefusal(unionDef) ??
            itemRefusal(item) ??
            andThen(andThen(tagOf(item), pick), (variant) =>
                variant.encode(item),
            ),
        encodePartial: (patch: Partial<T>) =>
            openRefusal(unionDef) ??
            itemRefusal(patch) ??
            andThen(andThen(tagOf(patch), pick), (variant) =>
                variant.encodePartial(patch),
            ),
        decode: (item: StoredItem) =>
            openRefusal(unionDef) ??
            itemRefusal(item) ??
            andThen(andThen(readTags(item, ks), pick), (variant) =>
                variant.decode(item),
            ),
        // The key layer reads each variant through this reader, so a caller's adapter selects by the
        // stored literal.
        variantOf: (item: Partial<T>) =>
            openRefusal(unionDef) ?? andThen(tagOf(item), pick),
        variants: () => resolved().members.map(([, variant]) => variant),
        unsafeEncode: (item: T) => orThrow(self.encode(item)),
        unsafeEncodePartial: (patch: Partial<T>) =>
            orThrow(self.encodePartial(patch)),
        unsafeDecode: (item: StoredItem) => orThrow(self.decode(item)),
        keys: ks,
        ...(oneKey === undefined ? {} : { discriminator: oneKey }),
        // At several keys no single string keys the spec, so it is a list in declared order.
        get spec() {
            const { members } = resolved()
            return oneKey === undefined
                ? members.map(([, variant]) => variant.spec)
                : Object.fromEntries(
                      members.map(([assignment, variant]) => [
                          assignment[oneKey],
                          variant.spec,
                      ]),
                  )
        },
        def: unionDef,
        // the readers of a path
        [readSlot]: pathReads,
    }
    const made = { self, resolution }
    dissections.set(unionDef, made)
    return made
}

export type AllObjects<Options extends readonly unknown[]> =
    Options extends readonly [
        infer Head,
        ...infer Rest extends readonly unknown[],
    ]
        ? Head extends AnyObjectCodec | AnyTaggedCodec
            ? AllObjects<Rest>
            : false
        : true

/**
 * A tagged codec has no record of attributes at `spec`, because that position holds the tag map.
 * So `AnyObjectCodec` does not match it. `discriminator` tells the two apart.
 */
type AnyTaggedCodec = Itemable<{
    readonly encode: (item: never) => unknown
    readonly decode: (item: StoredItem) => unknown
    readonly discriminator: string
}>

export type WrittenBy<Options extends readonly unknown[]> = Extract<
    { [I in keyof Options]: AttributeOf<Options[I]> }[number],
    AttributeValue
>

export type MarkLike<Opt, C extends AnyCodec> = Opt extends {
    readonly mark: 'undefinable'
}
    ? UndefinableCodec<Decoded<C>, AttributeOf<C>, C> &
          TermMark<['undefinable', TermOf<C>]>
    : OptionalCodec<Decoded<C>, AttributeOf<C>, C> &
          TermMark<['optional', TermOf<C>]>
