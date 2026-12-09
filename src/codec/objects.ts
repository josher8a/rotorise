import type { ErrorMessage, show } from '../utils'
import type { Attribute, M } from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    AttributeOf,
    Decoded,
    EncodedBy,
    Marks,
    ObjectSlot,
} from './build'
import { codecOfPair } from './capabilities'
import type { Pair } from './denote'
import {
    bodySem,
    judgedBy,
    judgeObject,
    objectPair,
    pairOfCodec,
    seedItemPair,
    termOf,
} from './denote'
import type {
    AnyObjectEntry,
    DerivedItem,
    EntrySpecs,
    InexactAll,
    InexactValue,
    OptionInexact,
    UnionToIntersection,
} from './derivedItem'
import { entryCodec, fieldOf } from './derivedItem'
import type { Norm } from './pathModel'
import type { LibraryInner } from './prisms'
import type { NoNeverField, NoSpreadMember } from './products'
import { CodecError, emptyNameReason, isEmptyName, setOwn } from './result'
import type { ObjectCodec, OptionalCodec, UndefinableCodec } from './scope'
import type {
    Body,
    Field,
    MarkedField,
    markedCodec,
    OptionsMark,
    Term,
    TermMark,
    TermNode,
    TermOf,
} from './term'
import {
    isBase,
    markField,
    nodeOf,
    pairSlot,
    pinnedValue,
    storedPin,
} from './term'

/*
 * `constantOf` reads a codec through its term. A `Term` parameter would move the `.def` read to every call site.
 * This block binds to no declaration, so it is not a docstring.
 */

/**
 * A name that may be absent decides no key: a key built from it lacks a value in the rows that omit it.
 * A fill value is always written, so it still decides.
 */
export const constantOf = (declared: Field): unknown => {
    if (declared.mark === 'optional' || declared.mark === 'undefinable')
        return undefined
    const t = declared.def
    // A single literal decides. `refine` and `legacy` change the value, and `optional` admits absence.
    // An adapter keeps the literal, so a numeric discriminator under `held` decides too.
    // A throw of an adapter is not caught here. The caller names the attribute in the refusal.
    const at = nodeOf(t)
    if (at.kind === 'refine') return undefined
    return pinnedValue(storedPin(at))
}

/**
 * An attribute that may be absent, which is not null. For a stored `NULL`, use {@link nullable}.
 *
 * `undefined` is not injective: `{ a: undefined }` and `{}` both encode without `a`.
 *
 * Only a name can be absent, so the result goes in an object's spec. A list, a tuple, an open block
 * or a union option has no name, so each refuses this. A marked declaration is refused: `fill(c, v)`
 * is the form for an absent attribute with a fill value.
 */
export const optional = <const C extends AnyCodec>(
    inner: C,
): OptionalCodec<Decoded<C>, AttributeOf<C>, C> &
    TermMark<['optional', TermOf<C>]> => {
    // The assertion stays. Without it the compiler reports TS2322 on the `mark` property.
    return markField('optional', termOf(inner)) as OptionalCodec<
        Decoded<C>,
        AttributeOf<C>,
        C
    >
}

/**
 * A key that is always present, holding `undefined` when the row carries no such attribute.
 *
 * It writes no attribute. For a stored `NULL`, use {@link nullable}.
 *
 * Unlike {@link optional}, which reads `{}` and `{ k: undefined }` alike, the round trip is an equality.
 */
export const undefinable = <const C extends AnyCodec>(
    inner: C,
): UndefinableCodec<Decoded<C>, AttributeOf<C>, C> &
    TermMark<['undefinable', TermOf<C>]> =>
    markField('undefinable', termOf(inner)) as UndefinableCodec<
        Decoded<C>,
        AttributeOf<C>,
        C
    >

/**
 * Declares how an entity is stored, once, in both directions. `object` builds the field map and calls this.
 *
 * Ask two questions of the codec, each with `satisfies`: `ItemCodec<Entity>` checks the entity, and
 * `Writes<Row>` checks the stored shape. `ItemCodec` does not catch an optional key that is added or
 * dropped, so {@link pin} refuses it.
 */
const objectFromMap = <
    const Spec extends Record<string, ObjectSlot>,
    const Rest extends AnyCodec | undefined = undefined,
>(
    spec: Spec & NoSpreadMember<Spec> & NoNeverField<Spec>,
    rest: Rest,
): ObjectCodec<Spec, Rest> => {
    // The compiled body from `bodySem` is walked, not the term. It carries whether a fill value is copied per read.
    const fields: Record<string, Field> = {}
    // the pair of each child codec, by the term of the child: the body is composed from these, and reads no term
    const pairs = new Map<Term, Pair>()
    const declaredSpec = spec
    for (const name in declaredSpec) {
        if (isEmptyName(name)) {
            throw new CodecError(
                `the object declares the field '${name}', which has no character in its name: ${emptyNameReason}`,
            )
        }
        // The cast stays, because TS2345 follows without it. A slot that is no codec reaches the constructor, which refuses it.
        const slot = declaredSpec[name] as ObjectSlot
        const field = fieldOf(slot)
        setOwn(fields, name, field)
        pairs.set(field.def, pairOfCodec(entryCodec(slot)))
    }

    const restTerm = rest === undefined ? undefined : termOf(rest)
    // The second test narrows `restTerm` to `Term` for the compiler.
    if (rest !== undefined && restTerm !== undefined)
        pairs.set(restTerm, pairOfCodec(rest))
    const declaredBody: Body =
        restTerm === undefined ? { fields } : { fields, rest: restTerm }
    const itemDef: TermNode<'object'> = { kind: 'object', body: declaredBody }
    // the judgment of the node runs before the item pair is built
    judgedBy(itemDef, judgeObject(itemDef))
    const body = bodySem(declaredBody, (child) => {
        const found = pairs.get(child)
        if (found === undefined) {
            throw new CodecError(
                'an object field has no pair: the field was declared with a codec that this object did not read',
            )
        }
        return found
    })
    seedItemPair(itemDef, body)
    const nested = codecOfPair<
        DerivedItem<Spec, Rest>,
        M<EncodedBy<Spec, Rest>>
    >(itemDef, objectPair(body))
    // Members are named, not spread. A spread flattens the cast shape to `Attribute<'M'>`.
    // A plain object literal lets a bundler drop an unused `object`.
    const built = {
        encode: nested.encode,
        decode: nested.decode,
        unsafeEncode: nested.unsafeEncode,
        unsafeDecode: nested.unsafeDecode,
        def: nested.def,
        spec,
        rest,
        [pairSlot]: pairOfCodec(nested),
    }
    return built
}

type OptionalObjectSlot = Extract<
    Field,
    { readonly mark: 'optional' | 'undefinable' }
>

type EntryAdmission<Entry> = Entry extends readonly [
    AttributeCodec<infer Key, Attribute<'S'>>,
    infer Value extends ObjectSlot,
]
    ? Key extends string
        ? string extends Key
            ? Value extends OptionalObjectSlot
                ? unknown
                : ErrorMessage<'[object] an open key entry must be optional, because a required wildcard means at least one matching key'>
            : unknown
        : ErrorMessage<'[object] an entry key must be a string codec'>
    : ErrorMessage<'[object] an entry must contain a string codec and an object slot'>

type EntriesAdmission<Entries extends readonly AnyObjectEntry[]> =
    UnionToIntersection<EntryAdmission<Entries[number]>>

type WildcardEntry<Entries extends readonly AnyObjectEntry[]> =
    Entries[number] extends infer Entry
        ? Entry extends readonly [
              AttributeCodec<infer Key, Attribute<'S'>>,
              infer Value extends ObjectSlot,
          ]
            ? string extends Key
                ? Marks<Value>
                : never
            : never
        : never

type EntryRest<Entries extends readonly AnyObjectEntry[]> = [
    WildcardEntry<Entries>,
] extends [never]
    ? undefined
    : Extract<WildcardEntry<Entries>, AnyCodec>

/**
 * A key must be `string` or a string literal key set. The names fix the body at the declaration.
 */
export const entryNames = (key: AnyCodec): string[] => {
    const term = nodeOf(termOf(key))
    if (term.kind === 'prim' && term.base === 'string' && term.v !== undefined)
        return [term.v]
    if (term.kind === 'union') {
        const names = term.options.flatMap((option) => {
            const one = nodeOf(option)
            return one.kind === 'prim' &&
                one.base === 'string' &&
                one.v !== undefined
                ? [one.v]
                : []
        })
        if (names.length === term.options.length) {
            // An empty list of names is the wildcard, so a union with no option is refused.
            if (names.length > 0) return names
            throw new CodecError(
                'an object entry key is a union with no option, which names no key',
            )
        }
    }
    if (isBase(term, 'string')) return []
    throw new CodecError(
        'an object entry key must be `string` or a string literal key set',
    )
}

export function object<const Spec extends Record<string, ObjectSlot>>(
    spec: Spec & NoSpreadMember<Spec> & NoNeverField<Spec>,
): ObjectCodec<show<Spec>>
export function object<const Entries extends readonly AnyObjectEntry[]>(
    ...entries: Entries & EntriesAdmission<Entries>
): ObjectCodec<EntrySpecs<Entries>, EntryRest<Entries>>
export function object<
    const Spec extends Record<string, ObjectSlot>,
    const FirstEntry extends AnyObjectEntry,
    const Entries extends readonly AnyObjectEntry[],
>(
    spec: Spec & NoSpreadMember<Spec> & NoNeverField<Spec>,
    firstEntry: FirstEntry & EntriesAdmission<[FirstEntry, ...Entries]>,
    ...entries: Entries
): ObjectCodec<
    show<Spec & EntrySpecs<[FirstEntry, ...Entries]>>,
    EntryRest<[FirstEntry, ...Entries]>
>
export function object(
    first?: Record<string, ObjectSlot> | AnyObjectEntry,
    ...tail: AnyObjectEntry[]
): unknown {
    const isEntry = Array.isArray(first)
    const spec: Record<string, ObjectSlot> =
        !isEntry && first !== undefined
            ? (first as Record<string, ObjectSlot>)
            : {}
    const entries = isEntry ? [first, ...tail] : tail
    // A copy: the loop adds entries to `fields`, and the caller's `spec` stays unchanged.
    const fields: Record<string, ObjectSlot> = { ...spec }
    let rest: AnyCodec | undefined
    for (const [key, slot] of entries) {
        const names = entryNames(key)
        if (names.length === 0) {
            const field = fieldOf(slot)
            if (field.mark !== 'optional' && field.mark !== 'undefinable') {
                throw new CodecError(
                    'an open key entry must be optional, because a required wildcard means at least one matching key',
                )
            }
            if (rest !== undefined) {
                throw new CodecError('an object has at most one open key entry')
            }
            rest = entryCodec(slot)
            continue
        }
        for (const name of names) {
            if (Object.hasOwn(fields, name)) {
                throw new CodecError(`'${name}' is declared more than once`)
            }
            setOwn(fields, name, slot)
        }
    }
    return objectFromMap(fields, rest)
}

/** A codec that holds a spec: an object codec, or the item codec of one. */
type Derivable = {
    readonly spec: Record<string, ObjectSlot>
    readonly rest: AnyCodec | undefined
}

/** The codec that a marked slot holds, or the slot itself where the slot is a codec. */
type SlotCodec<S> = S extends { readonly [markedCodec]: infer C } ? C : S

/** An `optional` slot stays. Any other slot becomes `optional` of its codec, as {@link optional} types it. */
type OptionalSlot<S> = S extends MarkedField<'optional', unknown>
    ? S
    : SlotCodec<S> extends infer C extends AnyCodec
      ? OptionalCodec<Decoded<C>, AttributeOf<C>, C> &
            TermMark<['optional', TermOf<C>]>
      : never

/** The slot at each name, read from the spec where the caller's type does not know the name. */
const slotsAt = (
    codec: Derivable,
    names: readonly string[],
): readonly (readonly [string, ObjectSlot])[] =>
    names.map((name) => {
        const slot = Object.hasOwn(codec.spec, name)
            ? codec.spec[name]
            : undefined
        if (slot === undefined) {
            throw new CodecError(`'${name}' is not a name of this codec`)
        }
        return [name, slot] as const
    })

/**
 * **The codec of some names of a codec**: TypeScript's `Pick`, on codecs. Each name keeps its slot,
 * and the result declares no other name and no open entry, so a write of another name is refused.
 * Wrap the result in {@link item} to read and write a DynamoDB item.
 */
export const pick = <
    const C extends Derivable,
    const K extends keyof C['spec'] & string,
>(
    codec: C,
    ...names: readonly K[]
): ObjectCodec<show<Pick<C['spec'], K>>> => {
    const fields: Record<string, ObjectSlot> = {}
    for (const [name, slot] of slotsAt(codec, names)) setOwn(fields, name, slot)
    // the slots come from a spec that `object` accepted, so the spec checks hold
    return objectFromMap(fields as never, undefined) as never
}

/**
 * **A codec whose names may be absent**: TypeScript's `Partial`, on codecs. Each named field becomes
 * {@link optional}, and the other names keep their slots. With no name, every field becomes optional.
 *
 * A `fill` field becomes optional too: a write that lacks the name writes no attribute, so the stored
 * value stays. A nested object is written whole. The open entry stays.
 */
export const partial = <
    const C extends Derivable,
    const K extends keyof C['spec'] & string = keyof C['spec'] & string,
>(
    codec: C,
    ...names: readonly K[]
): ObjectCodec<
    show<{
        readonly [N in keyof C['spec']]: N extends K
            ? OptionalSlot<C['spec'][N]>
            : C['spec'][N]
    }>,
    C['rest']
> => {
    const chosen = new Set<string>(
        names.length === 0
            ? Object.keys(codec.spec)
            : slotsAt(codec, names).map(([name]) => name),
    )
    const fields: Record<string, ObjectSlot> = {}
    for (const name of Object.keys(codec.spec)) {
        const slot = codec.spec[name] as ObjectSlot
        const field = fieldOf(slot)
        setOwn(
            fields,
            name,
            chosen.has(name) && field.mark !== 'optional'
                ? markField('optional', field.def)
                : slot,
        )
    }
    return objectFromMap(fields as never, codec.rest) as never
}

// The term is matched too. An entry of a scope is a union at its term, and reads as one option.
export type FactorOptions<F> = F extends OptionsMark<
    infer Os extends readonly unknown[]
>
    ? Os
    : readonly [F]

// `never` means no option is open. `true` means one option is open.
export type AnyOpen<F> = FactorOptions<F>[number] extends infer O
    ? O extends { readonly rest: infer R }
        ? [R] extends [undefined]
            ? never
            : true
        : never
    : never

/**
 * An `Attribute` types each other member as an optional `never`, so only the required keys count.
 */
export type StoredMembers<C> = AttributeOf<C> extends infer W
    ? W extends unknown
        ? {
              [K in keyof W]-?: object extends Pick<W, K> ? never : K
          }[keyof W]
        : never
    : never

/**
 * Whether a term holds a literal that the type does not name exactly. The constructor keeps such an
 * argument, so the type cannot say which alternative the term pins ({@link FitsCodec}).
 */
export type Inexact<T, Env = []> = Norm<T, Env> extends [infer N, infer E]
    ? N extends ['prim', ['literal', unknown, infer V]]
        ? InexactValue<V>
        : N extends ['union', infer Os extends unknown[]]
          ? InexactAll<{ [I in keyof Os]: OptionInexact<Os[I], E> }[number]>
          : N extends ['refine', infer I, ...unknown[]]
            ? Inexact<I, E>
            : [LibraryInner<N>] extends [never]
              ? false
              : Inexact<LibraryInner<N>, E>
    : false
