import type { show } from '../utils'
import type { Attribute, AttributeValue } from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    Decoded,
    ObjectOf,
    ObjectSlot,
} from './build'
import { codecOfTerm } from './capabilities'
import { defOf } from './denote'
import type { Norm } from './pathModel'
import type { Field, Itemable, OfParts } from './term'
import { markField } from './term'

export type ItemOf<T, Spec, Rest> = [T] extends [OfParts]
    ? DerivedItem<Spec, Rest>
    : T

export type DerivedItem<Spec, Rest> = [Rest] extends [undefined]
    ? show<ObjectOf<Spec>>
    : show<ObjectOf<Spec>> & {
          // TypeScript checks each declared key against the index, so the index admits the declared
          // fields too. An optional field adds `undefined`, because the key may hold it.
          readonly [name: string]:
              | Decoded<Rest>
              | ObjectOf<Spec>[keyof ObjectOf<Spec>]
      }

/**
 * `keyof` of an index type gives `string` or `number`, which are not declared keys.
 *
 * The value is `0`, not `T[K]`: naming the property type instantiates it for every key of every
 * entity that a spec is checked against, and only the keys are read.
 */
export type KnownKeys<T> = keyof {
    [K in keyof T as string extends K ? never : number extends K ? never : K]: 0
}

/**
 * Taking the mark off changes no encode or decode of the member. A definition that is not a field
 * gets the `req` mark here.
 */
export const fieldOf = (declared: ObjectSlot): Field => {
    const def = defOf(declared)
    return def.kind === 'field' ? def : markField('req', def)
}

export type ObjectEntry<
    Key extends string = string,
    Value extends ObjectSlot = ObjectSlot,
> = readonly [AttributeCodec<Key, Attribute<'S'>>, Value]

export type AnyObjectEntry = readonly [AnyCodec, ObjectSlot]

export type UnionToIntersection<Value> = (
    Value extends unknown
        ? (value: Value) => void
        : never
) extends (value: infer Intersection) => void
    ? Intersection
    : never

// An index key cannot name a property, so it contributes no member.
export type EntrySpec<Entry> = Entry extends readonly [
    AttributeCodec<infer Key extends string, Attribute<'S'>>,
    infer Value extends ObjectSlot,
]
    ? string extends Key
        ? Record<never, never>
        : { readonly [K in Key]: Value }
    : never

export type EntrySpecs<Entries extends readonly AnyObjectEntry[]> = show<
    UnionToIntersection<EntrySpec<Entries[number]>>
>

// A slot with a `kind` holds a definition. Any other slot is already a codec.
export const entryCodec = (slot: ObjectSlot): AnyCodec =>
    'kind' in slot ? codecOfTerm(slot.def) : slot

export type IsUnion<T, U = T> = T extends unknown
    ? [U] extends [T]
        ? false
        : true
    : never

/**
 * `Extract<T, { [D]: V }>` misses a variant that spans several tags. The tag must be among `T[D]`.
 */
export type VariantOf<T, D extends keyof T, V> = T extends unknown
    ? V extends T[D]
        ? T
        : never
    : never
export type OptionInexact<O, E> = Norm<O, E>[0] extends [
    'prim',
    ['literal', unknown, infer V],
]
    ? InexactValue<V>
    : 'other'
// `'other'` is tested first: one option of unknown literal makes the whole result `false`.
export type InexactAll<X> = 'other' extends X
    ? false
    : true extends X
      ? true
      : false
// A wide key admits an index signature. An empty record extends `Record<V, 1>` only then.
export type InexactValue<V> = IsUnion<V> extends true
    ? true
    : [V] extends [PropertyKey]
      ? Record<never, never> extends Record<V, 1>
          ? true
          : false
      : false

/**
 * Structural on purpose. A bare spec record has no decode, so it is refused, not read as a codec.
 * An item reading decodes a whole item, not an attribute, so it is refused too.
 */
export type AnyObjectCodec = {
    // `never` in and `unknown` out, the same erasure as `AnyCodec`, so every object codec fits
    // unnamed
    readonly encode: (value: never) => unknown
    readonly decode: (attribute: AttributeValue) => unknown
    readonly spec: Record<string, ObjectSlot>
}

export type DerivedUnion<Options extends readonly unknown[]> = {
    [I in keyof Options]: Decoded<Options[I]>
}[number]

export type SpecsOf<Options extends readonly unknown[]> = {
    [I in keyof Options]: Options[I] extends Declares<infer S> ? S : never
}

export type Declares<Spec> =
    | { readonly spec: Spec }
    | Itemable<{ readonly spec: Spec }>

/**
 * The entity keys a member by the decoded tag, not the stored literal. The two differ only under
 * a caller's `held` adapter.
 */
export type DecodedTags<Spec, D> = D extends keyof Spec
    ? Spec[D] extends AttributeCodec<infer Tag, AttributeValue>
        ? Tag
        : never
    : never

/**
 * A conditional cannot tell a union from one literal, because `extends` distributes over a naked
 * type parameter. The intersection gives `never` for a union and the literal for one.
 */
export type TagIntersection<Tags> = (
    Tags extends unknown
        ? (x: Tags) => void
        : never
) extends (x: infer One) => void
    ? One
    : never
