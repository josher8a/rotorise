/**
 * The one place a codec is constructed, and the home of the codec types.
 *
 * `native.ts` must reach this module. The public surface must not, because it lists each published
 * value of `./codec` by name.
 * No lower layer imports a type from `./codec`.
 */

import type { show } from '../utils'
import type { Attribute, AttributeValue } from './attribute'
import type { HoldsNoValue } from './pathModel'
import type { Result } from './result'
import { orThrow } from './result'
import type {
    Field,
    markedCodec,
    setMember,
    Term,
    TermOf,
    TermsOf,
    writesMarker,
} from './term'
import { pairSlot } from './term'

/*
 * The `freeMarker` key of a codec type: the names that a `ref` reads and no scope binds.
 * Optional, so no value carries the key. Wrapped in a tuple, because a reader infers an optional `never` as `string`.
 */
export declare const freeMarker: unique symbol

/**
 * The `this` of each use. A use needs a closed codec: a codec with no `freeMarker` key.
 * `encode` is a required member, so the type is not weak, and an open codec does not fit.
 */
export type Closed = {
    readonly encode: unknown
    readonly [freeMarker]?: [never]
}

/**
 * The capabilities of a codec, with the two directions named separately.
 *
 * One record, instantiated twice: {@link AttributeCodec} and {@link AnyCodec}. A capability added to
 * one instance only would vanish from the erased form without an error. The erased form is what `at`,
 * `set` and `keyUpdates` read. Each member takes `this: Closed`, so a codec with a free name fails at a call.
 */
type CodecShape<In, Out, A extends AttributeValue> = {
    /**
     * The attribute this value is written as, or the failure.
     *
     * The failure is a value, not a throw: a row that another writer produced can fail to read as an
     * ordinary outcome. `CodecError` extends `Error`, so `isError` narrows the union.
     */
    readonly encode: (this: Closed, value: In) => Result<A>
    readonly decode: (this: Closed, attribute: AttributeValue) => Result<Out>
    /**
     * Throws instead of returning a failure. Composite codecs call these, and the boundary converts a throw
     * into a value. A returned failure would need an unwrap at each nested call, and that unwrap is the step
     * that gets forgotten.
     */
    readonly unsafeEncode: (this: Closed, value: In) => A
    readonly unsafeDecode: (this: Closed, attribute: AttributeValue) => Out
    /**
     * The codec's term, the structure its readers traverse. A field is not a codec, so the term is not a declaration.
     */
    readonly def: Term
}

/**
 * Reads and writes one attribute.
 *
 * `A` is the attribute, not the member name. One codec may write several members.
 */
export type AttributeCodec<
    T,
    A extends AttributeValue = AttributeValue,
> = CodecShape<T, T, A>

export type AnyCodec = CodecShape<never, unknown, AttributeValue>

/**
 * `encode` of {@link AnyCodec} takes `never`, the one parameter that every codec fits, because a parameter is contravariant.
 * With `unknown`, a codec that takes a narrow value would not fit. Do not change it.
 * The codec checks the kind of a value, and answers a {@link CodecError} for a value it does not write. The cast states that check.
 * A throw comes only from an accessor of the value, never from the codec.
 */
export const encodeAny = (
    codec: Pick<AnyCodec, 'encode'>,
    value: unknown,
): Result<AttributeValue> => codec.encode(value as never)

/**
 * A codec, or a field that marks one.
 *
 * `optional` and `fill` state that the attribute at a name may be absent. The name belongs to the
 * object, so a field is not a codec. A codec is a field with the `mark` property `req`: `fieldOf` reads
 * the `mark` property, and uses `req` where the declaration has none.
 */
export type ObjectSlot = AnyCodec | Field

/**
 * The arguments of {@link codec}. Spelled out, not picked from {@link AttributeCodec}: a `Pick` with a
 * `Partial` instantiates the record it selects from twice over, once per codec written.
 */
export type Codec<T, A extends AttributeValue> = {
    readonly encode: (value: T) => Result<A>
    readonly decode: (attribute: AttributeValue) => Result<T>
    readonly def: Term
}

/**
 * A codec from the two directions that can fail, with the throwing pair derived.
 *
 * The one construction site. A divergence between `encode` and `unsafeEncode` would pass every round-trip test.
 */
export const codec = <T, A extends AttributeValue>(
    { encode, decode, def }: Codec<T, A>,
    // stored under `pairSlot`, and read only through `pairSlot`, so it looks unused. Keep it. A write after the build adds a second shape per codec.
    pair?: unknown,
): AttributeCodec<T, A> => {
    const built = {
        encode,
        decode,
        unsafeEncode: (value: T) => orThrow(encode(value)),
        unsafeDecode: (attribute: AttributeValue) => orThrow(decode(attribute)),
        def,
        [pairSlot]: pair,
    }
    return built
}

export type Free<F extends string> = { readonly [freeMarker]?: [F] }
export type FreeOf<C> = C extends {
    readonly [freeMarker]?: [infer F extends string]
}
    ? F
    : C extends { readonly [markedCodec]: infer Marked }
      ? FreeOf<Marked>
      : never
/**
 * The term of a list. `['some', T]` marks its one spread, of element `T`. `['none']` marks a list with no spread.
 */
export type ListTermOf<
    Items,
    Pre extends unknown[] = [],
> = Items extends readonly [infer H, ...infer R]
    ? H extends AnySpread
        ? ['list', Pre, ['some', TermOf<H>], TermsOf<R>]
        : ListTermOf<R, [...Pre, TermOf<H>]>
    : ['list', Pre, ['none'], []]

/**
 * What a {@link spread} produced. The only element of {@link list} that is not a codec.
 *
 * Written as the marked shape, not as `SpreadCodec<unknown, AttributeValue>`. `AttributeCodec` is invariant
 * in its value, so the `unknown` instance matches no real spread.
 */
export type AnySpread = {
    readonly kind: 'spread'
    readonly def: Term
    readonly [markedCodec]: AnyCodec
}

/**
 * A declaration that fills a slot with a term holding no value. `true` means the term holds no value,
 * so no value can fill the slot.
 *
 * A slot is a declared list element, or a `req` or `fill` field. `optional` and `undefinable` are not
 * slots, because the key may be absent. A list's spread is not a slot either.
 */
export type IsNeverSlot<D> = [D] extends [
    { readonly mark: 'optional' | 'undefinable' },
]
    ? false
    : HoldsNoValue<
            TermOf<D extends { readonly [markedCodec]: infer C } ? C : D>
        > extends true
      ? true
      : false

/**
 * The type of a codec that nests as one attribute. A scope field of an object takes this type
 * (`scope.ts`). The top-level map belongs to the view, not to the codec.
 * {@link object} writes its map like any codec. {@link item} writes the top level, which has no map.
 */
export type Nestable<T> = AttributeCodec<T>

/**
 * The codec a declaration marks, and the declaration itself where it is already one.
 *
 * A body hands out codecs and never fields. The mark belongs to a name of the body, and a caller that
 * asks for a name wants the codec that reads and writes it.
 */
export type Marks<C> = C extends { readonly [markedCodec]: infer Marked }
    ? Marked
    : C

/**
 * The type that a codec decodes to. The match reads the decode side, and asks that encode takes the
 * decoded type, so the erased codec decodes to `never`. The match relates no result of encode: that
 * result is the stored item, and a relation of the item to `AttributeValue` walks each field.
 * Two conditionals, because an `infer` is in scope in the true branch only.
 */
export type Decoded<C> = C extends {
    readonly [markedCodec]: AttributeCodec<infer T>
}
    ? T
    : C extends {
            readonly decode: (
                this: Closed,
                attribute: AttributeValue,
            ) => Result<infer T>
            readonly def: Term
        }
      ? C extends {
            readonly unsafeDecode: (
                this: Closed,
                attribute: AttributeValue,
            ) => T
            readonly encode: (this: Closed, value: T) => void
            readonly unsafeEncode: (this: Closed, value: T) => void
        }
          ? T
          : never
      : never

export type Attributes = Readonly<Record<string, AnyCodec>>

/**
 * The item shape that a user states with `satisfies Writes<Row>`, on the value a constructor returns.
 *
 * Not carried by `item`: that path carries {@link WritesPin}. On {@link ItemCodec} this phantom would be
 * invariant, and `satisfies ItemCodec<Pet>` would refuse every real codec.
 */
export type Writes<Written> = {
    readonly [writesMarker]?: (written: Written) => Written
}

/**
 * The pin as {@link ItemCodec} carries it. Inert until a caller names a shape.
 *
 * `item` carries this pin on the codec, under `writesMarker`. An intersection breaks the inference
 * that `tableEntry` makes from the codec, so `Rest` falls back to its default.
 *
 * `Row` is named by the caller: {@link EncodedBy} for an object, {@link EncodedVariants} for a union.
 * A union has no single shape, so the phantom is the only place its variant shape appears.
 */
export type WritesPin<Spec, Row> = unknown extends Spec
    ? unknown
    : (written: Row) => Row

/**
 * What a union of variants writes: one variant's attributes, or another's.
 *
 * A row holds exactly one variant. The shape is the union, not the merge, so a pin catches a variant
 * that drifted while the others did not. A record (`tagged`) is indexed by key, and a list (`untagged`)
 * by number: the two differ only in how they are keyed.
 */
export type EncodedVariants<Variants> = Variants extends readonly unknown[]
    ? { [V in keyof Variants]: Encoded<Variants[V]> }[number]
    : { [V in keyof Variants]: Encoded<Variants[V]> }[keyof Variants]

/**
 * A spec can pin `SS` and be told when the element stops being a string. The type form of the runtime question `member`.
 */
export type SetOf<C> = SetAttribute<AttributeOf<C>>

/** The set that holds an element of the attribute `A`, or `never`. `A` is asked whole, not by member. */
export type SetAttribute<A> = {
    [M in keyof typeof setMember]: [A] extends [Attribute<M>]
        ? Attribute<(typeof setMember)[M]>
        : never
}[keyof typeof setMember]

/**
 * The attribute a codec writes, as a type. The mirror of {@link Decoded}: the stored item holds this.
 */
export type AttributeOf<C> = C extends {
    readonly [markedCodec]: AttributeCodec<infer _Marked, infer MarkOf>
}
    ? MarkOf
    : C extends AttributeCodec<infer _Held, infer WrittenOf>
      ? WrittenOf
      : never

/**
 * The attributes a patch writes, read off the patch rather than off the whole spec.
 *
 * Optional exactly where the patch's value admits `undefined`, because the implementation skips that
 * value: a key present with no value writes no attribute.
 *
 * A lower bound on {@link Encoded}, not on {@link EncodedBy}. The type keeps the declared names only.
 */
export type EncodedPatch<Spec, Patch> = Encoded<Spec> extends infer Full
    ? show<
          {
              [K in keyof Patch as K extends keyof Full
                  ? undefined extends Patch[K]
                      ? never
                      : K
                  : never]: Written<Full, K>
          } & {
              [K in keyof Patch as K extends keyof Full
                  ? undefined extends Patch[K]
                      ? K
                      : never
                  : never]?: Written<Full, K>
          }
      >
    : never

/**
 * The attribute at `K`, without the `undefined` that optionality adds. A patch that names the key has
 * settled whether the attribute is present.
 */
export type Written<Full, K> = Exclude<Full[K & keyof Full], undefined>

/**
 * What an item writes: the declared attributes, plus what a rest policy adds.
 *
 * With a rest policy, `Rest` is the value of the open entry, and the type is a lower bound: the rest
 * codec writes names that the spec never declares. `Rest` matches the codec's closed state, because
 * {@link AttributeCodec} is invariant in its value.
 * The index takes no `undefined`: an absent field writes no entry, so the map nests as an attribute.
 */
export type EncodedBy<Spec, Rest> = [Rest] extends [undefined]
    ? Encoded<Spec>
    : Encoded<Spec> & {
          readonly [name: string]:
              | AttributeOf<Rest>
              | Written<Encoded<Spec>, keyof Encoded<Spec>>
      }

/**
 * Optional attributes are optional keys. Pinning a hand-written item against this type checks a migration.
 */
export type Encoded<Spec> = show<
    {
        [K in keyof Spec as Spec[K] extends {
            readonly mark: 'optional' | 'undefinable'
        }
            ? never
            : K]: AttributeOf<Spec[K]>
    } & {
        // an optional name at `never` writes no attribute, so the item has no such key
        [K in keyof Spec as Spec[K] extends {
            readonly mark: 'optional' | 'undefinable'
        }
            ? [AttributeOf<Spec[K]>] extends [never]
                ? never
                : K
            : never]?: AttributeOf<Spec[K]>
    }
>

/**
 * The object a codec decodes to. `undefinable` differs from {@link Encoded}, which makes it an optional key.
 * Here the key stays, because a decoded object keeps the key, and the value may be `undefined`.
 */
export type ObjectOf<Spec> = {
    [K in keyof Spec as Spec[K] extends { readonly mark: 'undefinable' }
        ? never
        : Spec[K] extends { readonly mark: 'optional' | 'undefinable' }
          ? never
          : K]: Decoded<Spec[K]>
} & {
    [K in keyof Spec as Spec[K] extends { readonly mark: 'undefinable' }
        ? K
        : never]: Decoded<Spec[K]> | undefined
} & {
    [K in keyof Spec as Spec[K] extends { readonly mark: 'undefinable' }
        ? never
        : Spec[K] extends { readonly mark: 'optional' | 'undefinable' }
          ? K
          : never]?: Decoded<Spec[K]>
}
