/**
 * The marshaller of `@aws-sdk/util-dynamodb`, as a codec, for a migration of a table it wrote.
 *
 * The port writes the stored data of the SDK, not its bytes. The SDK writes the form that the caller
 * holds, and the store returns a normal form. The port writes the normal form through the canonical
 * `opaque`.
 *
 * A numeral is a digit string that DynamoDB accepts as an `N`. The normal form is the spelling that the
 * store returns, such as `1000000000000000000000000000000` for `1e30`.
 *
 * The write gates on `isNumeral`, and the read gates on `isNumeral` and on the normal form. So each
 * value that the write produces passes the read. Both halves refuse an empty set, a set with a
 * repeated member, and a set with members of two families. The SDK returns or writes these sets.
 *
 * A `Blob` and a `File` are refused. Their bytes sit behind a promise, and a synchronous write cannot
 * read them.
 *
 * A key named `__proto__` is an attribute. The SDK assigns keys into a plain object, which sets a
 * prototype instead.
 */

import type { ErrorMessage, show } from '../utils'
import type {
    AttributeValue,
    B,
    BOOL,
    BS,
    DynamoNumber,
    L,
    M,
    N,
    NS,
    NULL,
    S,
    SS,
} from './attribute'
import { codecOfPair } from './capabilities'
import type { AttributeCodec, Result } from './codec'
import { andThen, CodecError, every } from './codec'
import {
    heldPair,
    judgedBy,
    judgeWall,
    mapNumberLeaves,
    opaquePair,
    opaqueTerms,
} from './denote'
import type { NativeOptions } from './nativeWrite'
import { numberWriter, toCanonical } from './nativeWrite'
import type { HeldT, TermMark, TermNode } from './term'

/**
 * The canonical read refuses each `N` that is not in normal form before this function runs, so a
 * digit string that `Number` reads loosely, such as `''` or `'0x10'`, never reaches this function.
 */
const fromNativeNumber = (digits: string): Result<unknown> => {
    const asNumber = Number(digits)
    const wide =
        asNumber > Number.MAX_SAFE_INTEGER || asNumber < Number.MIN_SAFE_INTEGER
    // the SDK returns an infinite number as a number, not as a BigInt
    if (!wide || !Number.isFinite(asNumber)) return asNumber
    try {
        return BigInt(digits)
    } catch {
        return new CodecError(
            `${digits} can't be converted to BigInt. Set options.wrapNumbers to get string value.`,
        )
    }
}

/**
 * Repeated members are refused before this runs, so the `Set` keeps each member.
 */
const toHeld = (
    read: unknown,
    readNumber: (digits: string) => Result<unknown>,
): Result<unknown> =>
    mapNumberLeaves(
        read,
        (stored) => readNumber(stored.digits),
        (members, walk) =>
            andThen(every([...members], walk), (held) => new Set(held)),
    )

/**
 * Both sides are `opaq`, because the adapter is a function that the term cannot read. The tag names
 * the adapter as the caller's `native`, so `nullable` refuses `native` as the run time does.
 */
type NativeTerm = HeldT<['opaq'], ['opaq'], ['caller', 'native']>

const configured = (
    options: native.Options = {},
    deviations: native.Deviations = {},
): AttributeCodec<unknown> & TermMark<NativeTerm> => {
    // a deviation writer takes the number alone, so the options reach the port's own writer
    const write = numberWriter(options, deviations.writeNumber)
    const read = deviations.readNumber ?? fromNativeNumber
    const term: TermNode<'held'> = {
        kind: 'held',
        inner: opaqueTerms.canonical,
        outer: opaqueTerms.canonical,
        f: (value: unknown) => toCanonical(value, options, write),
        g: (held: unknown) => toHeld(held, read),
        via: 'native',
    }
    judgedBy(term, judgeWall(term))
    return codecOfPair<unknown, AttributeValue>(
        term,
        heldPair(opaquePair, term),
    )
}

/**
 * Callable and a codec, so `native.encode` and `native.Encode` share one name.
 */
export const native: native.Codec &
    ((
        options?: native.Options,
        deviations?: native.Deviations,
    ) => native.Codec) = Object.assign(
    (options: native.Options = {}, deviations: native.Deviations = {}) =>
        configured(options, deviations),
    configured(),
)

/**
 * The types of `native`. Options that a type cannot see are not reflected in a shape.
 */
export namespace native {
    export interface Codec
        extends AttributeCodec<unknown>,
            TermMark<NativeTerm> {}

    export type Options = NativeOptions

    /**
     * A deviation changes the number type, and not the numerals. The canonical `opaque` still refuses
     * a non-numeral on each side. A deviation is not an SDK option, so no SDK check reads it.
     */
    export type Deviations = {
        readonly readNumber?: (digits: string) => Result<unknown>
        readonly writeNumber?: (
            value: number | bigint,
        ) => Result<AttributeValue>
    }

    export type Encode<
        T,
        Of extends Options = Record<never, never>,
    > = EncodeWith<
        T,
        Of['convertEmptyValues'] extends true ? true : false,
        Of['removeUndefinedValues'] extends true ? true : false
    >

    /**
     * The options resolved to booleans once. A conditional on `Of[...]` at each node of a recursive
     * type re-instantiates the whole chain.
     */
    type EncodeWith<T, Empties extends boolean, Drops extends boolean> = [
        T,
    ] extends [never]
        ? never
        : T extends null
          ? NULL
          : T extends boolean
            ? BOOL
            : T extends number | bigint | DynamoNumber | BoxedNumber
              ? N
              : T extends string | BoxedString
                ? OrNull<S, T, '', Empties>
                : T extends Promised
                  ? never
                  : T extends ArrayBufferView | ArrayBuffer
                    ? OrNull<B, unknown, never, Empties>
                    : T extends ReadonlySet<infer Member> & {
                            // a Map satisfies ReadonlySet by structure, so a get excludes the set branch
                            readonly get?: never
                        }
                      ? OrNull<
                            SetFamily<Dropped<Member, Drops>>,
                            unknown,
                            never,
                            Empties
                        >
                      : T extends readonly (infer Element)[]
                        ? Dropped<Element, Drops> extends infer Kept
                            ? [Kept] extends [never]
                                ? ErrorMessage<'[native] a list holds `undefined`, which is refused unless `removeUndefinedValues` is set'>
                                : ListOf<
                                      EncodeWith<
                                          Exclude<Kept, Fn>,
                                          Empties,
                                          Drops
                                      >
                                  >
                            : never
                        : T extends object
                          ? MapOf<
                                ItemEncodeWith<MapAsRecord<T>, Empties, Drops>
                            >
                          : never

    /**
     * The conditional states the constraint of `M` and `L`. Without it, the checker proves the
     * constraint on the generic declaration, and the proof walks the whole recursive type. The type
     * tests of concrete values pin the attribute that each branch writes.
     */
    type MapOf<X> = [X] extends [
        Readonly<Record<string, AttributeValue | undefined>>,
    ]
        ? M<X>
        : never
    type ListOf<X> = [X] extends [AttributeValue] ? L<X> : never

    type MapAsRecord<T> = T extends ReadonlyMap<unknown, infer Value>
        ? { readonly [key: string]: Value }
        : T

    /**
     * The type reads shape, and the run time reads the constructor name. An object with all six members
     * is `never` in the type, and the run time writes it as a map.
     */
    type Promised = {
        readonly size: number
        readonly type: string
        readonly arrayBuffer: () => Promise<ArrayBuffer>
        readonly slice: Fn
        readonly stream: Fn
        readonly text: () => Promise<string>
    }

    /**
     * No row for a boxed `Boolean`: a class with `valueOf(): boolean` would read as a `BOOL`, and the
     * run time writes it as a map.
     */
    // biome-ignore lint/complexity/noBannedTypes: `Number` is the type of `new Number(1)`
    type BoxedNumber = Number
    // biome-ignore lint/complexity/noBannedTypes: `String` is the type of `new String('a')`
    type BoxedString = String

    /** A member that the marshaller drops from a map and from a list: a function. */
    type Fn = (...args: never[]) => unknown

    /**
     * `never` where the set is refused: a member of two families, or an `undefined` member that nothing
     * removes. The conditional distributes over `Member`, so a union of two families yields `never`.
     * The family `'X'` is a family that no set admits.
     */
    type SetFamily<Member> = [Member] extends [never]
        ? never
        : (
                Member extends string
                    ? 'S'
                    : Member extends number | bigint | DynamoNumber
                      ? 'N'
                      : Member extends ArrayBufferView | ArrayBuffer
                        ? 'B'
                        : 'X'
            ) extends infer Family
          ? [Family] extends ['S']
              ? SS
              : [Family] extends ['N']
                ? NS
                : [Family] extends ['B']
                  ? BS
                  : never
          : never

    /**
     * A type cannot see that a string, a set or a binary is empty, so `NULL` joins each of them when
     * `convertEmptyValues` is on. `Empty` is the value that becomes `NULL`, and `Value` is the type that
     * the test reads.
     */
    type OrNull<
        Member,
        Value,
        Empty,
        Empties extends boolean,
    > = Empties extends true
        ? [Empty] extends [never]
            ? Member | NULL
            : Empty extends Value
              ? Value extends Empty
                  ? NULL
                  : Member | NULL
              : Member
        : Member

    type Dropped<Element, Drops extends boolean> = [Element] extends [
        Exclude<Element, undefined>,
    ]
        ? Element
        : Drops extends true
          ? Exclude<Element, undefined>
          : never

    /**
     * An optional key follows `removeUndefinedValues`. The default refuses a key that holds `undefined`,
     * and a type cannot see that from an absent key, so the type stays permissive.
     */
    export type ItemEncode<
        T,
        Of extends Options = Record<never, never>,
    > = ItemEncodeWith<
        T,
        Of['convertEmptyValues'] extends true ? true : false,
        Of['removeUndefinedValues'] extends true ? true : false
    >

    type ItemEncodeWith<
        T,
        Empties extends boolean,
        Drops extends boolean,
    > = show<
        {
            [K in keyof T as undefined extends T[K]
                ? never
                : [Extract<T[K], Fn>] extends [never]
                  ? K
                  : never]: EncodeWith<T[K], Empties, Drops>
        } & {
            [K in keyof T as undefined extends T[K]
                ? [Exclude<T[K], undefined | Fn>] extends [never]
                    ? never
                    : K
                : [Extract<T[K], Fn>] extends [never]
                  ? never
                  : [Exclude<T[K], Fn>] extends [never]
                    ? never
                    : K]?: EncodeWith<
                Exclude<T[K], undefined | Fn>,
                Empties,
                Drops
            >
        }
    >

    /**
     * `Numbers` is the parameter because marshallers disagree on the read of `N`. The SDK reads a
     * `number`, widening to `bigint`, and a marshaller that keeps the digits reads a `string`.
     * A binary reads as the `Uint8Array` of its bytes, so an `ArrayBuffer` or a `DataView` writes the same data.
     */
    export type Decode<A, Numbers = number | bigint> = A extends NULL
        ? null
        : A extends BOOL
          ? boolean
          : A extends N
            ? Numbers
            : A extends S
              ? string
              : A extends B
                ? Uint8Array
                : A extends SS
                  ? Set<string>
                  : A extends NS
                    ? Set<Numbers>
                    : A extends BS
                      ? Set<Uint8Array>
                      : A extends L<infer Of>
                        ? Decode<Of, Numbers>[]
                        : A extends M<infer Of>
                          ? show<{
                                [K in keyof Of]: Decode<Of[K], Numbers>
                            }>
                          : never

    export type ItemDecode<Item, Numbers = number | bigint> = show<{
        [K in keyof Item]: Decode<Item[K], Numbers>
    }>
}
