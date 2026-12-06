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
import type { AttributeCodec } from './build'
import { codecOfPair } from './capabilities'
import type { OpaqueNumbers } from './denote'
import {
    canonicalOpaqueTerm,
    heldPair,
    judgedBy,
    judgeWall,
    lossyOpaqueTerm,
    opaquePair,
    refuseOpaqueTerm,
} from './denote'
import type { EveryButNumberT } from './prisms'
import type { HeldT, TermMark, TermNode } from './term'

/** The canonical term is the codec itself. Each policy wraps it in a `held`. */
export const canonicalOpaque = /* @__PURE__ */ codecOfPair<
    unknown,
    AttributeValue
>(canonicalOpaqueTerm, opaquePair)
const policyCodec = (term: TermNode<'held'>): AttributeCodec<unknown> => {
    // `judgedBy` throws the wall refusal here, at construction.
    judgedBy(term, judgeWall(term))
    return codecOfPair<unknown, AttributeValue>(
        term,
        heldPair(opaquePair, term),
    )
}

export const opaquePolicies: {
    readonly [Of in opaque.Numbers]: AttributeCodec<unknown>
} = {
    lossy: /* @__PURE__ */ policyCodec(lossyOpaqueTerm),
    refuse: /* @__PURE__ */ policyCodec(refuseOpaqueTerm),
}

export function opaqueOf(): AttributeCodec<unknown> & TermMark<['opaq']>
// The outer term: `opaq` for `'lossy'`, every kind but a number for `'refuse'`.
export function opaqueOf(
    numbers: 'lossy',
): AttributeCodec<unknown> &
    TermMark<HeldT<['opaq'], ['opaq'], ['caller', 'opaqueLossy']>>
export function opaqueOf(
    numbers: 'refuse',
): AttributeCodec<unknown> &
    TermMark<HeldT<['opaq'], EveryButNumberT, ['caller', 'opaqueRefuse']>>
export function opaqueOf(numbers?: opaque.Numbers): AttributeCodec<unknown>
export function opaqueOf(numbers?: opaque.Numbers): AttributeCodec<unknown> {
    return numbers === undefined ? canonicalOpaque : opaquePolicies[numbers]
}

/** Callable as `opaque(policy)` and as a codec. `Object.assign` gives the function the codec properties. */
export const opaque: AttributeCodec<unknown> &
    TermMark<['opaq']> &
    typeof opaqueOf = /* @__PURE__ */ Object.assign(opaqueOf, canonicalOpaque)

/**
 * Non-instantiated, so it merges with the `const` above and emits no code.
 * The read side does not mirror the SDK marshaller: `N` reads as an exact `DynamoNumber`.
 */
export namespace opaque {
    /**
     * A JS scalar does not hold `N` faithfully, and a string re-encodes as `S`.
     * `'lossy'` drops the digits that a float cannot hold. `'refuse'` writes no number.
     */
    export type Numbers = OpaqueNumbers

    /**
     * Each refusal here mirrors a runtime refusal, with the same reason.
     * The runtime refuses a class instance by its prototype. A type cannot see the prototype,
     * so `Encode` types the instance as `M`.
     */
    export type Encode<T, Of extends Numbers | undefined = undefined> = [
        T,
    ] extends [never]
        ? never
        : [Of] extends [undefined]
          ? T extends DynamoNumber
              ? N
              : Encoded<T, Of>
          : Encoded<T, Of>

    /** Under a policy, a `DynamoNumber` is a class instance, so it reaches the object row. */
    type Encoded<T, Of extends Numbers | undefined> = [T] extends [never]
        ? never
        : T extends null
          ? NULL
          : T extends undefined
            ? ErrorMessage<'[opaque] DynamoDB has no attribute holding undefined; omit the key, or use `optional(...)` on a declared attribute'>
            : T extends string
              ? S
              : T extends boolean
                ? BOOL
                : T extends Uint8Array
                  ? B
                  : T extends number
                    ? Of extends 'lossy'
                        ? N
                        : Of extends 'refuse'
                          ? ErrorMessage<"[opaque] a number is undecidable without a schema: as a `number` it rounds, and as a `string` it re-encodes as `S`. Declare it with `number` or `decimal`, or opt in with `opaque('lossy')`">
                          : ErrorMessage<"[opaque] a JS number is a binary64 float, and `opaque` holds a number exactly, as a `DynamoNumber`. Build one with `DynamoNumber.from` or `DynamoNumber.fromNumber`, declare the attribute with `dynamoNumber` or `number`, or opt in with `opaque('lossy')`">
                    : T extends bigint
                      ? [Of] extends [undefined]
                          ? ErrorMessage<'[opaque] a bigint writes `N` and reads back as a `DynamoNumber`, so `1n` would not come back as `1n`. Pass `DynamoNumber.from(value.toString())`'>
                          : ErrorMessage<'[opaque] a bigint shares `N` with `number` and decodes as one, so `1n` would come back as `1`. Use `decimal` and pass `value.toString()`'>
                      : T extends ReadonlySet<infer Member>
                        ? [Member] extends [string]
                            ? SS
                            : [Member] extends [Uint8Array]
                              ? BS
                              : [Of] extends [undefined]
                                ? [Member] extends [DynamoNumber]
                                    ? NS
                                    : ErrorMessage<'[opaque] a set writes `SS`, `BS` or `NS`, and each holds one kind: every member a string, every member binary, or every member a `DynamoNumber`'>
                                : ErrorMessage<'[opaque] `NS` decodes as strings, because its members are decimal strings. Use a set of strings, or `array(number)` if the order does not matter'>
                        : T extends ReadonlyMap<unknown, unknown>
                          ? ErrorMessage<'[opaque] DynamoDB has one map member, `M`, and it decodes as a plain object. Pass an object, or use `object([string, optional(...)])` to state the value type'>
                          : T extends Date
                            ? ErrorMessage<'[opaque] only plain objects survive: `M` carries the own enumerable properties and nothing that says how to rebuild the instance. A `Date` is faithful as an ISO string'>
                            : T extends readonly (infer Element)[]
                              ? Encode<Element, Of> extends infer Written
                                  ? [Written] extends [AttributeValue]
                                      ? L<Written>
                                      : Written
                                  : never
                              : T extends object
                                ? ItemEncode<T, Of> extends infer Item
                                    ? Refused<Item> extends infer Why
                                        ? [Why] extends [never]
                                            ? M<
                                                  Item &
                                                      Readonly<
                                                          Record<
                                                              string,
                                                              | AttributeValue
                                                              | undefined
                                                          >
                                                      >
                                              >
                                            : Why
                                        : never
                                    : never
                                : ErrorMessage<'[opaque] no DynamoDB member carries this'>

    /** `L` and `M` reject an `ErrorMessage` member, so the refusal must leave the collection first. */
    type Refused<T> = Extract<T[keyof T], ErrorMessage<string>>

    /** A type cannot tell a present `undefined` from an absent key, so an optional property may be absent. */
    export type ItemEncode<
        T,
        Of extends Numbers | undefined = undefined,
    > = show<
        {
            [K in keyof T as undefined extends T[K] ? never : K]: Encode<
                T[K],
                Of
            >
        } & {
            [K in keyof T as undefined extends T[K] ? K : never]?: Encode<
                Exclude<T[K], undefined>,
                Of
            >
        }
    >

    export type Decode<A, Of extends Numbers | undefined = undefined> = [
        A,
    ] extends [never]
        ? never
        : A extends NULL
          ? null
          : A extends BOOL
            ? boolean
            : A extends N
              ? [Of] extends [undefined]
                  ? DynamoNumber
                  : Of extends 'lossy'
                    ? number
                    : ErrorMessage<"[opaque] a stored number is undecidable without a schema: as a `number` it rounds, and as a `string` it re-encodes as `S`. Declare the attribute with `number` or `decimal`, or opt in with `opaque('lossy')`">
              : A extends S
                ? string
                : A extends B
                  ? Uint8Array
                  : A extends SS
                    ? Set<string>
                    : A extends NS
                      ? [Of] extends [undefined]
                          ? Set<DynamoNumber>
                          : // A member this codec cannot write is a member it cannot read.
                            ErrorMessage<'[opaque] a stored set of numbers has no counterpart this codec can write, so reading it would re-encode as `SS`. Declare the attribute with `set(number)` or `set(decimal)`'>
                      : A extends BS
                        ? Set<Uint8Array>
                        : A extends L<infer Element>
                          ? Decode<Element, Of> extends infer Read
                              ? [Read] extends [ErrorMessage<string>]
                                  ? Read
                                  : Read[]
                              : never
                          : A extends M<infer Item>
                            ? ItemDecode<Item, Of> extends infer Read
                                ? Refused<Read> extends infer Why
                                    ? [Why] extends [never]
                                        ? Read
                                        : Why
                                    : never
                                : never
                            : ErrorMessage<'[opaque] an AttributeValue carrying no member'>

    /** `undefined` is not a member, so `Exclude` removes it before `Decode` refuses it. */
    export type ItemDecode<
        Item,
        Of extends Numbers | undefined = undefined,
    > = show<{
        [K in keyof Item]: Decode<Exclude<Item[K], undefined>, Of>
    }>
}
