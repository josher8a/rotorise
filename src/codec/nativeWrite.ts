/**
 * The write of a value to the canonical value, for the marshaller `native`. The module imports no
 * interpreter. A key of a table entry with no codec adds no codec layer to the bundle.
 */
import type { AttributeValue } from './attribute'
import {
    carrying,
    DynamoNumber,
    isNumeral,
    memberOf,
    tooDeeplyNested,
} from './attribute'
import type { Result } from './result'
import { andThen, CodecError, every, everyEntry } from './result'
import { rendered } from './value'

export type NativeOptions = {
    /** Empty strings, sets and binary become `NULL` instead of failing or storing empty. */
    readonly convertEmptyValues?: boolean
    /** `undefined` inside a map, list or set is dropped instead of failing. */
    readonly removeUndefinedValues?: boolean
    /** A class instance is stored as `M` from its enumerable properties. */
    readonly convertClassInstanceToMap?: boolean
    /** A number outside the safe-integer range is stored rather than refused. */
    readonly allowImpreciseNumbers?: boolean
}

const BINARY = new Set([
    'ArrayBuffer',
    'Blob',
    'Buffer',
    'DataView',
    'File',
    'Int8Array',
    'Uint8Array',
    'Uint8ClampedArray',
    'Int16Array',
    'Uint16Array',
    'Int32Array',
    'Uint32Array',
    'Float32Array',
    'Float64Array',
    'BigInt64Array',
    'BigUint64Array',
])

// The match reads the constructor name, as the SDK does. A nameless value has no name, and `Set.has` gives false for it.
const isBinaryValue = (value: unknown): boolean =>
    BINARY.has(value?.constructor?.name as string)

/**
 * The SDK tests a `bigint` as a number and prints its digits. So `shown` and `asNumber` differ for a `bigint`.
 */
const outsideSafeRange = (
    shown: number | bigint | string,
    asNumber: number,
    options: NativeOptions,
): CodecError | undefined => {
    if (options.allowImpreciseNumbers) return undefined
    if (asNumber > Number.MAX_SAFE_INTEGER) {
        return new CodecError(
            `Number ${shown} is greater than Number.MAX_SAFE_INTEGER. Use DynamoNumber from rotorise.`,
        )
    }
    if (asNumber < Number.MIN_SAFE_INTEGER) {
        return new CodecError(
            `Number ${shown} is lesser than Number.MIN_SAFE_INTEGER. Use DynamoNumber from rotorise.`,
        )
    }
    return undefined
}

export const nativeNumber = (
    value: number | bigint,
    options: NativeOptions,
    ranged = true,
): Result<AttributeValue> => {
    if (typeof value === 'number' && ranged) {
        if (!Number.isFinite(value)) {
            return new CodecError(
                `Special numeric value ${value.toString()} is not allowed`,
            )
        }
        const unsafe = outsideSafeRange(value, value, options)
        if (unsafe) return unsafe
    }
    /**
     * The SDK checks `Number.isFinite` and the safe range, and no numeral. `5e-324` passes both checks,
     * and DynamoDB refuses it, because it is no numeral. This refusal is a deliberate divergence from the
     * SDK, in the direction of the store. A caller's `writeNumber` changes the digits, and the canonical
     * write still refuses digits that are no numeral.
     */
    const digits = value.toString()
    return isNumeral(digits)
        ? carrying('N', digits)
        : new CodecError(
              `${digits} is not a number DynamoDB stores: it takes at most 38 significant digits and magnitude 1e-130 to 9.9e125`,
          )
}

/**
 * The SDK writes a view, an `ArrayBuffer` and a `DataView` as `B`.
 */
const bytesOf = (value: unknown): Result<Uint8Array> => {
    if (value instanceof Uint8Array) return value
    if (ArrayBuffer.isView(value)) {
        return new Uint8Array(value.buffer, value.byteOffset, value.byteLength)
    }
    if (value instanceof ArrayBuffer) return new Uint8Array(value)
    // A `Blob` and a `File` read their bytes by a promise. Any other value here only has a binary
    // constructor name.
    if (
        typeof (value as { arrayBuffer?: unknown })?.arrayBuffer === 'function'
    ) {
        return new CodecError(
            `${rendered(value)} holds its bytes behind a promise, so a synchronous write cannot read them`,
        )
    }
    return new CodecError(
        `${rendered(value)} is no binary value: its constructor is named '${(value as { constructor: { name: string } }).constructor.name}', and a write reads the bytes of a view or an ArrayBuffer`,
    )
}

/**
 * The SDK drops a function, and drops `undefined` when `removeUndefinedValues` is set. The list, the
 * `Map` and the object read this one rule.
 */
const keepsEntry = (held: unknown, options: NativeOptions): boolean =>
    typeof held !== 'function' &&
    (held !== undefined || !options.removeUndefinedValues)

const keptEntries = (
    record: Record<string, unknown>,
    options: NativeOptions,
): Record<string, unknown> =>
    Object.fromEntries(
        Object.entries(record).filter(([, held]) => keepsEntry(held, options)),
    )

const enumerable = (
    value: Record<string, unknown>,
): Record<string, unknown> => {
    const entries: [string, unknown][] = []
    for (const key in value) entries.push([key, value[key]])
    return Object.fromEntries(entries)
}

const setMember = (
    member: unknown,
    kind: 'numberValue' | 'number' | 'bigint' | 'string' | 'binary' | 'other',
    write: (value: number | bigint, ranged?: boolean) => Result<DynamoNumber>,
    options: NativeOptions,
): Result<unknown> => {
    const named = member?.constructor?.name
    const primitive =
        named === 'Number' || named === 'String'
            ? (member as number | string).valueOf()
            : member
    if (kind === 'binary')
        return isBinaryValue(member) ? bytesOf(member) : member
    if (kind === 'string')
        return typeof primitive === 'string' ? primitive : member
    if (kind === 'other') return member
    // A DynamoNumber in a number-first set passes the safe-range test.
    if (member instanceof DynamoNumber) {
        if (kind !== 'number') return member
        return (
            outsideSafeRange(member.digits, Number(member.digits), options) ??
            member
        )
    }
    if (typeof primitive !== 'number' && typeof primitive !== 'bigint') {
        return member
    }
    if (kind === 'number') {
        return typeof primitive === 'bigint'
            ? (outsideSafeRange(primitive, Number(primitive), options) ??
                  write(primitive))
            : write(primitive)
    }
    // A bigint-first or DynamoNumber-first set writes digits with no range, as the SDK does.
    return write(primitive, false)
}

/** The SDK picks the writer from the first member of a set. */
const setKind = (first: unknown) =>
    first instanceof DynamoNumber
        ? 'numberValue'
        : typeof first === 'number'
          ? 'number'
          : typeof first === 'bigint'
            ? 'bigint'
            : typeof first === 'string'
              ? 'string'
              : isBinaryValue(first)
                ? 'binary'
                : 'other'

/**
 * Ported from `@aws-sdk/util-dynamodb`'s `convertToAttr`, branch for branch, not from its documentation.
 * The order of the branches is observable: an `Array` is a list before it is an object, and a `Map` is
 * a map before a class instance is refused.
 *
 * The canonical write refuses a set with two kinds of member, and a set that repeats a member. This
 * function refuses the empty set itself, with the SDK text.
 */
export const toCanonical = (
    value: unknown,
    options: NativeOptions,
    write: (value: number | bigint, ranged?: boolean) => Result<DynamoNumber>,
    /**
     * The walk stops at the bound and hands the value on unchanged. So a cyclic value reaches the
     * canonical write, which refuses it at the same bound. The SDK has no such check, and hands
     * DynamoDB a row it rejects: a deliberate divergence, in the direction of the store.
     */
    enclosing = 0,
): Result<unknown> => {
    if (value === undefined) {
        return new CodecError(
            'Pass options.removeUndefinedValues=true to remove undefined values from map/array/set.',
        )
    }
    if (value === null) return null

    if (Array.isArray(value)) {
        // The walk returns the value at the bound. The canonical write refuses it there.
        if (tooDeeplyNested(enclosing)) return value
        const kept = value.filter((item) => keepsEntry(item, options))
        return every(kept, (item) =>
            toCanonical(item, options, write, enclosing + 1),
        )
    }

    const named = value?.constructor?.name
    if (named === 'Set') {
        const members = options.removeUndefinedValues
            ? [...(value as ReadonlySet<unknown>)].filter(
                  (member) => member !== undefined,
              )
            : [...(value as ReadonlySet<unknown>)]
        if (!options.removeUndefinedValues && members.includes(undefined)) {
            return new CodecError(
                'Pass options.removeUndefinedValues=true to remove undefined values from map/array/set.',
            )
        }
        if (members.length === 0) {
            return options.convertEmptyValues
                ? null
                : new CodecError(
                      'Pass a non-empty set, or options.convertEmptyValues=true.',
                  )
        }
        const kind = setKind(members[0])
        return andThen(
            every(members, (member) => setMember(member, kind, write, options)),
            (written) => new Set(written),
        )
    }
    if (named === 'Map') {
        if (tooDeeplyNested(enclosing)) return value
        return everyEntry(
            keptEntries(
                Object.fromEntries(value as Map<string, unknown>),
                options,
            ),
            (held) => toCanonical(held, options, write, enclosing + 1),
        )
    }

    // The SDK tests `NumberValue` before a class instance, so it is a number and not a map.
    if (value instanceof DynamoNumber) return value

    // The SDK tests `!data.constructor`. A value whose `constructor` is a string or falsy is
    // no map, unless `convertClassInstanceToMap` is set.
    const isPlain =
        named === 'Object' || (!value.constructor && typeof value === 'object')
    if (isPlain) {
        if (tooDeeplyNested(enclosing)) return value
        // `for…in`, as the SDK does: enumerable and inherited. This lets
        // `convertClassInstanceToMap` reach a prototype's own accessors.
        return everyEntry(
            keptEntries(enumerable(value as Record<string, unknown>), options),
            (held) => toCanonical(held, options, write, enclosing + 1),
        )
    }

    if (isBinaryValue(value)) {
        // The SDK tests `data.length`. An `ArrayBuffer` and a `DataView` lack it, so an empty one writes
        // `B`. A typed array and a `Buffer` have a length, and an empty one writes `NULL` under
        // `convertEmptyValues`.
        return (value as { readonly length?: number }).length === 0 &&
            options.convertEmptyValues
            ? null
            : bytesOf(value)
    }
    // a boxed primitive is its primitive, by `constructor.name`, as the SDK reads it
    if (typeof value === 'boolean' || named === 'Boolean') {
        return value.valueOf()
    }
    if (typeof value === 'number' || typeof value === 'bigint') {
        return write(value)
    }
    if (named === 'Number') return write((value as number).valueOf())
    if (typeof value === 'string' || named === 'String') {
        const text = String(value)
        return text.length === 0 && options.convertEmptyValues ? null : text
    }
    // The SDK reads a class instance last. A binary view, a boolean, a number
    // and a string are no class instance.
    if (options.convertClassInstanceToMap && typeof value === 'object') {
        if (tooDeeplyNested(enclosing)) return value
        return everyEntry(
            keptEntries(enumerable(value as Record<string, unknown>), options),
            (held) => toCanonical(held, options, write, enclosing + 1),
        )
    }
    return new CodecError(
        `Unsupported type passed: ${rendered(value)}. Pass options.convertClassInstanceToMap=true to marshall typeof object as map attribute.`,
    )
}

export const numberWriter =
    (
        options: NativeOptions,
        writeNumber?: (value: number | bigint) => Result<AttributeValue>,
    ) =>
    (value: number | bigint, ranged = true): Result<DynamoNumber> =>
        andThen(
            writeNumber
                ? writeNumber(value)
                : nativeNumber(value, options, ranged),
            (written) =>
                memberOf(written) === 'N'
                    ? DynamoNumber.from(written.N as string)
                    : new CodecError(
                          'the number writer returned an attribute that is no N',
                      ),
        )

/**
 * The options are the defaults of `native`, so the value is the one that `native.encode` stores for the key.
 */
export const keyValueOf = (
    value: unknown,
): string | DynamoNumber | Uint8Array | undefined => {
    const canonical = toCanonical(value, {}, numberWriter({}))
    return typeof canonical === 'string' ||
        canonical instanceof DynamoNumber ||
        canonical instanceof Uint8Array
        ? canonical
        : undefined
}
