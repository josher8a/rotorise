/**
 * Keep this file below `denote.ts` and the constructor files. A layer-order check refuses an import back, because the import closes a cycle.
 */

import type {
    Attribute,
    AttributeName,
    AttributeValue,
    StoredItem,
} from './attribute'
import { DynamoNumber, memberOf } from './attribute'

/**
 * An empty `Set` belongs to no set family, so `shapeOf` answers `'set'`.
 */
export type Shape =
    | 'string'
    | 'number'
    | 'boolean'
    | 'binary'
    | 'set'
    | 'array'
    | 'map'
    | 'null'

/**
 * `Shape` with the three set families split. A codec term carries the base of its set, and a value does not, so no total function maps a value to a `SetSlot`.
 */
export type SetSlot = Exclude<Shape, 'set'> | 'strSet' | 'numSet' | 'binSet'

import type { Result } from './result'
import { CodecError, failed, setOwn } from './result'

/**
 * Only a plain object is a record. An array, a `Set`, a `Uint8Array` and a class instance have keys that `Object.keys` lists.
 */
export const asRecord = (
    value: unknown,
): Record<string, unknown> | undefined => {
    if (typeof value !== 'object' || value === null) return undefined
    const proto = Object.getPrototypeOf(value)
    return proto === Object.prototype || proto === null
        ? (value as Record<string, unknown>)
        : undefined
}

/** A plain index reads the prototype chain, so `held.toString` is a function and not a value. */
export const own = <T>(
    record: Readonly<Record<string, T>>,
    name: string,
): T | undefined => (Object.hasOwn(record, name) ? record[name] : undefined)

export const shapeOf = (value: unknown): Shape | undefined =>
    typeof value === 'string'
        ? 'string'
        : typeof value === 'number'
          ? 'number'
          : typeof value === 'boolean'
            ? 'boolean'
            : value === null
              ? 'null'
              : value instanceof Uint8Array
                ? 'binary'
                : value instanceof Set
                  ? 'set'
                  : Array.isArray(value)
                    ? 'array'
                    : asRecord(value)
                      ? 'map'
                      : undefined

/**
 * `String` runs the caller's `toString`, `valueOf` or `Symbol.toPrimitive`, and throws when one fails or is missing. `Object.create(null)` has none, so the conversion is caught here.
 */
export const rendered = (value: unknown): string => {
    try {
        return String(value)
    } catch {
        // its own `toString` threw, or it has none; `JSON.stringify` reads the properties directly
        try {
            return JSON.stringify(value) ?? 'a value that cannot be rendered'
        } catch {
            return 'a value that cannot be rendered'
        }
    }
}

export const describeShape = (value: unknown): string =>
    `${shapeOf(value) ?? typeof value} \`${rendered(value)}\``

export const thrownReason = (thrown: unknown): string =>
    thrown instanceof Error ? thrown.message : rendered(thrown)

/** Caller code can throw, and a throw is a refusal of the value, with the text of the throw after `prefix`. */
export const caught = <T>(run: () => T, prefix?: string): T | CodecError => {
    try {
        return run()
    } catch (thrown) {
        const reason = thrownReason(thrown)
        return new CodecError(
            prefix === undefined ? reason : `${prefix}: ${reason}`,
        )
    }
}

/**
 * Each decode entry asks this, because it reads the item from outside the program. A whole-item encode asks it too: a class instance writes a row that decodes as a plain object.
 */
export const itemRefusal = (item: unknown): CodecError | undefined =>
    asRecord(item) === undefined
        ? new CodecError(
              `an item is a plain object of attributes, and this is ${describeShape(item)}`,
          )
        : undefined

/**
 * A key whose value is `undefined` is not a name, in both directions. Matching an option on it would pick one that the other direction cannot reach.
 */
export const namesOf = (held: Record<string, unknown>) => {
    const names = new Set<string>()
    for (const name in held) {
        if (held[name] !== undefined) names.add(name)
    }
    return names
}

type AttributeCarriesOf<K extends AttributeName> = Attribute<K>[K]

const payloadOf: {
    readonly [K in AttributeName]: {
        readonly holds: (payload: unknown) => boolean
        readonly noun: string
    }
} = {
    S: { holds: (p) => typeof p === 'string', noun: 'a string' },
    N: { holds: (p) => typeof p === 'string', noun: 'a numeral string' },
    B: { holds: (p) => p instanceof Uint8Array, noun: 'bytes' },
    BOOL: { holds: (p) => typeof p === 'boolean', noun: 'a boolean' },
    NULL: { holds: (p) => p === true, noun: 'true' },
    L: { holds: Array.isArray, noun: 'an array' },
    M: { holds: (p) => asRecord(p) !== undefined, noun: 'a plain object' },
    SS: { holds: Array.isArray, noun: 'an array' },
    NS: { holds: Array.isArray, noun: 'an array' },
    BS: { holds: Array.isArray, noun: 'an array' },
}

export const notAnAttribute = (member: unknown): CodecError =>
    new CodecError(
        `a stored member is ${describeShape(member)}, and an attribute is a plain object with one member`,
    )

export const expect = <K extends AttributeName>(
    name: K,
    attribute: AttributeValue,
): Result<AttributeCarriesOf<K>> =>
    asRecord(attribute) === undefined
        ? notAnAttribute(attribute)
        : carriedBy(name, attribute)

/** The payload of `name`, for an attribute that the caller already read as a record. */
export const carriedBy = <K extends AttributeName>(
    name: K,
    attribute: AttributeValue,
): Result<AttributeCarriesOf<K>> => {
    const carried = attribute[name]
    if (carried === undefined) {
        return new CodecError(
            `expected attribute member '${name}', found '${memberOf(attribute) ?? 'none'}'`,
        )
    }
    const { holds, noun } = payloadOf[name]
    return holds(carried)
        ? (carried as AttributeCarriesOf<K>)
        : new CodecError(
              `the attribute member '${name}' holds ${describeShape(carried)}, and a stored '${name}' holds ${noun}`,
          )
}

/**
 * `===` is reference identity, and a schema literal is never the stored object, so bytes compare by content. `DynamoNumber` normalises at construction, so its digits compare the numbers.
 */
export const sameLiteral = (one: unknown, other: unknown): boolean =>
    one instanceof Uint8Array
        ? other instanceof Uint8Array &&
          one.length === other.length &&
          one.every((byte, at) => byte === other[at])
        : one instanceof DynamoNumber
          ? other instanceof DynamoNumber && one.digits === other.digits
          : one === other

/** The last arm uses `rendered`, because a value that reaches `encode` past its type can make `String` throw. */
export const namedLiteral = (one: unknown): string =>
    typeof one === 'string'
        ? `'${one}'`
        : one instanceof Uint8Array
          ? `0x${[...one].map((byte) => byte.toString(16).padStart(2, '0')).join('')}`
          : one instanceof DynamoNumber
            ? one.digits
            : rendered(one)

/**
 * Arrays, Sets, Maps and plain objects are rebuilt here, so a nested class keeps its class. `structuredClone` turns an instance of an unknown class into a plain object. Where the clone loses the class, the value is shared, because no copy keeps it. Total on a value that `copiedPerRead` approves.
 */
export const copied = (value: unknown): unknown => {
    if (typeof value !== 'object' || value === null) return value
    if (Array.isArray(value)) return value.map(copied)
    if (value instanceof Set) return new Set([...value].map(copied))
    if (value instanceof Map) {
        return new Map([...value].map(([k, v]) => [copied(k), copied(v)]))
    }
    const record = asRecord(value)
    if (record) {
        return Object.fromEntries(
            Object.entries(record).map(([k, v]) => [k, copied(v)]),
        )
    }
    const clone: unknown = structuredClone(value)
    return Object.getPrototypeOf(clone) === Object.getPrototypeOf(value)
        ? clone
        : value
}

/**
 * The read of a `fill` field that the item lacks: a copy per read where `copiedPerRead` approves, and
 * the value elsewhere. `copied`, not `structuredClone`: the copy keeps the class of each value, a
 * `DynamoNumber` included.
 */
export const fillRead = (value: unknown): (() => unknown) =>
    copiedPerRead(value) ? () => copied(value) : () => value

/**
 * Decided once, when the `fill` declaration is built. A primitive cannot change, so it is never copied. A value that `structuredClone` refuses is shared, and the clone is tried here, so no decode throws later.
 */
export const copiedPerRead = (value: unknown): boolean => {
    if (typeof value !== 'object' || value === null) return false
    try {
        structuredClone(value)
        return true
    } catch {
        return false
    }
}

const readTag = (item: StoredItem, discriminator: string): Result<string> => {
    const attribute = own(item, discriminator)
    if (attribute === undefined) {
        return new CodecError(
            `'${discriminator}' chooses the variant and the item has no such attribute`,
        )
    }
    const member = memberOf(attribute)
    if (member !== 'S' && member !== 'N') {
        return new CodecError(
            `'${discriminator}' chooses the variant, so it must be carried as 'S' or 'N', not '${member ?? 'none'}'`,
        )
    }
    const payload = expect(member, attribute)
    return failed(payload)
        ? new CodecError(
              `'${discriminator}' chooses the variant, and ${payload.message}`,
          )
        : payload
}

/** The keys have no order, so the result is a record and not a tuple. */
export const readTags = (
    item: StoredItem,
    ks: readonly string[],
): Result<Readonly<Record<string, string>>> => {
    const out: Record<string, string> = {}
    for (const name of ks) {
        const one = readTag(item, name)
        if (failed(one)) return one
        // `setOwn` keeps a key such as `__proto__` as own data.
        setOwn(out, name, one)
    }
    return out
}

/**
 * DynamoDB refuses a repeated member. A string member compares by text, and a binary member by bytes, because a `Set` compares a `Uint8Array` by identity.
 */
const repeatedAt = (
    members: readonly (string | Uint8Array)[],
): number | undefined => {
    const seen = new Set<string>()
    for (const [at, member] of members.entries()) {
        const key =
            typeof member === 'string' ? `S${member}` : `B${member.join(',')}`
        if (seen.has(key)) return at
        seen.add(key)
    }
    return undefined
}

export type SetFamily = 'SS' | 'NS' | 'BS'

/** The fault carries a position and never a member value, so a message cannot leak the data. */
export type SetFault =
    | { readonly fault: 'empty' }
    | { readonly fault: 'mistyped'; readonly at: number }
    | { readonly fault: 'repeated'; readonly at: number }

/**
 * The rule of a stored set: non-empty, each member of the family's type, and no repeated member. Every writer checks it before the write, and every reader after the read. A reader meets members of any type, so the type check is part of the rule.
 */
export const faultOfSet = (
    family: SetFamily,
    members: readonly unknown[],
): SetFault | undefined => {
    if (members.length === 0) return { fault: 'empty' }
    const typed = (member: unknown): member is string | Uint8Array =>
        family === 'BS'
            ? member instanceof Uint8Array
            : typeof member === 'string'
    const ofFamily = members.filter(typed)
    if (ofFamily.length < members.length) {
        return {
            fault: 'mistyped',
            at: members.findIndex((member) => !typed(member)),
        }
    }
    const repeated = repeatedAt(ofFamily)
    return repeated === undefined
        ? undefined
        : { fault: 'repeated', at: repeated }
}
