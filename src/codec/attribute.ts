/**
 * Structurally identical to the AWS SDK's `AttributeValue`, so values pass without adapters.
 * Stricter than the SDK: `ExactlyOne` shuts out the other members.
 */

import { CodecError, failed, type Result } from './result'

/**
 * The `never` keys shut out the other members. An open object type admits `{ S, N }` as `{ S }`.
 */
type ExactlyOne<T> = {
    [K in keyof T]-?: { readonly [key in K]-?: T[key] } & {
        readonly [other in Exclude<keyof T, K>]?: never
    }
}[keyof T]

export interface AttributeCarries {
    readonly S: string
    readonly N: string
    readonly B: Uint8Array
    readonly SS: readonly string[]
    readonly NS: readonly string[]
    readonly BS: readonly Uint8Array[]
    readonly M: { readonly [name: string]: AttributeValue }
    readonly L: readonly AttributeValue[]
    readonly BOOL: boolean
    readonly NULL: boolean
}

export type AttributeName = keyof AttributeCarries

export type AttributeValue = ExactlyOne<AttributeCarries>

export type Attribute<K extends AttributeName> = {
    readonly [key in K]-?: AttributeCarries[key]
} & {
    readonly [other in Exclude<AttributeName, K>]?: never
}

export type AttributeMap = { readonly [name: string]: AttributeValue }

/**
 * Reading treats a missing attribute and `undefined` alike. An optional property holds `undefined`,
 * which the index signature of `AttributeValue` refuses.
 */
export type StoredItem = {
    readonly [name: string]: AttributeValue | undefined
}

export const carrying = <K extends AttributeName>(
    name: K,
    value: AttributeCarries[K],
): Carrying<K> => {
    // one literal for each member: a computed key gives an object that the engine cannot shape.
    // The type refuses another name, so the default arm is a broken invariant of the caller.
    // A table of makers typed by the mapped type drops the casts, and it slows `encode`.
    switch (name) {
        case 'S':
            return { S: value } as Carrying<K>
        case 'N':
            return { N: value } as Carrying<K>
        case 'B':
            return { B: value } as Carrying<K>
        case 'SS':
            return { SS: value } as Carrying<K>
        case 'NS':
            return { NS: value } as Carrying<K>
        case 'BS':
            return { BS: value } as Carrying<K>
        case 'M':
            return { M: value } as Carrying<K>
        case 'L':
            return { L: value } as Carrying<K>
        case 'BOOL':
            return { BOOL: value } as Carrying<K>
        case 'NULL':
            return { NULL: value } as Carrying<K>
        default:
            throw new Error(
                `carrying: '${String(name)}' is no member of an attribute`,
            )
    }
}

/**
 * {@link Attribute} does not distribute, so `Attribute<'SS' | 'NS'>` is no attribute. A member decided at
 * runtime is one of the members, not their intersection.
 */
export type Carrying<K extends AttributeName> = K extends unknown
    ? Attribute<K>
    : never

/**
 * The parameter type refuses a list that omits a name of {@link AttributeName}, so a member that DynamoDB
 * adds is a type error here.
 */
const completeNames = <const T extends readonly AttributeName[]>(
    names: T &
        ([Exclude<AttributeName, T[number]>] extends [never] ? unknown : never),
): T => names

const memberNames = completeNames([
    'S',
    'N',
    'B',
    'SS',
    'NS',
    'BS',
    'M',
    'L',
    'BOOL',
    'NULL',
])

const members: ReadonlySet<string> = new Set(memberNames)
const isMember = (name: string): name is AttributeName => members.has(name)

/**
 * A stored attribute has one key, so the read takes that key where the key is a member. Any other
 * attribute takes the first member in the order of `memberNames`. A `for...in` costs less than ten
 * reads of absent keys.
 */
export const memberOf = (value: AttributeValue): AttributeName | undefined => {
    let only: string | undefined
    let count = 0
    for (const name in value) {
        only = name
        count++
        if (count > 1) break
    }
    if (
        count === 1 &&
        only !== undefined &&
        isMember(only) &&
        value[only] !== undefined
    )
        return only
    for (const name of memberNames) {
        if (value[name] !== undefined) return name
    }
    return undefined
}

export const isNumeral = (s: string): boolean => {
    const value = numeralValue(s)
    return value !== undefined && accepted(value)
}

/** Sign, significant digits, and the place of the point. Two spellings of one value give one record. */
type NumeralValue = {
    readonly sign: '' | '-'
    readonly digits: string
    /** The place of the point, counted from the left of the digits. */
    readonly point: number
}

const ZERO = 48
const NINE = 57
const MINUS = 45
const PLUS = 43
const POINT = 46
/** DynamoDB stores at most this many significant digits of a number. */
const MAX_DIGITS = 38
/**
 * A value is `0.digits × 10^point`. The least accepted value, 1E-130, has point -129, so the bound is exclusive.
 */
const MIN_POINT_EXCLUSIVE = -130
/** The point of the greatest accepted value, 9.9E+125. */
const MAX_POINT = 126

/** Reads the plain forms without a regular expression. `null` sends other text to the expression in {@link numeralValue}. */
const plainNumeralValue = (s: string): NumeralValue | undefined | null => {
    const end = s.length
    const signed = s.charCodeAt(0)
    const negative = signed === MINUS
    let at = negative || signed === PLUS ? 1 : 0
    const wholeAt = at
    while (at < end && s.charCodeAt(at) >= ZERO && s.charCodeAt(at) <= NINE)
        at++
    const wholeEnd = at
    if (wholeEnd === wholeAt) return null
    let fractionAt = end
    let fractionEnd = end
    if (at < end) {
        if (s.charCodeAt(at) !== POINT) return null
        fractionAt = ++at
        while (at < end && s.charCodeAt(at) >= ZERO && s.charCodeAt(at) <= NINE)
            at++
        if (at !== end || at === fractionAt) return null
        fractionEnd = at
    }
    const wholeLength = wholeEnd - wholeAt
    const count = wholeLength + (fractionEnd - fractionAt)
    const digitAt = (n: number): number =>
        s.charCodeAt(
            n < wholeLength ? wholeAt + n : fractionAt + n - wholeLength,
        )
    let first = 0
    while (first < count && digitAt(first) === ZERO) first++
    if (first === count)
        return {
            sign: negative ? '-' : '',
            digits: '',
            point: wholeLength - first,
        }
    let last = count
    while (digitAt(last - 1) === ZERO) last--
    // the digits lie in the whole part, the fraction, or both.
    const digits =
        last <= wholeLength
            ? s.slice(wholeAt + first, wholeAt + last)
            : first >= wholeLength
              ? s.slice(
                    fractionAt + first - wholeLength,
                    fractionAt + last - wholeLength,
                )
              : s.slice(wholeAt + first, wholeEnd) +
                s.slice(fractionAt, fractionAt + last - wholeLength)
    return { sign: negative ? '-' : '', digits, point: wholeLength - first }
}

/** The length of the text that {@link DynamoNumber.spelled} writes, computed without the text. */
const spelledLength = ({ sign, digits, point }: NumeralValue): number =>
    digits === ''
        ? 1
        : sign.length +
          (point <= 0
              ? 2 - point + digits.length
              : point >= digits.length
                ? point
                : digits.length + 1)

const numeralValue = (s: string): NumeralValue | undefined => {
    const plain = plainNumeralValue(s)
    if (plain !== null) return plain
    const parts =
        /^(?<sign>[+-]?)(?<whole>\d+)(?:\.(?<fraction>\d+))?(?:[eE](?<exponent>[+-]?\d+))?$/.exec(
            s,
        )
    if (parts?.groups === undefined) return undefined
    const { sign, whole, fraction, exponent } = parts.groups
    if (whole === undefined) return undefined
    const all = whole + (fraction ?? '')
    const lead = all.length - all.replace(/^0+/, '').length
    return {
        sign: sign === '-' ? '-' : '',
        digits: all.slice(lead).replace(/0+$/, ''),
        point: whole.length + Number(exponent ?? '0') - lead,
    }
}

/**
 * DynamoDB accepts at most 38 significant digits, and a magnitude from `1e-130` to `9.9e125`.
 * Zero has no digits, so the magnitude does not apply to it.
 */
const accepted = (value: NumeralValue): boolean =>
    value.digits.length <= MAX_DIGITS &&
    (value.digits === '' ||
        (value.point > MIN_POINT_EXCLUSIVE && value.point <= MAX_POINT))

/**
 * DynamoDB returns a smaller set than it accepts: no `+`, no extra zeros at the ends, no exponent, and one
 * spelling of zero. The real service returned these forms unchanged. That set is the normal spelling, so a
 * numeral is stored exactly when it normalises to itself.
 */
export const isStoredNumeral = (s: string): boolean => {
    const read = DynamoNumber.from(s)
    return !failed(read) && read.digits === s
}

/** The stored text of a literal numeral, computed at the type. `string` for a non-literal, and for an exponent. */
type NormalNumeral<T extends string> = string extends T
    ? string
    : T extends `-${infer Magnitude}`
      ? Signed<'-', NormalMagnitude<Magnitude>>
      : T extends `+${infer Magnitude}`
        ? Signed<'', NormalMagnitude<Magnitude>>
        : Signed<'', NormalMagnitude<T>>

type Signed<Sign extends string, M extends string> = string extends M
    ? string
    : M extends '0'
      ? '0'
      : `${Sign}${M}`

type NormalMagnitude<T extends string> =
    T extends `${infer Whole}.${infer Fraction}`
        ? [AllDigits<Whole>, AllDigits<Fraction>] extends [true, true]
            ? Joined<TrimLeadingZeros<Whole>, TrimTrailingZeros<Fraction>>
            : string
        : AllDigits<T> extends true
          ? Joined<TrimLeadingZeros<T>, ''>
          : string

type Joined<
    Whole extends string,
    Fraction extends string,
> = `${Whole extends '' ? '0' : Whole}${Fraction extends '' ? '' : `.${Fraction}`}`

type Digit = '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9'

type AllDigits<T extends string> = T extends `${Digit}${infer Rest}`
    ? Rest extends ''
        ? true
        : AllDigits<Rest>
    : false

type TrimLeadingZeros<T extends string> = T extends `0${infer Rest}`
    ? TrimLeadingZeros<Rest>
    : T

type TrimTrailingZeros<T extends string> = T extends `${infer Rest}0`
    ? TrimTrailingZeros<Rest>
    : T

/**
 * Nothing here rounds: the digits are the value, so 38 significant digits survive.
 * `number` is lossy by construction, and `decimal` compares as text. A caller takes the cost of its carrier.
 *
 * `S` is the literal text where {@link DynamoNumber.from} computes it, and `string` elsewhere.
 */
export class DynamoNumber<S extends string = string> {
    /** Always a stored numeral: the constructor is the only way in, and it normalises. */
    readonly digits: S

    private constructor(digits: S) {
        this.digits = digits
    }

    /**
     * A generic class narrows `instanceof` to its `any` instance, which admits any value as a numeral.
     * The predicate states the one fact the test proves: some numeral.
     */
    static [Symbol.hasInstance](value: unknown): value is DynamoNumber {
        return (
            typeof value === 'object' &&
            value !== null &&
            Object.prototype.isPrototypeOf.call(DynamoNumber.prototype, value)
        )
    }

    /**
     * Not through a JS number: `String(Number(...))` writes exponent form, which the store never returns.
     */
    private static spelled({ sign, digits, point }: NumeralValue): string {
        // The store keeps one spelling of zero.
        if (!digits) return '0'

        return (
            sign +
            (point <= 0
                ? `0.${'0'.repeat(-point)}${digits}`
                : point >= digits.length
                  ? digits + '0'.repeat(point - digits.length)
                  : `${digits.slice(0, point)}.${digits.slice(point)}`)
        )
    }

    /**
     * The digits are normalised here: `from('1.50')` and `from('1.5')` are one value. The store returns
     * only its normal form, so a carrier with another spelling breaks equality and round trips.
     *
     * The literal overload gives the normal text as a type. The implementation returns `string`, so the
     * overload is an unchecked claim.
     */
    static from<const T extends string>(
        digits: T,
    ): Result<DynamoNumber<NormalNumeral<T>>>
    static from(digits: string): Result<DynamoNumber> {
        const plain = plainNumeralValue(digits)
        const value = plain === null ? numeralValue(digits) : plain
        if (value === undefined || !accepted(value))
            return new CodecError(
                `'${digits}' is not a number DynamoDB stores: it takes at most 38 significant digits and magnitude 1e-130 to 9.9e125`,
            )
        // another plain spelling of the value only adds characters, so a plain numeral of the normal length is the normal spelling
        return new DynamoNumber(
            plain !== null && digits.length === spelledLength(value)
                ? digits
                : DynamoNumber.spelled(value),
        )
    }

    /** The only lossy boundary: the float rounds before this call. Carry the digits when that matters. */
    static fromNumber(value: number): Result<DynamoNumber> {
        return Number.isFinite(value)
            ? DynamoNumber.from(String(value))
            : new CodecError(
                  `${String(value)} is not a number DynamoDB stores: it has no NaN and no Infinity`,
              )
    }

    toString(): string {
        return this.digits
    }

    /** Lossy above about 15 significant digits. Named `toNumber`, not `valueOf`, so no conversion is implicit. */
    toNumber(): number {
        return Number(this.digits)
    }

    /** Digits are normalised, so equal numbers have equal digits. */
    equals(other: DynamoNumber): boolean {
        return this.digits === other.digits
    }
}

export type S = Attribute<'S'>
export type N = Attribute<'N'>
export type B = Attribute<'B'>
export type BOOL = Attribute<'BOOL'>
export type NULL = Attribute<'NULL'>
export type SS = Attribute<'SS'>
export type NS = Attribute<'NS'>
export type BS = Attribute<'BS'>

export type L<
    Of extends AttributeValue | readonly AttributeValue[] = AttributeValue,
> = {
    /**
     * `Of` is one element type, or a tuple of them. A tuple gives a fixed list, such as `L<[S, N]>`.
     * The brackets stop a union `Of` from distributing over the list.
     */
    readonly L: [Of] extends [readonly AttributeValue[]]
        ? Of
        : readonly (Of & AttributeValue)[]
} & { readonly [other in Exclude<AttributeName, 'L'>]?: never }

/** Optional keys admit `undefined`, so `Of` accepts an optional attribute. */
export type M<
    Of extends Readonly<
        Record<string, AttributeValue | undefined>
    > = AttributeMap,
> = { readonly M: Of } & {
    readonly [other in Exclude<AttributeName, 'M'>]?: never
}

/**
 * The DynamoDB limit on nested document types, per its data types reference. Only `L` and `M` count,
 * so 32 nested lists holding a string are accepted and 33 are refused.
 * A live table that disagrees differs by one. Only this constant, and the tests that pin it, change.
 */
export const MAX_DOCUMENT_NESTING = 32

/**
 * Returns the reason, not a `CodecError`, because `./result` imports this file.
 * Asked before recursing, so a deep input is refused before the call stack runs out.
 * `enclosing` counts the `L` and `M` levels that enclose the value. An item attribute has 0.
 * A public `encode` starts the count at `0`. `at` starts it at the level of its path.
 */
export const tooDeeplyNested = (enclosing: number): string | undefined =>
    enclosing >= MAX_DOCUMENT_NESTING
        ? `nesting reaches ${enclosing + 1} levels of list and map, and DynamoDB stores at most ${MAX_DOCUMENT_NESTING} — the write would be rejected`
        : undefined
