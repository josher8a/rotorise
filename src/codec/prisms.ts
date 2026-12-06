import type { ErrorMessage } from '../utils'
import type { MissingCodec, RefineOptions } from './adapters'
import { fillRefusal } from './adapters'
import type { Attribute, AttributeValue, DynamoNumber } from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    AttributeOf,
    Decoded,
    Free,
    FreeOf,
} from './build'
import {
    asFloat,
    asJsNumber,
    codecOfGround,
    codecOfPair,
    literalCapability,
    numericAdapter,
    storedOnly,
} from './capabilities'
import {
    groundOf,
    judgedBy,
    neverPair,
    nullPair,
    pairOfCodec,
    refinePair,
    termOf,
} from './denote'
import type { IsUnion } from './derivedItem'
import { CodecError } from './result'
import type {
    BaseT,
    FloatText,
    FloatTexts,
    FreeTerm,
    HeldT,
    LiteralBase,
    LitT,
    NumText,
    NumTexts,
    TermMark,
    TermNode,
    TermOf,
} from './term'
import { baseOf, fillField, kindName, unboundRefs } from './term'

// a one-element list is a plain `LitT`, which `ConstantOf` reads
export type LitsT<
    K extends string,
    L extends readonly unknown[],
> = L extends readonly [infer One]
    ? LitT<K, One>
    : ['union', { -readonly [I in keyof L]: LitT<K, L[I]> }]
export type DecimalT = HeldT<BaseT<'number'>, BaseT<'string'>, 'decimalText'>
export type FloatT<I> = HeldT<I, BaseT<'number'>, ['caller', 'asFloat']>
// a set of numbers is a member: the term excludes only a bare number
export type EveryButNumberT = [
    'union',
    [
        BaseT<'string'>,
        BaseT<'boolean'>,
        BaseT<'binary'>,
        BaseT<'null'>,
        ['set', BaseT<'string'>],
        ['set', BaseT<'number'>],
        ['set', BaseT<'binary'>],
        ['list', [], ['some', ['opaq']], []],
        ['object', ['mk', Record<never, never>, ['some', ['opaq']]]],
    ],
]

/**
 * `boolean` has no set: DynamoDB has `SS`, `NS` and `BS`, and no boolean set. Four bases map onto
 * three wire members, because `number` and `decimal` are both real, and neither is a legacy spelling
 * of the other.
 */
export type SetBase = Exclude<LiteralBase, 'boolean'>

/**
 * The constant that the term of a codec decides: a literal, or a `held` over a literal, a caller's adapter included.
 * The text is the `string` of the literal term. It tells two variants apart where their decoded types are one type. The type cannot read the value of a caller's adapter, which is caller code.
 */
export type ConstantOf<C> = TermOf<C> extends [
    'prim',
    ['literal', string, infer V],
]
    ? ConstantPair<V, Decoded<C>>
    : TermOf<C> extends [
            'held',
            false,
            ['prim', ['literal', string, infer V]],
            unknown,
            [unknown, false],
            unknown,
        ]
      ? ConstantPair<V, Decoded<C>>
      : never
// a union literal names no one constant, so the pair is `never`
export type ConstantPair<V, D> = IsUnion<V> extends true ? never : [V, D]

export type SomeValue<
    Former extends string,
    L extends readonly unknown[],
> = L extends readonly []
    ? ErrorMessage<`[${Former}] a literal admits one of a non-empty set of values, and \`${Former}()\` names none; pass the values, or use \`${Former}\` itself if anything is admissible`>
    : unknown

/**
 * DynamoDB does not normalise strings, so the codec is exact in both directions.
 *
 * One name is both the codec and the constructor, so the two cannot drift apart.
 */
export type StringCodec = AttributeCodec<string, Attribute<'S'>> &
    TermMark<BaseT<'string'>> & {
        <const T extends string>(
            only: T,
        ): AttributeCodec<T, Attribute<'S'>> & TermMark<LitT<'string', T>>
        <const L extends readonly string[]>(
            ...allowed: L & SomeValue<'string', L>
        ): AttributeCodec<L[number], Attribute<'S'>> &
            TermMark<LitsT<'string', L>>
    }

export const string: StringCodec = /* @__PURE__ */ codecOfGround(
    'string',
    /* @__PURE__ */ groundOf('string'),
) as StringCodec

/**
 * The one native numeric term: DynamoDB's own number, held as {@link DynamoNumber}.
 *
 * {@link decimal} and {@link number} are adapters over this codec, because the service stores one number type.
 */
export const dynamoNumber: AttributeCodec<DynamoNumber, Attribute<'N'>> &
    TermMark<BaseT<'number'>> & {
        <const T extends DynamoNumber>(
            only: T,
        ): AttributeCodec<T, Attribute<'N'>> &
            TermMark<LitT<'number', NumText<T>>>
        // a tuple, because inference unions no two object candidates: `readonly T[]` reads `T` from
        // the first numeral and refuses a second numeral with another text
        <const T extends readonly DynamoNumber[]>(
            ...allowed: T & SomeValue<'dynamoNumber', T>
        ): AttributeCodec<T[number], Attribute<'N'>> &
            TermMark<LitsT<'number', NumTexts<T>>>
    } = /* @__PURE__ */ codecOfPair(
    /* @__PURE__ */ baseOf('number'),
    /* @__PURE__ */ groundOf('number'),
    literalCapability('number', 'dynamoNumber'),
) as never

/**
 * A `string` that is no literal passes, so a spread of `string[]` stays legal. The run time of
 * `decimal` refuses a text that `DynamoNumber.from` prints differently.
 */
export type StoredSpelling<T extends string> = string extends T
    ? unknown
    : [
            NumText<
                Extract<ReturnType<typeof DynamoNumber.from<T>>, DynamoNumber>
            >,
        ] extends [T]
      ? unknown
      : ErrorMessage<`[decimal] '${T}' is not the spelling DynamoDB stores, which returns the normalised form: no leading or trailing zeros, no exponent, no '+'`>

/**
 * No value becomes a JS number, so no value rounds.
 *
 * `encode` refuses a denormal numeral, such as `'1.50'`, and never rewrites it. DynamoDB returns the
 * normalised form, so a denormal numeral would not round-trip. {@link DynamoNumber} normalises,
 * because it holds a number. This codec hands back text, so it refuses instead.
 */
export type DecimalCodec = AttributeCodec<string, Attribute<'N'>> &
    TermMark<DecimalT> & {
        <const T extends string>(
            only: T & StoredSpelling<T>,
        ): AttributeCodec<T, Attribute<'N'>> &
            TermMark<HeldT<LitT<'number', T>, LitT<'string', T>, 'decimalText'>>
        <const L extends readonly string[]>(
            ...allowed: L & {
                [I in keyof L]: StoredSpelling<L[I]>
            } & SomeValue<'decimal', L>
        ): AttributeCodec<L[number], Attribute<'N'>> &
            TermMark<
                HeldT<LitsT<'number', L>, LitsT<'string', L>, 'decimalText'>
            >
    }
export const decimal: DecimalCodec = /* @__PURE__ */ numericAdapter<string>(
    dynamoNumber,
    /* @__PURE__ */ baseOf('string'),
    storedOnly,
    (held) => held.toString(),
    'decimalText',
) as never

/**
 * Lossy: a JS number holds about 15 digits, and `N` holds 38.
 *
 * The caller's JS number is already rounded, so this codec cannot restore the digits.
 */
export type NumberCodec = AttributeCodec<number, Attribute<'N'>> &
    TermMark<FloatT<BaseT<'number'>>> & {
        <const T extends number>(
            only: T,
        ): AttributeCodec<T, Attribute<'N'>> &
            TermMark<FloatT<LitT<'number', FloatText<T>>>>
        <const L extends readonly number[]>(
            ...allowed: L & SomeValue<'number', L>
        ): AttributeCodec<L[number], Attribute<'N'>> &
            TermMark<FloatT<LitsT<'number', FloatTexts<L>>>>
    }
export const number: NumberCodec = /* @__PURE__ */ numericAdapter<number>(
    dynamoNumber,
    /* @__PURE__ */ baseOf('number'),
    asFloat,
    asJsNumber,
    'float',
) as never

/**
 * There is no `set(boolean)`: DynamoDB has `SS`, `NS` and `BS`, and no boolean set.
 */
export type BooleanCodec = AttributeCodec<boolean, Attribute<'BOOL'>> &
    TermMark<BaseT<'boolean'>> & {
        <const T extends boolean>(
            only: T,
        ): AttributeCodec<T, Attribute<'BOOL'>> & TermMark<LitT<'boolean', T>>
        <const L extends readonly boolean[]>(
            ...allowed: L & SomeValue<'boolean', L>
        ): AttributeCodec<L[number], Attribute<'BOOL'>> &
            TermMark<LitsT<'boolean', L>>
    }

export const boolean: BooleanCodec = /* @__PURE__ */ codecOfGround(
    'boolean',
    /* @__PURE__ */ groundOf('boolean'),
) as BooleanCodec

/**
 * Named `nullValue`: `null` is a keyword, and `NULL` is the attribute type.
 *
 * Not callable: `null` has one value, so a call adds nothing.
 */
export const nullValue: AttributeCodec<null, Attribute<'NULL'>> &
    TermMark<BaseT<'null'>> = /* @__PURE__ */ codecOfPair(
    /* @__PURE__ */ baseOf('null'),
    nullPair,
)

/**
 * `binary(bytes)` compares by bytes, not by reference: two arrays with the same octets are one alternative.
 */
export type BinaryCodec = AttributeCodec<Uint8Array, Attribute<'B'>> &
    TermMark<BaseT<'binary'>> & {
        // a `Uint8Array` has no literal type, so its bytes are `string` at the type level
        (
            only: Uint8Array,
        ): AttributeCodec<Uint8Array, Attribute<'B'>> &
            TermMark<LitT<'binary', string>>
        // `LitsT` would name the array, not its bytes, so the text is `string`
        <const L extends readonly Uint8Array[]>(
            ...allowed: L & SomeValue<'binary', L>
        ): AttributeCodec<Uint8Array, Attribute<'B'>> &
            TermMark<['union', LitT<'binary', string>[]]>
    }

export const binary: BinaryCodec = /* @__PURE__ */ codecOfGround(
    'binary',
    /* @__PURE__ */ groundOf('binary'),
) as BinaryCodec

/**
 * A row is data that another writer stored, so the predicate parses it. A cast would skip that check.
 *
 * **The obligation is `is`, and it is yours.** `refine` is sound *iff* the predicate honestly decides
 * `Narrow`. Nothing here can check that, because `Narrow` is a type and `is` is a claim about it.
 *
 * - **`decode` runs `is`.** A stored value was never type-checked, so the predicate is the only check.
 * - **`encode` runs `is`.** A value that an upstream `as` forces past the type is refused, and never written.
 *
 * The term keeps the inner term, so `at` reads a literal through the refinement. The type sits
 * behind a function, where a walk of the term stops: a recursive type names its own term.
 */
export function refine<
    Wide,
    Narrow extends Wide,
    A extends AttributeValue,
    Tm = FreeTerm,
    F extends string = never,
>(
    inner: AttributeCodec<Wide, A> & TermMark<Tm> & Free<F>,
    is: (value: Wide) => value is Narrow,
    options?: RefineOptions<Narrow>,
): AttributeCodec<Narrow, A> & TermMark<['refine', Tm, () => Narrow]> & Free<F>
export function refine<Wide, Narrow extends Wide, A extends AttributeValue>(
    inner: AttributeCodec<Wide, A>,
    is: (value: Wide) => value is Narrow,
    options: RefineOptions<Narrow> = {},
): AttributeCodec<Narrow, A> {
    const what = options.describe ?? 'the expected form'

    /**
     * Generation filters the inner values. A thin filter reports through `onThinSearch`, so a short run is not silent.
     */
    // `member` reads through a refinement, so a set of a brand works. `constantOf` does not, because
    // the predicate may reject the constant.
    const term: TermNode<'refine'> = {
        kind: 'refine',
        inner: termOf(inner),
        q: {
            is: is,
            what,
            arbitrary: options.arbitrary,
            onThinSearch: options.onThinSearch,
        },
    }
    // the judgment and the pair come from the kind alone, so a bundle of `refine` holds no switch
    // over the other kinds
    judgedBy(term, undefined)
    return codecOfPair(term, refinePair(pairOfCodec(inner), term.q))
}

/**
 * Not {@link optional}: the entity always has the attribute, and the data may not.
 *
 * **The fill value must be writable by the codec it fills, and that is checked here, at the declaration.**
 * A row without the attribute reads as the fill value. A value that the codec refuses cannot be written back.
 *
 * The fill value is a value, not a thunk, so the check runs at the declaration. A fill value that
 * writes through a {@link ref} that no scope binds is checked by the {@link scope} that binds it.
 * Each read that needs the value gets a copy, so a mutable fill value cannot leak between entities.
 */
export const fill = <const C extends AnyCodec>(
    // keep the argument type, marker included. A re-declared `AttributeCodec<T, A>` drops the marker.
    inner: C,
    // `NoInfer` keeps the codec the only source of the type. Otherwise a fill value `'A'` widens to
    // `string`, and the codec refuses it.
    value: NoInfer<Decoded<C>>,
): MissingCodec<Decoded<C>, AttributeOf<C> & AttributeValue, C> &
    TermMark<['fill', TermOf<C>]> &
    Free<FreeOf<C>> => {
    const filledCodec = inner
    // a fill value that writes through an unbound `ref` is checked by the scope that binds the ref
    if (unboundRefs([termOf(filledCodec)]).size === 0)
        checkFill(filledCodec, value)
    return fillField(termOf(inner), value) as MissingCodec<
        Decoded<C>,
        AttributeOf<C> & AttributeValue,
        C
    > &
        TermMark<['fill', TermOf<C>]> &
        Free<FreeOf<C>>
}

// throws at the declaration, where the refusal belongs: a later write would show it instead
export const checkFill = (filledCodec: AnyCodec, value: unknown): void => {
    const refusal = fillRefusal(filledCodec, value)
    if (refusal) {
        throw new CodecError(
            `The fill value of \`fill\` must be a value the codec it fills can write, and this \`${kindName(filledCodec.def)}\` refuses the fill value: ${refusal.message}. A row missing the attribute would read back as the fill value and then refuse on the way out`,
        )
    }
}
/**
 * A caller's adapter pins nothing at the type, so its inner term is `never`.
 */
export type LibraryInner<N> = N extends [
    'held',
    unknown,
    infer I,
    unknown,
    [infer G, unknown],
    ...unknown[],
]
    ? [G] extends [['caller']]
        ? never
        : I
    : never

/**
 * The term that admits no value: the bottom that `meet` and `slice` return.
 *
 * A constructor, not an empty `discriminatedUnion`. An empty list is often a typo, so `never` is the one name for the bottom.
 *
 * `union` treats `never` as its zero, so `union([X, never])` is `X`.
 */
export const never: AttributeCodec<never, never> & TermMark<['never']> =
    /* @__PURE__ */ codecOfPair<never, never>({ kind: 'never' }, neverPair)
