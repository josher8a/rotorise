/**
 * `codecOfTerm` and `equip` recurse into each other, so both live in this module.
 * Each capability is a function of the term, so a slice or a meet builds the same codec.
 */
import type { Attribute, AttributeValue } from './attribute'
import { DynamoNumber, isStoredNumeral } from './attribute'
import type { AnyCodec, AttributeCodec } from './build'
import type { Pair } from './denote'
import {
    codecAtLevel,
    codecWithPair,
    heldPair,
    judged,
    judgedBy,
    judgeWall,
    literalOf,
    literalTermOf,
    pairOfCodec,
    seedPair,
    termOf,
} from './denote'
import type { Result } from './result'
import { CodecError, failed, orThrow } from './result'
import type { Body, LiteralBase, LiteralValue, Term, TermNode } from './term'
import { baseOf, isBase } from './term'
import { describeShape, namedLiteral, sameLiteral } from './value'

/**
 * A term is frozen at construction, so its cached codec cannot change.
 */
// Each read of this cache casts `<never, AttributeValue>` to the `<T, A>` of the caller through `unknown`. No argument fixes `T` and `A`, and a single cast fails with TS2352.
const codecs = new WeakMap<Term, AttributeCodec<never, AttributeValue>>()

/** A term that the judgment refuses throws. */
export const codecOfTerm = <T, A extends AttributeValue>(
    def: Term,
): AttributeCodec<T, A> => {
    const built = codecs.get(def)
    if (built) return built as unknown as AttributeCodec<T, A>
    judged(def)
    const made = equip(
        codecAtLevel<never, AttributeValue>(Object.freeze(def), 0),
        def,
    ) as AttributeCodec<never, AttributeValue>
    codecs.set(def, made)
    return made as unknown as AttributeCodec<T, A>
}

/**
 * `literalOf` refuses a non-homogeneous value set at construction, because a spread of a plain array defeats the type.
 * `DynamoNumber` refuses a numeric value that DynamoDB does not store.
 */
const literalCodec = <T extends LiteralValue>(
    base: LiteralBase,
    allowed: readonly T[],
): AttributeCodec<T, AttributeValue> => {
    const { def, pair } = literalOf(base, allowed)
    return codecOfPair<T, AttributeValue>(def, pair)
}

/**
 * Each codec comes from `codecOfTerm`, so each slot has one source. An optional field stays a field, not a codec: do not wrap it.
 */
export const slotsOf = (body: Body) => ({
    spec: Object.fromEntries(
        Object.entries(body.fields).map(([name, f]) => {
            return [name, f.mark === 'req' ? codecOfTerm(f.def) : f]
        }),
    ),
    rest: body.rest && codecOfTerm(body.rest),
})

/**
 * TypeScript cannot say that a tuple holds distinct values, so the refusal is at construction.
 */
const someAlternatives = <T extends LiteralValue>(
    base: LiteralBase,
    allowed: readonly T[],
    former: string = base,
): readonly T[] => {
    if (allowed.length === 0) {
        throw new CodecError(
            `a literal admits one of a non-empty set of values, and \`${former}()\` names none; pass the values, or use \`${former}\` itself if anything is admissible`,
        )
    }
    // the values rather than the indices, so the pair is two `T`s and not two lookups the checker
    // has to be told about; `at` recovers the position the message names
    for (const [i, one] of allowed.entries()) {
        for (const [after, other] of allowed.slice(i + 1).entries()) {
            if (sameLiteral(one, other)) {
                const at = i + 1 + after
                throw new CodecError(
                    `a literal's alternatives are distinct, and \`${former}()\` names the same value at positions ${i} and ${at}; a call of several values is a union of one-value literals, and a repeat makes a union of two options that admits one value and decides no constant`,
                )
            }
        }
    }
    return allowed
}

export const literalCapability =
    (base: LiteralBase, former: string = base) =>
    (...allowed: readonly LiteralValue[]) =>
        literalCodec(base, someAlternatives(base, allowed, former))

/**
 * `opaque` is not here: its call chooses a codec by a policy, and a term holds no policy.
 */
const equip = (codec: AnyCodec, term: Term): unknown => {
    if (term.kind === 'object') {
        // read at the first use: a scope binds its names after the terms that name them are built
        let slots: ReturnType<typeof slotsOf> | undefined
        const read = () => {
            slots ??= slotsOf(term.body)
            return slots
        }
        return Object.defineProperties(
            { ...codec },
            {
                spec: { enumerable: true, get: () => read().spec },
                rest: { enumerable: true, get: () => read().rest },
            },
        )
    }
    return literalEquip(codec, term)
}

const literalEquip = (codec: AnyCodec, term: Term): unknown => {
    const call = literalCallOf(term)
    return call === undefined ? codec : Object.assign(call, codec)
}

/**
 * Skips the judgment: a ground term and a literal choice have no premise that the constructor leaves open.
 */
export const codecOfPair = <T, A extends AttributeValue>(
    def: Term,
    pair: Pair,
    call?: (...allowed: never[]) => AnyCodec,
): AttributeCodec<T, A> => {
    const built = codecs.get(def)
    if (built) return built as unknown as AttributeCodec<T, A>
    seedPair(def, pair)
    const bare = codecWithPair<never, AttributeValue>(
        Object.freeze(def),
        pair,
        0,
    )
    const made = call === undefined ? bare : Object.assign(call, bare)
    codecs.set(def, made)
    return made as unknown as AttributeCodec<T, A>
}

export const codecOfGround = <T, A extends AttributeValue>(
    base: 'string' | 'boolean' | 'binary',
    pair: Pair,
): AttributeCodec<T, A> =>
    codecOfPair(baseOf(base), pair, literalCapability(base))

/**
 * The literal call that a term has, or nothing. Each call is a function of its own: the carrier
 * takes the properties of the codec, so one function shared by two terms would carry the `def` of
 * the last.
 */
const literalCallOf = (
    term: Term,
): ((...allowed: never[]) => AnyCodec) | undefined => {
    switch (term.kind) {
        case 'prim':
            if (term.v !== undefined || term.base === 'null') return undefined
            return term.base === 'number'
                ? literalCapability('number', 'dynamoNumber')
                : literalCapability(term.base)
        case 'held':
            if (!isBase(term.inner, 'number')) return undefined
            if (term.via === 'decimalText' && isBase(term.outer, 'string'))
                return (...allowed) => decimalCall(...allowed)
            return term.via === 'float'
                ? (...allowed) => numberCall(...allowed)
                : undefined
        default:
            return undefined
    }
}

/**
 * `held` is built in `adapters.ts`, which imports this file, so the term is built here directly.
 * The term of `number` holds a `DynamoNumber`, so it cannot be the membership test for a JS float.
 */
export const numericAdapter = <T>(
    inner: AnyCodec,
    outer: Term,
    into: (value: T) => Result<DynamoNumber>,
    outOf: (held: DynamoNumber) => Result<T>,
    via?: 'decimalText' | 'float',
): AttributeCodec<T, Attribute<'N'>> => {
    const term: TermNode<'held'> = {
        kind: 'held',
        inner: termOf(inner),
        outer,
        f: into,
        g: outOf,
        ...(via ? { via } : {}),
    }
    // the judgment and the pair come from the kind alone, so a bundle of a numeric adapter holds
    // no switch over the other kinds
    judgedBy(term, judgeWall(term))
    return codecOfPair<T, Attribute<'N'>>(
        term,
        heldPair(pairOfCodec(inner), term),
        literalCallOf(term),
    )
}

/**
 * The type is checked here, not in `isStoredNumeral`. A pattern coerces, so `['1']` would match it.
 * The emitter recognises the predicate by reference, so the predicate stays on `string`.
 */
export const storedOnly = (value: string): Result<DynamoNumber> =>
    typeof value !== 'string'
        ? new CodecError(
              `${describeShape(value)} is not a string, and \`decimal\` holds the digits as text — a codec's input is typed, so this is a value that reached \`encode\` past its type`,
          )
        : isStoredNumeral(value)
          ? DynamoNumber.from(value)
          : new CodecError(
                `'${value}' is not a numeral DynamoDB stores unchanged; it accepts at most 38 significant digits, magnitude 1e-130 to 9.9e125, and returns the normalised form (no leading or trailing zeros, no exponent, no '+')`,
            )

const decimalCall = (...allowed: readonly string[]) => {
    const stored = allowed.map((one) => orThrow(storedOnly(one)))
    return numericAdapter<string>(
        literalCapability('number', 'decimal')(...stored),
        // the held side is the texts the adapter hands the caller, so the view is exact
        literalTermOf(
            'string',
            stored.map((held) => held.toString()),
        ),
        storedOnly,
        (held) => held.toString(),
        'decimalText',
    )
}

export const asFloat = (value: number): Result<DynamoNumber> =>
    DynamoNumber.fromNumber(value)

/**
 * A value that is not a number is about the caller's type, so this check names the type. Without the
 * check, `DynamoNumber` answers for the type, and `number(0, 'A')` reports a `NaN` rule.
 */
const numericAlternatives = (
    allowed: readonly number[],
): readonly DynamoNumber[] => {
    const held: DynamoNumber[] = []
    const outside: number[] = []
    let firstRefusal: CodecError | undefined
    for (const one of allowed) {
        if (typeof one !== 'number') {
            throw new CodecError(
                `\`number(...)\` admits number values, and ${namedLiteral(one)} is not one`,
            )
        }
        const carried = asFloat(one)
        if (failed(carried)) {
            outside.push(one)
            firstRefusal ??= carried
        } else {
            held.push(carried)
        }
    }
    if (outside.length === 1 && firstRefusal) throw firstRefusal
    if (outside.length > 1) {
        throw new CodecError(
            `${outside.map(namedLiteral).join(', ')} are not numbers DynamoDB stores: it takes at most 38 significant digits and magnitude 1e-130 to 9.9e125, and has no NaN and no Infinity`,
        )
    }
    return held
}

/**
 * Reading rounds. Rounding is a declared cost. Rounding out of the stored range is refused, because
 * the number could not be written back.
 */
export const asJsNumber = (held: DynamoNumber): Result<number> => {
    const value = held.toNumber()
    // Rounding is monotone, so a float inside these bounds has a shortest spelling inside the stored range.
    const magnitude = Math.abs(value)
    if (value === 0 || (magnitude >= 1e-129 && magnitude <= 1e125)) return value
    return failed(DynamoNumber.fromNumber(value))
        ? new CodecError(
              `'${held.toString()}' rounds to ${String(value)}, which is outside what DynamoDB stores, so \`number\` cannot write it back; read this attribute with \`dynamoNumber\` or \`decimal\`, which do not round`,
          )
        : value
}

/**
 * The held side is the literal of the inner term, so the caller view is exact, as the view of
 * `decimal('1')` is. A float writes one spelling, so the inner literal names the values one to one.
 */
const numberCall = (...allowed: readonly number[]) => {
    const inner = literalCapability('number')(...numericAlternatives(allowed))
    return numericAdapter<number>(
        inner,
        termOf(inner),
        asFloat,
        asJsNumber,
        'float',
    )
}
