/**
 * **The caller code that a vector may hold**: each adapter and each predicate of the pool is a named
 * generator of this module.
 *
 * A term holds caller code as a function, and a function has no print. The Lean side binds each one
 * as a variable, so a verdict holds for every function. The run time needs one function to build a
 * codec: a `fill` writes its value through the adapter at construction. So the pool takes each
 * function from here, and the printer of the type vectors prints the call that made it. The printed
 * source then builds the codec that the pool built. A function that no generator made has no print,
 * and the printer refuses it.
 */
import { isNumeral, isStoredNumeral } from '../attribute'
import type { Result } from '../result'

/** The call that rebuilds a value, given the type texts of the outer and the inner side. */
type Call = (outer: string, inner: string) => string

const calls = new WeakMap<object, Call>()

const named = <T extends object>(value: T, call: Call): T => {
    calls.set(value, call)
    return value
}

/** The call that rebuilds a generated adapter or predicate. `undefined` for caller code from elsewhere. */
export const callOf = (value: unknown): Call | undefined =>
    typeof value === 'object' || typeof value === 'function'
        ? value === null
            ? undefined
            : calls.get(value)
        : undefined

/**
 * A new adapter that returns its input. Each call gives a new object, and the run time tells two
 * adapters apart by identity. The analysis binds the adapter as a variable and reads no type of it,
 * so the two types state no relation, and the cast holds no claim.
 */
export const identity = <O, I>(): {
    readonly encode: (value: O) => Result<I>
    readonly decode: (held: I) => Result<O>
} =>
    named(
        {
            encode: (value: O) => value as unknown as Result<I>,
            decode: (held: I) => held as unknown as Result<O>,
        },
        (outer, inner) => `identity<${outer}, ${inner}>()`,
    )

/** A new adapter that adds one on the write and takes one away on the read. */
export const shifted = (): {
    readonly encode: (value: number) => Result<number>
    readonly decode: (held: number) => Result<number>
} =>
    named(
        {
            encode: (value: number) => value + 1,
            decode: (held: number) => held - 1,
        },
        () => 'shifted()',
    )

/** A predicate that refuses the one value `'zz'`, which no literal of the pool holds. */
export const notZz = named(
    <V>(value: V): value is V => value !== 'zz',
    () => 'notZz',
)

/** A predicate that refuses `null`. */
export const notNull = named(
    <V>(value: V): value is V => value !== null,
    () => 'notNull',
)

/**
 * `isNumeral` of the library, which the analysis reads as `Numeral.WF`. The predicate returns a
 * boolean, and `refine` takes a type predicate. The narrow type is the wide type, so the cast holds
 * no claim. The constant is the library object, so a printed codec holds the predicate of the pool.
 */
export const numeral = named(
    isNumeral as (value: string) => value is string,
    () => 'numeral',
)

/** `isStoredNumeral` of the library, which the analysis reads as `Numeral.Stored`. The cast is as for {@link numeral}. */
export const storedNumeral = named(
    isStoredNumeral as (value: string) => value is string,
    () => 'storedNumeral',
)

/**
 * A new pair whose `decode` reads each stored value as `answer`, for the `held` of an older form.
 * `legacy` writes through its current codec alone, so `encode` never runs there, and refuses. The
 * analysis binds the pair as a variable and reads no type of it, so the cast holds no claim, as for
 * {@link identity}.
 */
export const constantly = <O>(
    answer: string,
): {
    readonly encode: (value: O) => never
    readonly decode: () => O
} =>
    named(
        {
            encode: (): never => {
                throw new Error('older')
            },
            decode: () => answer as unknown as O,
        },
        (outer) => `constantly<${outer}>(${JSON.stringify(answer)})`,
    )

/** A pair that reads no stored value and writes no value. A pattern of a clause holds it, and a slice runs no pair. */
export const unreadable = named(
    {
        encode: (): never => {
            throw new Error('older')
        },
        decode: (): never => {
            throw new Error('older')
        },
    },
    () => 'unreadable',
)

/** A predicate that refuses an object whose `x` is the empty string. */
export const nonEmptyX = named(
    (value: { x: string }): value is { x: string } => value.x.length > 0,
    () => 'nonEmptyX',
)
