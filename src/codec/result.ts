/**
 * Kept in its own module, so the error construction stays off the public surface.
 */

type CodecErrorKind =
    | 'refused'
    | 'vacant'
    | 'someVariants'
    | 'ambiguous'
    | 'key'
    | 'separator'
    | 'decided'
    | 'rewrite'
    | 'slice'

/** The function reads no frame format, so a stack of another form gets the copy's header above it. */
const headed = (
    stack: string | undefined,
    original: Error,
    copy: Error,
): string | undefined => {
    if (stack === undefined) return undefined
    const header = `${original.name}: ${original.message}`
    const head = `${copy.name}: ${copy.message}`
    return stack.startsWith(header)
        ? head + stack.slice(header.length)
        : `${head}\n${stack}`
}

/** A refusal of a codec, as a value, carrying the path where it failed. */
export class CodecError extends Error {
    override readonly name = 'CodecError'

    /**
     * The class of the refusal. `refused` is the default. `vacant`, `someVariants` and `ambiguous` are
     * refusals of `at`. `key`, `separator`, `decided` and `rewrite` are refusals of a key. `decided`
     * writes a decided attribute at another value. `rewrite` cannot rebuild a touched key. `slice`
     * refuses a change where two variants of a slice give different key updates.
     */
    readonly kind: CodecErrorKind

    /**
     * Where in the item the failure went wrong, outermost segment first. Empty where the failure starts.
     * Each `under` call returns a copy with its segment prepended, because a level cannot know the segments above it.
     */
    path: readonly (string | number)[] = []

    readonly reason: string

    constructor(
        reason: string,
        kind: CodecErrorKind = 'refused',
        options?: ErrorOptions,
    ) {
        super(reason, options)
        this.reason = reason
        this.kind = kind
    }

    /**
     * A copy, not a new error. One refusal reaches many reads, and the caller keeps the error it got.
     * The copy calls no constructor, because a constructor captures a new stack at each level.
     * The copy reads `stack` on demand: a read formats the stack, and an unwinding refusal would format it at each level.
     */
    under(segment: string | number): this {
        return copied(this, [segment, ...this.path])
    }
}

const copied = <E extends CodecError>(
    from: E,
    path: readonly (string | number)[],
    reason: string = from.reason,
): E => {
    const copy: E = Object.create(Object.getPrototypeOf(from))
    Object.defineProperty(copy, 'stack', {
        get: () => headed(from.stack, from, copy),
        configurable: true,
    })
    // the own fields of a subclass, such as the term of a refused recursion, stay on the copy
    Object.assign(copy, from, {
        message: path.length === 0 ? reason : `at ${asPath(path)}: ${reason}`,
        path,
        reason,
    })
    // `cause` is an own field that no enumeration lists, so the copy defines it
    if (Object.hasOwn(from, 'cause'))
        Object.defineProperty(copy, 'cause', {
            value: from.cause,
            writable: true,
            configurable: true,
        })
    return copy
}

/** The path is rebuilt with `under`, so each segment follows the path rule of a copy. */
export const restated = <E extends CodecError>(option: E, reason: string): E =>
    [...option.path]
        .reverse()
        .reduce<E>(
            (error, segment) => error.under(segment),
            copied(option, [], reason),
        )

/**
 * The value lies outside the type that the caller named, so the adapter never runs.
 * A union tells this subclass from an adapter refusal, so each copy keeps the subclass.
 */
export class HeldSideRefusal extends CodecError {}

/** Raised when a property check finds two codecs that differ. No codec refused a value. */
export class Disagreement extends CodecError {}

/**
 * The place of a refusal, for a person. The text addresses nothing: a name with a `.` prints as two
 * segments, so no caller parses the text back.
 */
export const asPath = (segments: readonly (string | number)[]): string => {
    let out = ''
    for (const segment of segments) {
        out +=
            typeof segment === 'number'
                ? `[${segment}]`
                : out === ''
                  ? segment
                  : `.${segment}`
    }
    return out
}

/**
 * A bare union, not a wrapper: an entity is never an `Error`, so `failed` narrows the union.
 */
export type Result<T> = T | CodecError

export const failed = (value: unknown): value is CodecError =>
    value instanceof CodecError

/**
 * The next step, if the last one succeeded.
 *
 * Named `andThen`, not `then`: a module that exports `then` is a thenable. `await import(...)` then
 * calls it, and the module never loads.
 */
export const andThen = <A, B>(
    value: Result<A>,
    next: (ok: A) => Result<B>,
): Result<B> => (failed(value) ? value : next(value))

/**
 * No step knows its index, so the failure is labelled with it here.
 */
export const every = <A, B>(
    items: readonly A[],
    step: (item: A, index: number) => Result<B>,
): Result<B[]> => {
    const out: B[] = []
    let index = 0
    for (const item of items) {
        const next = step(item, index)
        // label the failure here. A `within` helper would ask `failed` twice per element.
        if (failed(next)) return next.under(index)
        out.push(next)
        index++
    }
    return out
}

/** DynamoDB refuses an empty attribute name, so each site that names an attribute must call this check. */
export const isEmptyName = (name: string): boolean => name === ''
export const emptyNameReason =
    'DynamoDB refuses an attribute name of no character'

/**
 * `JSON.parse` and `Object.fromEntries` make `__proto__` an own key. A plain assignment of that name runs
 * the `Object.prototype` setter instead.
 */
export const setOwn = <T>(
    record: Record<string, T>,
    name: string,
    value: NoInfer<T>,
): void => {
    if (name === '__proto__') {
        Object.defineProperty(record, name, {
            value,
            writable: true,
            enumerable: true,
            configurable: true,
        })
    } else {
        record[name] = value
    }
}

/**
 * Every entry, or the first failure, labelled with its key. Walks the object, not `Object.entries`,
 * so no pair array is built for each map.
 */
export const everyEntry = <A, B>(
    held: Record<string, A>,
    step: (value: A, key: string) => Result<B>,
): Result<Record<string, B>> => {
    const out: Record<string, B> = {}
    for (const key in held) {
        // the key comes from the `for...in` of `held`, so the read exists.
        // The checker adds `undefined` to an index read (TS2345).
        const next = step(held[key] as A, key)
        if (failed(next)) return next.under(key)
        setOwn(out, key, next)
    }
    return out
}

/**
 * The one place a `CodecError` becomes an exception.
 */
export const orThrow = <T>(value: Result<T>): T => {
    if (failed(value)) throw value
    return value
}
