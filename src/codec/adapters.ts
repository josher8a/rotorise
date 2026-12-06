import type { ErrorMessage } from '../utils'
import type { AttributeValue } from './attribute'
import type {
    AnyCodec,
    AttributeCodec,
    AttributeOf,
    Decoded,
    Free,
    FreeOf,
} from './build'
import { encodeAny } from './build'
import { codecOfPair } from './capabilities'
import {
    heldPair,
    judgedBy,
    judgeLegacy,
    judgeWall,
    legacyPair,
    pairOfCodec,
    termOf,
} from './denote'
import type { CycleEntryOf } from './pathModel'
import type { Result } from './result'
import { CodecError, failed, HeldSideRefusal } from './result'
import type { StandardInput, StandardSchemaV1 } from './standard'
import type {
    Alternatives,
    ErasedAdapter,
    HeldT,
    MarkedField,
    Rng,
    Term,
    TermMark,
    TermNode,
    TermOf,
} from './term'
import { storedAlternatives } from './term'
import { namedLiteral, sameLiteral, thrownReason } from './value'

export type RefineOptions<Narrow> = {
    /** Supply it when few inner values pass `is`: the fallback filters, and a strict predicate starves it. */
    readonly arbitrary?: (rng: Rng, size: number) => Narrow
    /** Names the refinement in a refusal. */
    readonly describe?: string
    /** Replaces `console.warn` when the filter keeps less than half of what it generates. */
    readonly onThinSearch?: (what: string, rate: number) => void
}

/** The mark of `fill`: a write stores `v` where the value is absent. */
export type MissingCodec<
    T,
    A extends AttributeValue = AttributeValue,
    // not erased to `AttributeCodec<T, A>`: the erasure drops a brand such as `constant`
    C = AttributeCodec<T, A>,
> = MarkedField<'fill', C> & { readonly v: T }

export const fillRefusal = (
    filledCodec: AnyCodec,
    value: unknown,
): CodecError | undefined => {
    try {
        const written = encodeAny(filledCodec, value)
        return failed(written) ? written : undefined
    } catch (thrown) {
        // a getter of the caller's value can throw inside `encode`
        return new CodecError(thrownReason(thrown))
    }
}

/** `held` and `legacy` are walls: an argument of a wall reaches no entry on a cycle. */
export type WallOver<W extends string, C> = [CycleEntryOf<TermOf<C>>] extends [
    never,
]
    ? unknown
    : ErrorMessage<`\`${W}\` reads '${CycleEntryOf<TermOf<C>> & string}', an entry on a cycle. A wall reaches no cycle`>

/**
 * Stores what `inner` stores, and holds what `outer` admits. `outer` is checked on both halves.
 *
 * The pair must round-trip, and nothing here checks it: a probe at construction throws on a lawful
 * adapter off its inner range. `checkIso` discharges the obligation.
 */
export const held = <
    const C extends AnyCodec,
    const O extends AnyCodec | StandardSchemaV1,
>(
    inner: C & WallOver<'held', C>,
    outer: O & WallOver<'held', O>,
    adapt: {
        readonly encode: (value: HeldOf<O>) => Result<NoInfer<Decoded<C>>>
        readonly decode: (held: Decoded<C>) => Result<NoInfer<HeldOf<O>>>
        /** State it when `decode` refuses part of the inner range, or the derived one offers values the pair never makes. */
        readonly arbitrary?: (rng: Rng, size: number) => HeldOf<O>
        readonly shrink?: (value: HeldOf<O>) => readonly HeldOf<O>[]
    },
): AttributeCodec<HeldOf<O>, AttributeOf<C>> &
    TermMark<
        HeldT<
            TermOf<C>,
            O extends StandardSchemaV1 ? ['opaq'] : TermOf<O>,
            ['caller'],
            O extends StandardSchemaV1 ? [StandardInput<O>] : []
        >
    > &
    Free<FreeOf<C> | FreeOf<O>> => {
    const term = heldTerm(termOf(inner), outer, adapt)
    judgedBy(term, judgeWall(term))
    return codecOfPair<HeldOf<O>, AttributeOf<C>>(
        term,
        heldPair(pairOfCodec(inner), term),
    )
}

/** The term keeps `adapt`, so that `meet` tells one adapter object from two. */
export const heldTerm = (
    inner: Term,
    outer: AnyCodec | StandardSchemaV1,
    adapt: ErasedAdapter,
): TermNode<'held'> => {
    const side = heldSide(outer)
    // `outer` is checked here, not in `denote`: the term of `number` is a sound write occupancy for
    // the float adapter, and a wrong membership test for it
    return {
        kind: 'held',
        inner,
        outer: side.term,
        adapt,
        f: (value: never) => side.admit(value, 'encode') ?? adapt.encode(value),
        g: (read: never) => {
            const out = adapt.decode(read)
            return failed(out) ? out : (side.admit(out, 'decode') ?? out)
        },
        arbitrary: adapt.arbitrary,
        shrink: adapt.shrink,
    }
}

/** The input of a foreign schema: the output of a transforming schema fails its own `validate`. */
export type HeldOf<O> = O extends StandardSchemaV1
    ? StandardInput<O>
    : Decoded<O>

export const heldSide = (
    outer: AnyCodec | StandardSchemaV1,
): {
    readonly term: Term
    readonly admit: (
        value: unknown,
        at: 'encode' | 'decode',
    ) => CodecError | undefined
} => {
    const refused = (at: 'encode' | 'decode', side: string, why: string) =>
        new HeldSideRefusal(
            at === 'encode'
                ? `the held side of this \`held\`, ${side}, refuses the value before \`encode\` runs: ${why}`
                : `the held side of this \`held\`, ${side}, refuses the value that \`decode\` returned: ${why}`,
        )
    if (!('~standard' in outer)) {
        return {
            term: termOf(outer),
            admit: (value, at) => {
                const written = encodeAny(outer, value)
                return failed(written)
                    ? refused(at, 'a codec of this library', written.reason)
                    : undefined
            },
        }
    }
    const { vendor, validate } = outer['~standard']
    const side = `a ${vendor} schema`
    return {
        // the kinds that a foreign schema admits are unreadable, so the write occupancy is the top
        term: { kind: 'opaq' },
        admit: (value, at) => {
            try {
                const answer = validate(value)
                if (answer instanceof Promise) {
                    return refused(
                        at,
                        side,
                        '`validate` answered with a Promise, and a codec answers synchronously, so the value has no verdict',
                    )
                }
                return answer.issues === undefined
                    ? undefined
                    : refused(
                          at,
                          side,
                          answer.issues
                              .map((issue) => issue.message)
                              .join('; ') ||
                              'the schema reported an issue with no message',
                      )
            } catch (thrown) {
                return refused(
                    at,
                    side,
                    `\`validate\` threw: ${thrownReason(thrown)}`,
                )
            }
        },
    }
}

// a map, a list and a set can share a kind and no attribute, so only a scalar kind proves a shared attribute
type ScalarAttribute =
    | { readonly S: unknown }
    | { readonly N: unknown }
    | { readonly B: unknown }
    | { readonly BOOL: unknown }
    | { readonly NULL: unknown }

type LiteralDomain<T> = T extends ['prim', ['literal', infer Base, infer Value]]
    ? [Base, Value]
    : T extends ['union', infer Os extends readonly unknown[]]
      ? [Os[number]] extends [['prim', ['literal', string, unknown]]]
          ? LiteralDomain<Os[number]>
          : never
      : never

// `Extract` in both orders: the widened literal `string` and `'old'` share `'old'`
type DisjointLiterals<A, B> = [LiteralDomain<A>] extends [never]
    ? false
    : [LiteralDomain<B>] extends [never]
      ? false
      : [
              | Extract<LiteralDomain<A>, LiteralDomain<B>>
              | Extract<LiteralDomain<B>, LiteralDomain<A>>,
          ] extends [never]
        ? true
        : false

// The type refuses only where it is sure. A map, a list or a set, and a name that no scope binds
// yet, pass here, and the host judges them at the declaration.
type NoSharedAttribute<C extends AnyCodec, F extends AnyCodec> = [
    FreeOf<C> | FreeOf<F>,
] extends [never]
    ? [AttributeOf<C> & AttributeOf<F>] extends [never]
        ? unknown
        : [AttributeOf<C> & AttributeOf<F>] extends [ScalarAttribute]
          ? DisjointLiterals<TermOf<C>, TermOf<F>> extends true
              ? unknown
              : never
          : unknown
    : unknown

/**
 * Reads `current` or `older`, and writes only `current`, so each write migrates the row.
 *
 * A `DELETE`, an `ADD` or a condition built from `current` misses a row that still holds the older
 * form. A key refuses a `legacy`, because one identity would split across two items.
 *
 * A `decode` requires that `current` and `from` share no attribute: `current` reads first, so a
 * `decode` at a shared attribute never runs.
 */
export function legacy<
    const C extends AnyCodec,
    const F extends AnyCodec,
>(options: {
    readonly current: C & WallOver<'legacy', C>
    readonly older: {
        readonly from: F & WallOver<'legacy', F> & NoSharedAttribute<C, F>
        readonly decode: (held: Decoded<F>) => Result<NoInfer<Decoded<C>>>
    }
}): AttributeCodec<Decoded<C>, AttributeOf<C> & AttributeValue> &
    TermMark<['legacy', TermOf<C>, TermOf<F>]> &
    Free<FreeOf<C> | FreeOf<F>>
export function legacy<
    const C extends AnyCodec,
    const O extends AnyCodec,
>(options: {
    readonly current: C & WallOver<'legacy', C>
    readonly older: O &
        WallOver<'legacy', O> &
        ([Decoded<O>] extends [Decoded<C>] ? unknown : never)
}): AttributeCodec<Decoded<C>, AttributeOf<C> & AttributeValue> &
    TermMark<['legacy', TermOf<C>, TermOf<O>]> &
    Free<FreeOf<C> | FreeOf<O>>
export function legacy(options: {
    readonly current: AnyCodec
    readonly older: AnyCodec | OlderHalf
}): AnyCodec {
    const { current, older } = options
    // A codec always has `def`, and an older half never does. A codec may carry a member named `from`.
    if (!('def' in older)) return legacyOf(current, older.from, older.decode)
    return legacyOf(current, older, undefined)
}

type OlderHalf = {
    readonly from: AnyCodec
    readonly decode: ReadMap
}

type ReadMap = NonNullable<TermNode<'legacy'>['r']>

const literalAttributes = (
    alts: Alternatives,
): readonly (readonly [unknown, AttributeValue])[] => {
    switch (alts.base) {
        case 'string':
            return alts.ls.map((v) => [v, { S: v }])
        case 'number':
            return alts.ls.map((v) => [v, { N: v.digits }])
        case 'boolean':
            return alts.ls.map((v) => [v, { BOOL: v }])
        case 'binary':
            return alts.ls.map((v) => [v, { B: v }])
    }
}

/**
 * Refuses a read map that merges two stored literals, because the migration loses one of them.
 * Only a finite stored domain has literals to check. Images compare by `sameLiteral`, so two object
 * images never compare equal.
 */
const judgeAlias = (from: AnyCodec, read: ReadMap): CodecError | undefined => {
    const stored = storedAlternatives(termOf(from))
    if (stored === undefined) return undefined
    const images: (readonly [unknown, unknown])[] = []
    for (const [literal, attribute] of literalAttributes(stored)) {
        const held = from.decode(attribute)
        // a literal with no image adds none, because the read refuses that literal
        if (failed(held)) continue
        let image: unknown
        try {
            image = read(held)
        } catch (thrown) {
            return new CodecError(
                `the older reader threw at the stored literal ${namedLiteral(literal)}: ${thrownReason(thrown)}`,
            )
        }
        if (image === undefined || failed(image)) continue
        const same = images.find(([, other]) => sameLiteral(other, image))
        if (same !== undefined)
            return new CodecError(
                `\`legacy\` reads the stored literals ${namedLiteral(same[0])} and ${namedLiteral(literal)} as one value. A migration that merges two older values loses one of them, so the older reader must give each stored literal its own value.`,
            )
        images.push([literal, image])
    }
    return undefined
}

const legacyOf = (
    current: AnyCodec,
    from: AnyCodec,
    read: ReadMap | undefined,
): AnyCodec => {
    const term: TermNode<'legacy'> = {
        kind: 'legacy',
        inner: termOf(current),
        from: termOf(from),
        ...(read === undefined ? {} : { r: read }),
        judged: judgeLegacy,
    }
    const identity = read === undefined
    judgedBy(
        term,
        judgeWall(term) ??
            judgeLegacy(term.inner, term.from, identity) ??
            (identity ? undefined : judgeAlias(from, read)),
    )
    return codecOfPair(
        term,
        legacyPair(pairOfCodec(current), pairOfCodec(from), read),
    )
}
