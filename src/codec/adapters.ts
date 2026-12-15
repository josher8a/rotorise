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
import { type CodecError, failed, HeldSideRefusal } from './result'
import type {
    ErasedAdapter,
    HeldT,
    MarkedField,
    Rng,
    Term,
    TermMark,
    TermNode,
    TermOf,
} from './term'
import { caught } from './value'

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
    // a getter of the caller's value can throw inside `encode`
    const written = caught(() => encodeAny(filledCodec, value))
    return failed(written) ? written : undefined
}

/** `held` and `legacy` are walls: an argument of a wall reaches no entry on a cycle. */
type WallOver<W extends string, C> = [CycleEntryOf<TermOf<C>>] extends [never]
    ? unknown
    : ErrorMessage<`\`${W}\` reads '${CycleEntryOf<TermOf<C>> & string}', an entry on a cycle. A wall reaches no cycle`>

/**
 * The pair of a `held`: `encode` to the inner value, and `decode` back to the held value. The held
 * type comes from the parameter of `encode`, or from the result of `decode` where `encode` names none.
 */
type HeldAdapter<C extends AnyCodec, T> = {
    readonly encode: (value: T) => Result<NoInfer<Decoded<C>>>
    readonly decode: (held: Decoded<C>) => Result<T>
    /** State it when `decode` refuses part of the inner range, or the derived one offers values the pair never makes. */
    readonly arbitrary?: (rng: Rng, size: number) => NoInfer<T>
    readonly shrink?: (value: NoInfer<T>) => readonly NoInfer<T>[]
}

/**
 * Stores what `inner` stores, and holds what `outer` admits. `outer` is checked on both halves.
 * Without `outer`, the held type is the parameter of `encode`, and the pair alone checks a value.
 *
 * The pair must round-trip, and nothing here checks it: a probe at construction throws on a lawful
 * adapter off its inner range. `checkIso` discharges the obligation.
 */
export function held<const C extends AnyCodec, const O extends AnyCodec>(
    inner: C & WallOver<'held', C>,
    outer: O & WallOver<'held', O>,
    adapt: HeldAdapter<C, Decoded<O>>,
): AttributeCodec<Decoded<O>, AttributeOf<C>> &
    TermMark<HeldT<TermOf<C>, TermOf<O>, ['caller'], []>> &
    Free<FreeOf<C> | FreeOf<O>>
export function held<const C extends AnyCodec, T>(
    inner: C & WallOver<'held', C>,
    adapt: HeldAdapter<C, T>,
): AttributeCodec<T, AttributeOf<C>> &
    TermMark<HeldT<TermOf<C>, ['opaq'], ['caller'], [T]>> &
    Free<FreeOf<C>>
export function held(
    inner: AnyCodec,
    outerOrAdapt: AnyCodec | ErasedAdapter,
    adapt?: ErasedAdapter,
): AnyCodec {
    // a codec always has `def`, and a pair never does
    const [outer, pair] =
        'def' in outerOrAdapt
            ? [outerOrAdapt, adapt]
            : [undefined, outerOrAdapt]
    if (pair === undefined) throw new Error('`held` needs a pair')
    const term = heldTerm(termOf(inner), outer, pair)
    judgedBy(term, judgeWall(term))
    return codecOfPair(term, heldPair(pairOfCodec(inner), term))
}

/** The term keeps `adapt`, so that `meet` tells one adapter object from two. */
export const heldTerm = (
    inner: Term,
    outer: AnyCodec | undefined,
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

const heldSide = (
    outer: AnyCodec | undefined,
): {
    readonly term: Term
    readonly admit: (
        value: unknown,
        at: 'encode' | 'decode',
    ) => CodecError | undefined
} =>
    // the kinds of a held type with no codec are unreadable, so the write occupancy is the top
    outer === undefined
        ? { term: { kind: 'opaq' }, admit: () => undefined }
        : {
              term: termOf(outer),
              admit: (value, at) => {
                  const written = encodeAny(outer, value)
                  return failed(written)
                      ? new HeldSideRefusal(
                            at === 'encode'
                                ? `the held side of this \`held\`, a codec of this library, refuses the value before \`encode\` runs: ${written.reason}`
                                : `the held side of this \`held\`, a codec of this library, refuses the value that \`decode\` returned: ${written.reason}`,
                        )
                      : undefined
              },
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

// the stored term of a `held` is its inner term, which reads the attribute before the pair runs
type StoredTermOf<T> = T extends ['held', false, infer I, ...unknown[]] ? I : T

// The type refuses only where it is sure. A map, a list or a set, and a name that no scope binds
// yet, pass here, and the host judges them at the declaration.
type NoSharedAttribute<C extends AnyCodec, F extends AnyCodec> = [
    FreeOf<C> | FreeOf<F>,
] extends [never]
    ? [AttributeOf<C> & AttributeOf<F>] extends [never]
        ? unknown
        : [AttributeOf<C> & AttributeOf<F>] extends [ScalarAttribute]
          ? DisjointLiterals<TermOf<C>, StoredTermOf<TermOf<F>>> extends true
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
 * `older` holds the current type. An older form of another type is a `held` over the stored codec,
 * whose `decode` migrates the value and whose `encode` states the inverse, as a round trip needs.
 * Such a `held` shares no attribute with `current`: `current` reads first, so the pair never runs
 * at a shared attribute.
 */
export function legacy<
    const C extends AnyCodec,
    const O extends AnyCodec,
>(options: {
    readonly current: C & WallOver<'legacy', C>
    readonly older: O &
        WallOver<'legacy', O> &
        ([Decoded<O>] extends [Decoded<C>] ? unknown : never) &
        (TermOf<O> extends HeldT<unknown, unknown, ['caller'], unknown[]>
            ? NoSharedAttribute<C, O>
            : unknown)
}): AttributeCodec<Decoded<C>, AttributeOf<C> & AttributeValue> &
    TermMark<['legacy', TermOf<C>, TermOf<O>]> &
    Free<FreeOf<C> | FreeOf<O>>
export function legacy(options: {
    readonly current: AnyCodec
    readonly older: AnyCodec
}): AnyCodec {
    const { current, older } = options
    return codecOfPair(
        legacyTerm(termOf(current), termOf(older)),
        legacyPair(pairOfCodec(current), pairOfCodec(older)),
    )
}

/** The term of an older reading, with the judgement of its construction. */
export const legacyTerm = (inner: Term, from: Term): TermNode<'legacy'> => {
    const term: TermNode<'legacy'> = {
        kind: 'legacy',
        inner,
        from,
        judged: judgeLegacy,
    }
    judgedBy(term, judgeWall(term) ?? judgeLegacy(inner, from))
    return term
}
