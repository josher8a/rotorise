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

/** What {@link refine} takes beside the inner codec and the predicate. */
export type RefineOptions<Narrow> = {
    /**
     * Values satisfying `is`.
     *
     * Optional, but supply it when the inner codec's values rarely pass: generation falls back
     * to filtering, and a predicate that rejects most of what it sees wastes the search.
     */
    readonly arbitrary?: (rng: Rng, size: number) => Narrow
    /** Named in the error when a stored value fails the check. */
    readonly describe?: string
    /**
     * Told when filtering keeps less than half of what it generates, instead of `console.warn`.
     *
     * Only ever called from an arbitrary, so only ever during a property run.
     */
    readonly onThinSearch?: (what: string, rate: number) => void
}

// ── reading what is already there ───────────────────────────────────

/**
 * A field that stands in a value where the attribute is absent.
 *
 * Not a codec, for the reason {@link OptionalCodec} records. The fill value is at `v`, in the type and
 * at run time, and {@link fill} checks the value against the rule `(fill)`.
 */
export type MissingCodec<
    T,
    A extends AttributeValue = AttributeValue,
    // the codec the mark is about, carried rather than erased to `AttributeCodec<T, A>`. A brand
    // sits on the codec — `constant` is the one that matters here — and erasing to the two type
    // arguments drops it before a derivation over the spec can ask
    C = AttributeCodec<T, A>,
> = MarkedField<'fill', C> & { readonly v: T }

/** The refusal of a fill value that the codec it fills cannot write, or `undefined` where it writes. */
export const fillRefusal = (
    filledCodec: AnyCodec,
    value: unknown,
): CodecError | undefined => {
    try {
        const written = encodeAny(filledCodec, value)
        return failed(written) ? written : undefined
    } catch (thrown) {
        // the value is the caller's, and a getter of it that throws is what `encode` reads and throws
        return new CodecError(thrownReason(thrown))
    }
}

/**
 * The refusal in the type of a wall argument whose term reaches an entry on a cycle. The overload
 * of `fill` carries no refusal, because a fill value alone builds no wall. A `fill` over a `legacy` read refuses
 * through the wall of `legacy`.
 */
export type WallOver<W extends string, C> = [CycleEntryOf<TermOf<C>>] extends [
    never,
]
    ? unknown
    : ErrorMessage<`\`${W}\` reads '${CycleEntryOf<TermOf<C>> & string}', an entry on a cycle. A wall reaches no cycle`>

/**
 * The same stored attribute, held as something else.
 *
 * Two words this library keeps apart: an attribute is **stored** as `S`, `N`, `SS` — and it is
 * **held**, in your code, as a `string`, a `Date`, an array. Every other combinator changes the first
 * or narrows the second. This one changes only the second, by naming the two halves of the
 * conversion, and leaves what the table holds exactly as it was.
 *
 * **Two restrictions, and a conversion between them.** `inner` restricts the stored side and
 * `outer` restricts the held side, which is the shape of `z.codec(in, out, { decode, encode })`.
 * The held type derives from `outer`, and `encode` and `decode` only transform.
 *
 * @example
 * ```ts
 * // stored as SS, held as an array
 * const tags = held(set(string), array(string), {
 *     encode: (tags) => new Set(tags),
 *     decode: (tags) => [...tags],
 * })
 *
 * // stored as S, held as a Date, restricted by a schema of another library
 * const when = held(string, z.date(), {
 *     encode: (at) => at.toISOString(),
 *     decode: (at) => new Date(at),
 * })
 * ```
 *
 * **The held side is checked on both halves.** `encode` runs only on a value that `outer` admits,
 * and the value that `decode` returns must pass `outer` too. A value outside `outer` is refused by
 * name, as a base codec refuses a value past its type, and the caller's `encode` never runs on it.
 * The model states the same codec: `through` the conversion, then restricted by the write domain of
 * `outer` on both halves, so the codec is lawful for every `outer`.
 *
 * **`outer` has two forms.** A codec of this library admits a value where its `encode` succeeds,
 * which is the admission `accepts` asks, and the term records the codec's term as the held side.
 * A schema of another library implements Standard Schema v1, and admits a value where `validate`
 * returns no issues. `validate` answers synchronously here, because a codec does. A `Promise` or a
 * throw becomes a refusal.
 *
 * **The held type of a foreign schema is its input.** `validate` takes an input, so the held value
 * that `decode` returns and `encode` takes is the input type of the schema. A schema that transforms
 * has an output type that `validate` refuses, and the output is not a held type.
 *
 * **A foreign schema records the top as the held side.** The library cannot read which kinds of
 * value a foreign schema admits, so the write occupancy of this `held` is every kind. A `union`
 * with such an option has no certificate on the write side, and refuses where the other option
 * writes a kind. The runtime check still runs, so the codec refuses what the schema refuses.
 *
 * **Narrow the stored side in `inner`.** A conversion that can fail is two things at once, and
 * they compose better apart: narrow the inner codec first, so the failure is reported where the
 * value is actually wrong and with a message about it.
 *
 * ```ts
 * held(refine(string, isIsoDate, { describe: 'an ISO timestamp' }), z.date(), {
 *     encode: (at) => at.toISOString(),
 *     decode: (at) => new Date(at),
 * })
 * ```
 *
 * The pair must round-trip — `decode(encode(x))` equal to `x`, and `encode(decode(y))` equal to `y` —
 * or the codec's own law does not hold either. `checkRoundTrip` over a spec holding one is what
 * establishes it, and generation reaches through: without a stated `arbitrary`, values are generated
 * for the inner codec and handed out through `decode`, so the pair produced what is generated. A
 * stated `arbitrary` generates the held value itself, so the round trip checks that value.
 *
 * **Nothing here checks it, and nothing here can.** The model carries it as `IsoCancels` — a
 * premise, in both directions: `g(f v) = v` wherever `f v` lands writable, and `f(g v) = v` on the
 * writable values themselves. It is a premise there for the same reason it is unchecked here. One
 * direction quantifies over the *held* type. Without a stated `arbitrary` that type has none except
 * `decode` itself, so every value this library could make is already in the pair's image; and probing the other at
 * construction is worse than not probing it, because a legitimate adapter is an isomorphism on the
 * values its inner codec describes and *throws* off them.
 *
 * So this is a written obligation, and `checkIso` is how a caller discharges it: it generates for
 * the inner codec and checks `encode(decode(y))`, which is the half a table depends on. The
 * failure mode it catches, unrefused today and pinned in `core/laws.spec.ts`, is an adapter that
 * *normalises* — `{ encode: v => v.toUpperCase(), decode: v => v }` reads `'a'` back as `'A'`,
 * and every read-modify-write on that row rewrites the value.
 */
export const held = <
    const C extends AnyCodec,
    const O extends AnyCodec | StandardSchemaV1,
>(
    inner: C & WallOver<'held', C>,
    outer: O & WallOver<'held', O>,
    adapt: {
        /**
         * The value, as the inner codec holds it. Runs on the way to the table, on a value that
         * `outer` admits.
         *
         * Return a {@link CodecError} where the conversion has nothing to hand over — a value
         * outside the range the inner codec describes, or text that does not parse. That is a
         * refusal like any other and reaches the caller as one.
         */
        readonly encode: (value: HeldOf<O>) => Result<NoInfer<Decoded<C>>>
        /** What the inner codec read, as you hold it. Runs on the way back. Refuses the same way. */
        readonly decode: (held: Decoded<C>) => Result<NoInfer<HeldOf<O>>>
        /**
         * **How to generate one of these, where the pair is partial.**
         *
         * Omit both and the adapter derives them from the inner codec: a value is generated
         * there and handed out through `decode`, and a value is shrunk there and handed back.
         * That is right while the conversion accepts everything the inner codec produces.
         *
         * State them when it does not. A conversion that refuses part of the inner codec's range
         * makes the derived arbitrary offer values the pair never makes, so a property run fails
         * on the arbitrary instead of on the codec.
         */
        readonly arbitrary?: (rng: Rng, size: number) => HeldOf<O>
        /** How to shrink one, where the pair is partial. Derived from the inner codec otherwise. */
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
    // the judgment and the pair come from the kind alone, so a bundle of `held` holds no switch
    // over the other kinds
    judgedBy(term, judgeWall(term))
    return codecOfPair<HeldOf<O>, AttributeOf<C>>(
        term,
        heldPair(pairOfCodec(inner), term),
    )
}

/**
 * **The term of a `held` over an erased adapter.** `held` calls this with the adapter that the
 * caller gave. `meet` calls this with the same adapter over the meets of the two sides. So both
 * build the conversions and the check of the held side in one way. The term holds `adapt`, so that
 * `meet` tells two calls over one adapter object apart from two adapter objects.
 */
export const heldTerm = (
    inner: Term,
    outer: AnyCodec | StandardSchemaV1,
    adapt: ErasedAdapter,
): TermNode<'held'> => {
    const side = heldSide(outer)
    /**
     * **A half that cannot convert returns a `CodecError`**, and the signature says so. A refusal
     * is a value here, as it is everywhere else on this surface, so nothing about declining a
     * conversion is special and no caller has to catch.
     *
     * The two halves are still the one place in a codec where code this library did not write
     * runs, so the throw stays contained as a backstop rather than as the contract. A conversion
     * is ordinary code and ordinary code throws — `new Set(4)` for an adapter typed to take an
     * array, a `.toISOString()` on something that is not a `Date`. A codec that let that escape
     * would make every caller defensive about it, and one already was: a union tries an option to
     * find out whether it is the right one, and had to catch, which meant it also swallowed
     * failures that were nothing to do with an adapter.
     *
     * The check of `outer` runs inside the two halves, and not in `denote`'s row. The term
     * language carries a number as a `DynamoNumber`, so the term of `number` is a sound write
     * occupancy for the JS float adapter and a wrong membership test for it. A library adapter
     * checks the held side in its own conversion, and this checks the side the caller named.
     */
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

/**
 * The held type of a `held`: the input of a foreign schema, or what a codec decodes. A schema that
 * transforms has an output that `validate` refuses, so the held value is the type that `validate`
 * accepts.
 */
export type HeldOf<O> = O extends StandardSchemaV1
    ? StandardInput<O>
    : Decoded<O>

/**
 * **The held side of a `held`**: the term it records, and the check that runs on each half.
 *
 * `admit` answers `undefined` for a value the side admits, and a refusal that names the side
 * otherwise. `at` names the half, because the value that `decode` returns is the caller's defect
 * and a value handed to `encode` past its type is the defect of the code that called.
 */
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
            // the admission `accepts` asks, encoded once so the refusal keeps the codec's reason
            admit: (value, at) => {
                // the held side runs inside the conversion of `held`, which turns a throw of a getter of the value into a refusal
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
        /**
         * **The top, because the held side is not this library's to rule.** A foreign schema has
         * a runtime face, `validate`, and no static face: nothing here can read which kinds of
         * value it admits. `opaque` is the term that admits every kind, so the write occupancy is
         * the honest upper bound, and a certificate that needs a smaller one is refused. The
         * runtime check below still restricts the codec to what the schema admits.
         */
        term: { kind: 'opaq' },
        admit: (value, at) => {
            // the boundary: `validate` is code of another library, so a throw and a malformed
            // answer each become a refusal here, and nothing past this line catches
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

/** The attribute kinds that hold one value: a scalar. A map, a list and a set can share a kind and no attribute. */
type ScalarAttribute =
    | { readonly S: unknown }
    | { readonly N: unknown }
    | { readonly B: unknown }
    | { readonly BOOL: unknown }
    | { readonly NULL: unknown }

/**
 * The literals of a term that is a literal or a union of literals, as `[base, value]` pairs. A term
 * of any other shape has no such domain, and the answer is `never`.
 */
type LiteralDomain<T> = T extends ['prim', ['literal', infer K, infer V]]
    ? [K, V]
    : T extends ['union', infer Os extends readonly unknown[]]
      ? [Os[number]] extends [['prim', ['literal', string, unknown]]]
          ? LiteralDomain<Os[number]>
          : never
      : never

/**
 * Whether two terms are literal domains of one base that share no literal. A domain that holds the
 * widened literal `string` and a domain that holds `'old'` share `'old'`, so the test reads `Extract`
 * in both orders.
 */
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

/**
 * **A reader needs a stored term that shares no attribute with the current term**, as the host
 * judges at the declaration. The type refuses where it is sure: the two attribute types share a
 * scalar kind, such as two `N` or an `S` and a codec that reads each attribute, and the two terms
 * are not literal domains with no literal in common. The attribute type of `string('a')` holds no
 * literal, so two literal domains of one scalar kind are told apart by their terms: `string('new')`
 * over `string('old')` reads no attribute in common. A map, a list or a set of one kind may still
 * read no attribute in common (`{ name }` beside `{ first, last }`), so the type states nothing there
 * and the host judges the two terms. A name that no scope binds yet has no attribute type to read,
 * so the scope that binds the name judges the closed copy.
 */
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
 * Reads any of several encodings, writes only `current`.
 *
 * A table holds every shape it has ever held. Reading tolerantly and writing canonically converges:
 * old rows stay readable and every write moves one closer. `decode ∘ encode = id` survives because
 * encode only ever produces `current`.
 *
 * **A row keeps the older form until a write moves it.** A write of the whole attribute stores
 * `current`, and that write is the migration. An `ADD` of set elements can leave both forms in one
 * set: a set of a `legacy` element reads that set, and a `legacy` around the set refuses it. A
 * `DELETE` built from `current` misses an older member, so the value stays. A condition on the
 * value, built from the current encoding, does not match a row that still holds the older form.
 *
 * Deliberately breaks {@link checkMembersStable} — changing what is stored *is* the migration — so
 * a key cannot use it: construction refuses a key component that reads a `legacy`, because one
 * identity would split across two items.
 *
 * @example
 * **One older encoding.** A table that has held three needs two of these, nested — and `legacy` is
 * itself a codec, so it nests directly:
 *
 * ```ts
 * legacy({
 *     current: decimal,
 *     older: legacy({ current: string, older: { from: binary, decode: fromBytes } }),
 * })
 * ```
 *
 * Not a union: {@link union} requires its options to read back as *different* types so that a value
 * says which one it is, and every encoding of one attribute reads back as the same type by
 * definition. Which is the whole difference between the two — a union asks "which of these is it",
 * a migration asks "can any of these still read it".
 *
 * ```ts
 * // stored as N today, and as S in rows written before that; always written as N
 * rate: legacy({ current: decimal, older: string })
 * ```
 *
 * **The older reading is half a {@link held}.** `older` is a codec whose held type is the current
 * one, or `{ from, decode }`: the codec of the stored attribute, and the map from its held value to
 * the current one. It has no encode, so it owes no round trip, and `from` is read at the stored
 * side: a table that has held two shapes says which one this reads, and a union beside it can tell
 * the two apart.
 *
 * **Two things the rule `(legacy)` asks of the older reader.**
 *
 * `ran(r) ⊆ dom(e)` — a migration lands on values the current encoding can *write*. This is
 * checked, per read, as soon as the older reader has answered, because that is the earliest
 * anything can know what it returns. The model reads the same way (`Codec.extendRead`), so there
 * the containment is the construction and not a premise. Unchecked it read a row and refused on
 * the way out, which is **(C)** broken at the migrated row and reported at some later write.
 *
 * Coherence — at an attribute that both terms read, the older reading equals the current one — is
 * checked at the declaration, as the model's `Closed.legacyOk`. The current encoding is tried first
 * and the older one only on its failure, so at an attribute that both terms read the older reader
 * never runs, and a `decode` there would be a reading that nothing ever applies. A `decode` is
 * caller code, so the declaration shows no agreement for it: it is refused unless `current` and
 * `from` read no attribute in common (`decimal` over `binary`, `number` over `string`). A bare older
 * codec has no `decode`, so it is also admitted where the two terms read one value at each
 * attribute that they share. Where `current` or `from` holds a name that no scope binds yet, the
 * scope that binds the name judges the closed copy.
 *
 * **The alias is injective where the stored domain is finite.** A migration that merges two older
 * values loses one of them. Where the older term is a literal, or a union of literals, the
 * declaration applies `decode` to each literal and refuses two literals that read as one value. A
 * literal that `decode` leaves with no value adds none, and a throw of `decode` refuses the
 * declaration. An infinite stored domain and a stored `set` are not checked. The type states
 * nothing here: a check at the type would read the value of `decode`, which the type cannot.
 *
 * **A set reads the alias at the element, in one carrier.** `set(legacy({ current, older }))` reads
 * an older member and a current member that read to one value as one value, and that merge is the
 * migration. A write stores the current form only. The element reads the carrier of its current term,
 * so an older row in another set carrier needs `legacy` around the whole set. A set refuses an
 * element whose older term reads another carrier, as it refuses a union of two carriers. An element that only
 * reaches a `legacy`, as a `held` over one, is refused.
 *
 * A missing object attribute is {@link fill}, and `fill(legacy({ current, older }), value)` is both.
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
    if ('from' in older) return legacyOf(current, older.from, older.decode)
    return legacyOf(current, older, undefined)
}

/** The older reading of `legacy` as the implementation sees it. */
type OlderHalf = {
    readonly from: AnyCodec
    readonly decode: ReadMap
}

type ReadMap = NonNullable<TermNode<'legacy'>['r']>

/** Each alternative of a literal domain, with the stored attribute that the base writes for it. */
const storedOf = (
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
 * **The alias of a `legacy` is injective where the stored domain is finite.** A stored term that is
 * a literal, or a union of literals, has a finite domain. The declaration applies the read map to
 * each literal that the older codec reads, and refuses two literals that read as one value. A
 * literal with no image adds none: the map answers `undefined` or a refusal, and the read refuses
 * that literal. A throw of the map is a refusal of the declaration, and the message names the
 * literal. Images compare by {@link sameLiteral}, so an image that is an object compares by
 * identity and is not shown equal. An infinite domain, and a stored `set`, are not checked.
 */
const judgeAlias = (from: AnyCodec, read: ReadMap): CodecError | undefined => {
    const stored = storedAlternatives(termOf(from))
    if (stored === undefined) return undefined
    const images: (readonly [unknown, unknown])[] = []
    for (const [literal, attribute] of storedOf(stored)) {
        const held = from.decode(attribute)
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
    judgedBy(
        term,
        judgeWall(term) ??
            judgeLegacy(term.inner, term.from, read === undefined) ??
            (read === undefined ? undefined : judgeAlias(from, read)),
    )
    return codecOfPair(
        term,
        legacyPair(pairOfCodec(current), pairOfCodec(from), read),
    )
}
