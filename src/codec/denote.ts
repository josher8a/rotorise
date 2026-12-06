/**
 * What a term means: every constructor's pair, and the memo that keeps one per term.
 *
 * the combinator modules' combinators, one for one, plus the device the host has and the model
 * does not — the **item view**, which is a pair over a map's contents rather than over an
 * attribute.
 *
 * **One import direction.** The constructor files and `capabilities.ts` take their pair from here,
 * and nothing here reaches back for a value in one of them — a value that did would close the
 * direction into a cycle, which is why `value.ts` exists. A type closes the cycle too, so each type that these
 * signatures name lives in this file or in a lower file.
 *
 * **One item pair per term.** An object term builds its body pair once; `denote`'s map-writing row
 * wraps that pair, and `item` of the codec hands out the same one, so `item.encode ===
 * codec.encode`. The memo is keyed on the frozen term for the reason `codecOfTerm`'s is: the
 * term is the datum, a pair built from it is a function of it, and the freeze is what makes the
 * key stable rather than probable.
 */

import type { AttributeName, AttributeValue } from './attribute'
import {
    carrying,
    DynamoNumber,
    isNumeral,
    isStoredNumeral,
    MAX_DOCUMENT_NESTING,
    memberOf,
    tooDeeplyNested,
} from './attribute'
import type { AnyCodec, AttributeCodec, Codec } from './build'
import { codec, encodeAny } from './build'
import type { Result } from './result'
import {
    andThen,
    CodecError,
    emptyNameReason,
    every,
    everyEntry,
    failed,
    HeldSideRefusal,
    isEmptyName,
    restated,
    setOwn,
} from './result'
import { agrees, agreesRead, guardAt, sideOf, storedApart } from './scoped'
import type {
    Alternatives,
    Body,
    Field,
    Literal,
    LiteralBase,
    LiteralValue,
    Refinement,
    StoredPin,
    Term,
    TermNode,
} from './term'
import {
    alwaysWritten,
    baseOf,
    cycleEntryOf,
    holdsNoValue,
    isLegacyElement,
    isOpaqueSugar,
    kindName,
    literalAlternatives,
    literalForm,
    nodeAs,
    occV,
    openRefusal,
    pairSlot,
    RecursionRefused,
    readMember,
    recursionUse,
    setMember as setMembers,
    storedAlternatives,
    storedPin,
    member as termMember,
    throughAdapter,
    unboundRefs,
    usedTargetOf,
    widensRead,
} from './term'
import type { SetFamily, SetFault, Shape } from './value'
import {
    asRecord,
    copied,
    copiedPerRead,
    describeShape,
    expect,
    faultOfSet,
    namedLiteral,
    namesOf,
    notAnAttribute,
    own,
    rendered,
    sameLiteral,
    shapeOf,
    thrownReason,
} from './value'

/**
 * The term of a literal call and the pair that answers for the term: a one-value literal, or a
 * union of one-value literals of one base. The term is what {@link literalTermOf} builds, so the
 * Lean bridge reads the same term, and only the pair takes the route of the literal.
 */
export const literalOf = (
    base: LiteralBase,
    allowed: readonly LiteralValue[],
): { readonly def: Term; readonly pair: Pair } => {
    const [head, ...rest] = allowed.map((value) => literalTerm(base, value))
    if (head === undefined) {
        throw new CodecError(
            'a literal was built from no value, and the call that names the values refuses that first',
        )
    }
    if (rest.length === 0) return { def: head, pair: literalPair(head) }
    const options: [Literal, ...Literal[]] = [head, ...rest]
    return { def: { kind: 'union', options }, pair: literalsPair(options) }
}

/**
 * **One literal, or a union of them.** A literal carries one value, so several alternatives are a
 * union of singletons — a certified union, because two singletons with different values are
 * disjoint.
 *
 * The builder stays a builder rather than asking the caller to write the union: measured on a
 * twenty-six alternative discriminator, the hand-written union costs the type checker 26.8 times
 * what this form costs, and this form is flat in the number of alternatives. So the union is what
 * the term is and the call is what the caller writes.
 */
export const literalTermOf = (
    base: LiteralBase,
    allowed: readonly LiteralValue[],
): Term => {
    const one = allowed[0]
    if (one !== undefined && allowed.length === 1) return literalTerm(base, one)
    return {
        kind: 'union',
        options: allowed.map((value) => literalTerm(base, value)),
    }
}

/**
 * One literal's value, indexed by the base that carries it — {@link Literal}'s four variants.
 *
 * **`ℓ` is homogeneous at the base**, and the check is what narrows: a `typeof` test the checker
 * reads is the same test as a cast, with the narrowing kept. One value rather than a list, so
 * there is no tail to filter and the refusal names the value it read.
 */
const literalTerm = (base: LiteralBase, value: LiteralValue): Literal => {
    const wrong = (): never => {
        throw new CodecError(
            `\`${base}(...)\` admits ${base} values, and ${namedLiteral(value)} is not one`,
        )
    }
    switch (base) {
        case 'string':
            return typeof value === 'string'
                ? { kind: 'prim', base, v: value }
                : wrong()
        case 'number':
            return value instanceof DynamoNumber
                ? { kind: 'prim', base, v: value }
                : wrong()
        case 'boolean':
            return typeof value === 'boolean'
                ? { kind: 'prim', base, v: value }
                : wrong()
        case 'binary':
            return value instanceof Uint8Array
                ? { kind: 'prim', base, v: value }
                : wrong()
    }
}

/**
 * A caller's {@link Refinement}, asked of a value that arrived from outside its type.
 *
 * **One cast, and it is the same crossing {@link accepts} makes.** `Refinement.is` is published as
 * `(value: never) => boolean`, because a refinement's input type is existential at this position:
 * the caller wrote the predicate at the codec's held type, and the question here is whether an
 * `unknown` belongs to that type. The type cannot prove it, because that is the question. So the
 * cast is written once, where the crossing happens, rather than at each caller.
 */
const satisfies = (q: Refinement, value: unknown): boolean =>
    q.is(value as never)

/** The rule `(refine)`'s `q`, run: whether a value satisfies the caller's function. */
export const holds =
    (q: Refinement): ((value: unknown) => boolean) =>
    (value) =>
        satisfies(q, value)

/** …and why a value does not. */
const refusedBy = (q: Refinement, value: unknown): CodecError => {
    // `JSON.stringify` throws on a `bigint` and on a cycle, and a refusal is a value, so the
    // message falls back to the value's shape rather than throwing past the caller
    let named: string
    try {
        named = JSON.stringify(value)
    } catch {
        named = describeShape(value)
    }
    return new CodecError(`${named} is not ${q.what}`)
}

/** One tag of a body: the key, the one literal that the field stores, and the pin that the literal passed. */
type Tag = {
    readonly name: string
    readonly literal: Alternatives['ls'][number]
    readonly pin: StoredPin
}

/** The refusal of an option that names more than one tag at a key. */
const manyTags = (name: string, tags: readonly unknown[]): CodecError =>
    new CodecError(
        `'${name}' names ${tags.length} values at one option (${tags.join(', ')}), and a variant answers to exactly one tag — split it into one option per value`,
    )

/**
 * The values that the options of a union store, where each option stores literals at `string`,
 * `number` or `decimal`. A union of adapters over literals pins nothing, so no tag reads it. The
 * values state the rule that the union breaks: a tag is one value, and the union holds many.
 */
const unionTags = (t: Term): Alternatives['ls'][number][] | undefined => {
    const at = nodeAs(t, 'union')
    if (at === undefined) return undefined
    const tags: Alternatives['ls'][number][] = []
    for (const option of at.options) {
        const one = storedAlternatives(option)
        if (
            one === undefined ||
            one.base === 'boolean' ||
            one.base === 'binary'
        )
            return undefined
        tags.push(...one.ls)
    }
    return tags
}

/** The tags of a body, one per key, or the refusal of a body that names no one literal at a key. */
const tagsOf = (ks: readonly string[], body: Body): Result<readonly Tag[]> => {
    const out: Tag[] = []
    for (const name of ks) {
        const field = own(body.fields, name)
        if (field === undefined) {
            return new CodecError(
                `every option must name '${name}' with a literal at \`string\`, \`number\` or \`decimal\`, and one of them declares no '${name}' — a tag is carried as 'S' or 'N', and without one a lookup cannot find the variant`,
            )
        }
        if (field.mark !== 'req') {
            return new CodecError(
                `every option must name '${name}' with a literal at \`string\`, \`number\` or \`decimal\`, and one of them declares it \`${field.mark}\` — a tag that can be absent or defaulted names no variant, which is why the model reads a tag off a \`req\` field alone`,
            )
        }
        // a union of same-base literals is what `string('a', 'b')` builds, and it names as many
        // tags as it has options — which the arity refusal below is what answers
        const alts = storedAlternatives(field.def)
        if (
            alts === undefined ||
            alts.base === 'boolean' ||
            alts.base === 'binary'
        ) {
            const tags = unionTags(field.def)
            if (tags !== undefined && tags.length > 1)
                return manyTags(name, tags)
            return new CodecError(
                `every option must name '${name}' with a literal at \`string\`, \`number\` or \`decimal\`, and one of them does not — a tag is carried as 'S' or 'N', and without one a lookup cannot find the variant`,
            )
        }
        if (alts.ls.length !== 1) return manyTags(name, alts.ls)
        out.push({ name, literal: alts.ls[0], pin: storedPin(field.def) })
    }
    return out
}

/**
 * **A member's assignment: one tag per key, read off the member's own body.**
 *
 * The tag table is a host index over a `Term.union`, and no term carries it. The model carries the
 * member's own body, as `Calculus.Closed.spec`, and this reads the same field data one question
 * further — the field is `req`, its term is a `literal`, and it pins exactly one alternative. The
 * slice vectors check each tag: the one-key clause of a tag must admit its own member.
 *
 * **`req` only.** A discriminator that fills an absent tag with a default would key a member on a
 * value no item carries, so the index refuses it. The model's slice is wider here: `Calculus.Closed.spec`
 * reads a field with a fill value as required at the caller side.
 *
 * The model reads a tag through `Calculus.pinOfG`, through each `refine` and then through one `held`
 * under its adapter word, so a `decimal` tag is a model tag. A `number` tag is a literal at the native base
 * under a pair whose content is binary64 rounding, and the model names no such pair, so
 * `src/codec/lean.ts` refuses to emit one and says why.
 */
export const assignmentOf = (
    ks: readonly string[],
    body: Body,
): Result<Readonly<Record<string, string>>> => {
    const tags = tagsOf(ks, body)
    return failed(tags) ? tags : textsOf(tags)
}

/** The stored text of each tag, as `assignmentOf` gives it. */
const textsOf = (tags: readonly Tag[]): Record<string, string> => {
    const out: Record<string, string> = {}
    for (const { name, literal } of tags) setOwn(out, name, String(literal))
    return out
}

/**
 * **Two assignments are equal when they agree at every key**, decided by walking the keys and
 * not by a rendering.
 *
 * No sort, no join, no `JSON.stringify`. A rendering would be an encoding, and an encoding of a
 * key set is an order: the thing the term is built not to carry. This reads the keys the caller
 * gave in whatever order the array happens to hold them, and the answer does not depend on it.
 */
export const sameAssignment = (
    ks: readonly string[],
    a: Readonly<Record<string, string>>,
    b: Readonly<Record<string, string>>,
): boolean => ks.every((name) => a[name] === b[name])

/**
 * The two halves a term denotes, with neither half's type known.
 *
 * A term does not carry the TypeScript type its codec has — `{ kind: 'prim', base: 'string' }` says `S` and says
 * nothing about `string` — so {@link denote} answers in the erased pair and `codecOfTerm` of `capabilities.ts`
 * puts the type back on, once, where the constructor knows it.
 */
export type Pair = {
    /**
     * `enclosing` is the number of `L` and `M` that the written attribute sits inside. A container
     * passes its own level plus one to each child, so {@link tooDeeplyNested} holds the bound at
     * every position. A public `encode` starts the count at `0`, and `at` starts the count at the
     * level of its path.
     */
    readonly encode: (value: never, enclosing: number) => Result<AttributeValue>
    /** `enclosing` counts as `encode` counts it, so a row that checks a premise by a write checks it at its own level. */
    readonly decode: (
        attribute: AttributeValue,
        enclosing: number,
    ) => Result<unknown>
}

/** Writes any value with an erased pair, on the reason of {@link encodeAny}: the pair checks the value. */
const writeAny = (
    pair: Pair,
    value: unknown,
    enclosing: number,
): Result<AttributeValue> => pair.encode(value as never, enclosing)

/**
 * One option of a union, reduced to what matching it actually asks.
 *
 * **Every option is admitted by attempt**, an object option included, as in the model, where a
 * union acts exactly where one of its options acts (`select_isSome_attempt`). The kind of the value is a cheap filter in front of the attempt, and the
 * names present select nothing. Two options that both admit one value are well formed, because
 * compatibility makes the order of the attempts unobservable.
 */
export type Option<Item = unknown> = {
    readonly codec: AnyCodec
    /** The pair of the codec: a union reads and writes an option at the level of the union through it. */
    readonly pair: Pair
    /** The member it reads, where the term bounds the read — a cheap filter on decode. */
    readonly member: AttributeName | undefined
    /** The kinds of value it takes, where the kind alone decides — the same filter on encode. */
    readonly carries: readonly Shape[]
    /** The whole-item reading, for object options only. */
    readonly item: Item | undefined
    /**
     * Whether the option writes the value, as `accepts` of its codec decides. The term of a literal
     * of base `string` or `boolean` decides it by `===`, so the option builds no refusal to drop.
     * Every other option asks `accepts`.
     */
    readonly admits: (value: unknown) => boolean
    /** How it is named in a message — written the way it was declared. */
    readonly describe: string
}

/** The numeric policies of `opaque`: what the canonical codec does with a JS `number`. */
export type OpaqueNumbers = 'refuse' | 'lossy'

/**
 * The ground terms of the judgement, as one construction: the model's `fiberCodec` under this library's word.
 * The judgement calls what it builds a *ground term*, so that is the word here.
 *
 * A shape test, then the member stamped. In the model's one carrier this is the identity on the
 * data of one member, and `lawful_fiberCodec` is its one lawfulness proof: the identity inverts
 * itself, and it writes only its member.
 *
 * The shape test is `accepts`', not a second one: `shapeOf` is the function that row calls, so
 * the two cannot drift into disagreeing about what a string is.
 */
export const groundCodec = (
    shape: Shape,
    member: AttributeName,
    noun: string,
    writes: string,
): Pair => ({
    encode: (value) =>
        shapeOf(value) === shape
            ? carrying(member, value)
            : new CodecError(
                  `${describeShape(value)} is not ${noun}, and \`${shape}\` writes ${writes} — a codec's input is typed, so this is a value that reached \`encode\` past its type`,
              ),
    decode: (attribute) => expect(member, attribute),
})

/**
 * **A pair between a value shape and a member, with the payload transformed on the way.**
 *
 * The model calls this `carriedCodec`, and so does this file: `carrying` is already the word here
 * for building an attribute out of a payload, and this is the codec that word describes.
 * {@link groundCodec} is the degenerate case, where the payload passes through untouched.
 *
 * The transform is the whole of what distinguishes the products from each other. `array` hands
 * it {@link every}, a traversal — the model's `entrywise`. `tuple` aligns first. `object` guards
 * and filters first. `set` is the one product that is not an instance, because its attribute side
 * is a choice among three wire sets rather than one member.
 */
export const carriedCodec = <Payload, Written, Read>(
    holds: (value: unknown) => value is Payload,
    member: AttributeName,
    refuse: (value: unknown) => CodecError,
    into: (payload: Payload, enclosing: number) => Result<Written>,
    outOf: (carried: Read, enclosing: number) => Result<unknown>,
): Pair => ({
    // two casts, one reason: `member` is a *value* here, so the type checker cannot tie it to the
    // payload types either side of it. The model takes the two prisms as arguments and gets that
    // tie for free; this takes a member and a pair of transforms, and the row is what says they
    // agree — `'L'` with a list, `'M'` with a map.
    //
    // The nesting bound is asked here, once for every typed container: `L` and `M` are the two
    // document types, and both reach the wire through this function. The bound is asked before
    // `into` runs, so a recursive value deeper than the call stack is a refusal and not a crash
    encode: (value: unknown, enclosing: number) => {
        if (!holds(value)) return refuse(value)
        const deep = tooDeeplyNested(enclosing)
        return deep
            ? new CodecError(deep)
            : andThen(into(value, enclosing + 1), (written) =>
                  carrying(member, written as never),
              )
    },
    decode: (attribute, enclosing) =>
        andThen(expect(member, attribute), (carried) =>
            enclosing >= MAX_DOCUMENT_NESTING
                ? storedTooDeep(enclosing)
                : outOf(carried as Read, enclosing + 1),
        ),
})

/**
 * The body of an object: the declared fields and the policy for everything else, as one pair over a bare item.
 *
 * The model's `objectCodecCore`, and `objectCodecCore_eq` is the lemma. It is *not* a
 * {@link carriedCodec} instance on its own — it writes a bare map rather than an `M` — which is
 * exactly the distinction `item` exposes: a codec writes the attributes of that codec, and
 * `object` writes the members of `object` like any other, offering `item` for the one place that
 * writes no map. So `denote`'s row wraps this in the member and `item` takes it as it is.
 *
 * **A field's mark is read here and nowhere else.** `mkField` in the model is the function that
 * turns `SlotMode` into a presence rule. `SlotMode` is `req`, `opt` or `fill`, and here the `mark`
 * has a fourth value, `undefinable`, which the model does not state. The mark is read once per
 * field per direction, and there is no second place that asks what `optional` means.
 *
 * Whether a fill value must be *copied* per read is settled once, at the declaration, rather than
 * asked per item: {@link copiedPerRead} is a fact about this runtime and not about the term, which
 * is why it lives in the compiled form and not in {@link Field}.
 */
export const bodySem = (
    { fields: of, rest }: Body,
    pairFor: (t: Term) => Pair,
): ItemPair => {
    const declared: {
        readonly name: string
        readonly pair: Pair
        readonly field: Field
        readonly copy: boolean
    }[] = []
    for (const name in of) {
        const field = of[name]
        if (field === undefined) continue
        declared.push({
            name,
            pair: pairFor(field.def),
            field,
            copy: field.mark === 'fill' && copiedPerRead(field.v),
        })
    }
    const restPair = rest && pairFor(rest)
    return {
        encode: (held, enclosing = 0, partial = false) => {
            const out: Record<string, AttributeValue> = {}
            for (const { name, pair: attribute, field } of declared) {
                const value = own(held, name)
                if (value === undefined) {
                    // a patch writes the names that it holds, so no name is required
                    if (partial || !alwaysWritten(field)) continue
                    return new CodecError(
                        `'${name}' is required and was not given`,
                    )
                }
                const written = writeAny(attribute, value, enclosing)
                if (failed(written)) return written.under(name)
                setOwn(out, name, written)
            }
            for (const name in held) {
                const value = held[name]
                if (Object.hasOwn(of, name) || value === undefined) continue
                // a closed body refuses an undeclared name on both sides, as the model's body does.
                // A write that dropped the name read back a different value, and a union that
                // admits by attempt reads this refusal to tell two closed options apart
                if (!restPair) {
                    return new CodecError(
                        `'${name}' is not an attribute this codec declares`,
                    )
                }
                // an open key is data, so the refusal is a value here, where a declared field is refused at construction
                if (isEmptyName(name)) {
                    return new CodecError(
                        `an open key has no character in its name: ${emptyNameReason}`,
                    ).under(name)
                }
                const written = writeAny(restPair, value, enclosing)
                if (failed(written)) return written.under(name)
                setOwn(out, name, written)
            }
            return out
        },
        /**
         * A closed body refuses an attribute that it does not declare, because the schema and the
         * data have drifted apart, and an open key entry takes it. A row written before a field
         * existed decodes without an `optional` field, and `encode` then writes no attribute for it,
         * so the row round-trips. A required field refuses the row. A `fill` field decodes to its
         * default, and `encode` then writes the default, so `encode ∘ decode` is not identity on a
         * row that lacks a `fill` field.
         */
        decode: (item, enclosing = 0) => {
            const out: Record<string, unknown> = {}
            for (const {
                name,
                pair: attributeCodec,
                field,
                copy,
            } of declared) {
                const attribute = own(item, name)
                if (attribute === undefined) {
                    switch (field.mark) {
                        case 'undefinable':
                            // before the skip: the key survives an omitted attribute
                            setOwn(out, name, undefined)
                            continue
                        case 'optional':
                            continue
                        case 'fill':
                            // `copied` and not `structuredClone`: a decode must be writable, so
                            // the copy keeps the class of each value, a `DynamoNumber` included
                            setOwn(out, name, copy ? copied(field.v) : field.v)
                            continue
                        case 'req':
                            return new CodecError(
                                `'${name}' is required and the item has no such attribute`,
                            )
                    }
                }
                const read = attributeCodec.decode(attribute, enclosing)
                if (failed(read)) return read.under(name)
                setOwn(out, name, read)
            }
            for (const name in item) {
                // decode reads the empty name as any name: DynamoDB never stores one, so no row holds it
                // a name that holds `undefined` is absent, as the write reads it
                if (Object.hasOwn(of, name) || item[name] === undefined)
                    continue
                if (!restPair) {
                    return new CodecError(
                        `'${name}' is not an attribute this codec declares; the schema and the data have drifted apart`,
                    )
                }
                const read = restPair.decode(item[name], enclosing)
                if (failed(read)) return read.under(name)
                setOwn(out, name, read)
            }
            return out
        },
    }
}

/**
 * The rule `(held)`: a pair reached through an adapter — the model's `Codec.through`.
 *
 * The word is `held`'s, because that is what this library calls the term. `f` sits in front of `e`
 * and `g` sits behind `p`, so the adapter changes what the value is *held* as and leaves what it is
 * *stored* as alone. Separation turns on the asymmetry: the readable side sees through it and the writable
 * one cannot, which is the one row where the two sides of a term part in that direction.
 *
 * **A throw is a refusal like any other.** The two functions are the caller's, so either may throw
 * rather than return, and the guard is what makes that a value the way the error channel of a codec is one
 * rather than an exception escaping a codec.
 */
export const heldThrough = (
    inner: Pair,
    adapt: {
        readonly encode: (value: never) => unknown
        readonly decode: (held: never) => unknown
    },
): Pair => {
    const guarded =
        <A, B>(convert: (value: A) => B, direction: 'writing' | 'reading') =>
        (value: A): Result<B> => {
            try {
                return convert(value)
            } catch (thrown) {
                return new CodecError(
                    `the conversion for ${direction} this attribute threw: ${thrownReason(thrown)}`,
                )
            }
        }
    const into = guarded(adapt.encode, 'writing')
    const outOf = guarded(adapt.decode, 'reading')
    return {
        encode: (value, enclosing) =>
            andThen(into(value), (held) => writeAny(inner, held, enclosing)),
        decode: (attribute, enclosing) => {
            // `failed` rather than `andThen`, because a {@link Pair}'s read answers `unknown` and
            // `Result<unknown>` *is* `unknown` — the failure channel is not visible in that type,
            // so the test has to be made rather than inferred
            const read = inner.decode(attribute, enclosing)
            // the adapter reads the held type of the inner codec, and the erased pair answers `unknown`
            return failed(read) ? read : outOf(read as never)
        },
    }
}

/**
 * Whether the caller predicate holds, or the refusal of a predicate that throws. The predicate is
 * the caller's code, so a throw is a refusal of the value, as a throw of a `held` conversion is.
 */
const ask = (
    holds: (value: unknown) => boolean,
    value: unknown,
): boolean | CodecError => {
    try {
        return holds(value)
    } catch (thrown) {
        return new CodecError(
            `the predicate of this refinement threw: ${thrownReason(thrown)}`,
        )
    }
}

/**
 * The rule `(refine)`: a pair narrowed by a predicate on **values** — the model's `Codec.restrict`.
 *
 * Both halves gate on the *same* predicate applied to the same value, which is what makes each law
 * restrict rather than need re-proving. The read side asks *after* the base has read, because
 * `q` tests the value a read **produces**: no set of attributes bounds it, so the gate cannot
 * be moved in front of the base's own row.
 *
 * **The predicate runs on the way in too**, which is what closed the last row of
 * `admits ⟺ encode`. It used to run on `decode` only, on the argument that a row is data somebody
 * else wrote while an argument is typed — and the type is the narrow one, so a value failing the
 * predicate arrived past it. That is true of every gate here and was not a reason to skip this one:
 * a brand whose predicate is not checked is a brand a cast can forge, and admission ran the
 * predicate itself all along.
 */
export const restrict = (
    base: Pair,
    holds: (value: unknown) => boolean,
    refuse: (value: unknown) => CodecError,
): Pair => ({
    // the base writes first, so the predicate sees only a value of the base's type, and a value the
    // base refuses is refused by the refinement. The model's `restrict` asks `q` first, and the
    // two orders agree because the model's `q` is total
    encode: (value, enclosing) => {
        const written = base.encode(value, enclosing)
        if (failed(written)) return written
        const asked = ask(holds, value)
        return failed(asked) ? asked : asked ? written : refuse(value)
    },
    decode: (attribute, enclosing) => {
        const read = base.decode(attribute, enclosing)
        if (failed(read)) return read
        const asked = ask(holds, read)
        return failed(asked) ? asked : asked ? read : refuse(read)
    },
})

/**
 * The literals that the guard of an option pins, by key path, as stored keys.
 *
 * Each `in` conjunct of the guard is an upper bound on the stored value at the path, so an attribute
 * with another literal there is outside the option. Binary has no stored key, so a binary pin gives
 * no index and the union attempts.
 */
const pinsOf = (term: Term) => {
    const pins = new Map<
        string,
        { path: readonly (string | number)[]; ls: readonly string[] }
    >()
    const side = sideOf(term, 'raw')
    if (side === undefined) return pins
    const { conjuncts } = guardAt(
        side,
        { kind: 'entry', j: side.root },
        [],
        side.bodies.length + 1,
    )
    for (const conjunct of conjuncts) {
        if (!('in' in conjunct)) continue
        const ls = conjunct.in.map((one) => storedKeyAt(one, []))
        if (ls.every((one): one is string => one !== undefined)) {
            pins.set(JSON.stringify(conjunct.segments), {
                path: conjunct.segments,
                ls,
            })
        }
    }
    return pins
}

/** A lookup from the stored literals at some key paths to the option that pins them. */
type LiteralIndex = {
    readonly paths: readonly (readonly (string | number)[])[]
    readonly table: ReadonlyMap<string, Option>
}

/**
 * The key paths at which every option pins a literal, and no two options pin one tuple.
 *
 * An attribute has one tuple of literals at the paths. The tuples of two options never meet, so at
 * most one option admits the attribute, and the lookup names that option. The search takes the
 * smallest set of paths, up to six. No set gives no index, and the union attempts each option.
 */
const literalIndex = (all: readonly Option[]): LiteralIndex | undefined => {
    if (all.length < 2) return undefined
    const per = all.map((option) => pinsOf(option.codec.def))
    const [head, ...others] = per
    const common = [...(head?.keys() ?? [])].filter((id) =>
        others.every((pins) => pins.has(id)),
    )
    const subsets = (size: number, from: number): string[][] =>
        size === 0
            ? [[]]
            : common
                  .slice(from)
                  .flatMap((id, i) =>
                      subsets(size - 1, from + i + 1).map((rest) => [
                          id,
                          ...rest,
                      ]),
                  )
    for (let size = 1; size <= Math.min(common.length, 6); size++) {
        for (const ids of subsets(size, 0)) {
            const table = new Map<string, Option>()
            let distinct = true
            for (const [at, option] of all.entries()) {
                if (!distinct) break
                let tuples: string[][] = [[]]
                for (const id of ids) {
                    const pinned = per[at]?.get(id)?.ls ?? []
                    tuples = tuples.flatMap((t) => pinned.map((v) => [...t, v]))
                    if (tuples.length > 64) distinct = false
                }
                for (const tuple of distinct ? tuples : []) {
                    const key = JSON.stringify(tuple)
                    if (table.has(key)) distinct = false
                    table.set(key, option)
                }
            }
            if (distinct) {
                return {
                    paths: ids.map((id) => per[0]?.get(id)?.path ?? []),
                    table,
                }
            }
        }
    }
    return undefined
}

/** The stored key of the literal at a key path, where each step is a map. */
const storedKeyAt = (
    attribute: AttributeValue,
    path: readonly (string | number)[],
): string | undefined => {
    let at: AttributeValue | undefined = attribute
    for (const name of path) {
        at = at.M?.[name]
        // a stored member of a map that is `null` is no attribute, and it reads no key
        if (typeof at !== 'object' || at === null) return undefined
    }
    // a payload of another type reads no key, and the attempt that follows refuses the attribute
    const member = memberOf(at)
    if (member !== 'S' && member !== 'N' && member !== 'BOOL') return undefined
    const payload = expect(member, at)
    return failed(payload)
        ? undefined
        : `${member === 'BOOL' ? 'B' : member}${payload}`
}

/**
 * What was being matched, named by the names it had.
 *
 * The names are the actionable half of both messages — "no option admits this item" says nothing
 * a reader can act on, while the set of attributes it turned up with says exactly which option
 * was expected to declare them. A value that is not a record has no names, and then there is
 * nothing to add.
 */
const naming = (label: string, names: ReadonlySet<string> | undefined) =>
    names
        ? `${label} with attributes ${[...names].map((x) => `'${x}'`).join(', ') || '(none)'}`
        : label

/** The refusal of a choice that no option answers, with the options that were available. */
const unmatchedAmong = (what: string, listed: string) =>
    new CodecError(`no option admits ${what}; options are ${listed}`)

/**
 * The rule `(union)`'s resolution: which option an input is for, and the pair that follows.
 *
 * The model's `altCodec` over `select`, and `lawful_altCodec` is the lemma. It takes the
 * options already read as {@link Option} records because two views need the same answer —
 * the attribute pair `denote` returns, and the *item* pair an all-object union also offers —
 * and a sum resolved twice by two copies of one rule is the drift this phase exists to end.
 * So the resolution is the return value and the pair is one of its uses.
 */
export const altSem = (
    all: readonly Option[],
    dispatch = true,
): {
    readonly pair: Pair
    readonly only: <A>(
        survives: (option: Option) => boolean,
        named: string,
        through: (option: Option) => Result<A>,
    ) => Result<A>
    readonly onlyAdmitting: <A>(
        survives: (option: Option) => boolean,
        named: string,
        value: unknown,
        through: (option: Option) => Result<A>,
    ) => Result<A>
    readonly naming: (
        label: string,
        names: ReadonlySet<string> | undefined,
    ) => string
    readonly named: (attribute: AttributeValue) => Option | undefined
} => {
    /** Every option, for a message that says what was available. */
    const listed = () => all.map((option) => option.describe).join(' | ')

    const unmatched = (what: string) => unmatchedAmong(what, listed())

    /**
     * The option this is for, or why no option is.
     *
     * Two steps. The **kind** filter comes first and is the only step that can be trusted on its
     * own: an option that reads only `S` cannot read an `N`. If it leaves one option, that option
     * *is* the answer, so a failure past that point is its error, reported as itself rather than
     * swallowed into "no option matched".
     *
     * If it leaves several, they are **tried**, and the first that succeeds answers. The options of
     * every union this library builds are compatible, so two that both read an attribute read it
     * to one value, and the order is not observable. `union` shows it at the declaration, `opaque`'s
     * options are compatible by kind, and a slice keeps restrictions of compatible options.
     *
     * **This is the read side.** The write side decides instead, {@link onlyAdmitting}, and this
     * one attempts because `src/` has no port of the model's read row `Closed.AdmA` to decide a stored
     * attribute with.
     */
    const only = <A>(
        survives: (option: Option) => boolean,
        named: string,
        through: (option: Option) => Result<A>,
    ): Result<A> => {
        const candidates = all.filter(survives)
        if (candidates.length === 0) return unmatched(named)
        // the length test makes index 0 exist. The checker adds `undefined` to an index read (TS2345).
        if (candidates.length === 1) return through(candidates[0] as Option)
        for (const option of candidates) {
            const attempt = through(option)
            if (!failed(attempt)) return attempt
        }
        return unmatched(named)
    }

    /**
     * The model's option row, the write domain of the option's meaning: every option is admitted by
     * {@link accepts}, an object option included. The names present select nothing, because a name set that fits two options can
     * hold a value that only one of them encodes. Asking the option's own admission terminates:
     * it is one level down, and the direction that would not is an `encode` consulting admission.
     */
    const admitOption = (option: Option, value: unknown) => option.admits(value)

    /**
     * The same, **decided rather than attempted** — the write side only. The first option that
     * admits the value writes it, and compatibility makes every admitting option write it to one
     * attribute.
     *
     * {@link accepts} is the decision for every option, and {@link admitOption} is that one row. The model's option row
     * is the write domain of the meaning, and `accepts(c, v)` is `!failed(c.encode(v))` by definition — so
     * this selects the same option `only` would have found by attempting, and says *why* rather than
     * discovering it. A `held` option whose adapter **throws** on a value it does not own is
     * filtered out here instead of propagating.
     *
     * **The read side attempts**, because there is nothing to decide with: the model has `Closed.AdmA` on
     * the attribute side and `src/` has no port of it. The model's `Closed.AdmA` of an option is that attempt, an
     * object option included. That asymmetry is the reason this is a second function rather than a
     * flag on the first.
     */
    const onlyAdmitting = <A>(
        survives: (option: Option) => boolean,
        named: string,
        value: unknown,
        through: (option: Option) => Result<A>,
    ): Result<A> => {
        const fits = all.filter(survives)
        const first = fits.find((option) => admitOption(option, value))
        if (first !== undefined) return through(first)
        // where the kind leaves one option, the cause is that option's: its own write says why,
        // and the union's message carries the reason rather than only the list of options
        const sole = fits.length === 1 ? fits[0] : undefined
        if (sole === undefined) return unmatched(named)
        const refused = through(sole)
        if (!failed(refused)) return unmatched(named)
        // the union keeps its own sentence, and the refusal is the option's, at the option's path
        return restated(
            refused,
            `${unmatched(named).reason}; ${sole.describe} refuses: ${refused.reason}`,
        )
    }

    /**
     * Which options a value could be for, by kind. The names present select nothing: an object
     * option is admitted by attempt, as the model's meaning admits every option.
     */
    const forValue = (shape: Shape | undefined) => (option: Option) =>
        !shape || option.carries.includes(shape)

    type T = unknown

    /**
     * The option that the stored literals name, where {@link literalIndex} finds key paths.
     * `dispatch` is `false` for the reference that the tests compare against: it attempts.
     */
    let index: LiteralIndex | undefined | null = null
    const named = (attribute: AttributeValue): Option | undefined => {
        if (!dispatch) return undefined
        if (index === null) index = literalIndex(all)
        if (index === undefined) return undefined
        const tuple: string[] = []
        for (const path of index.paths) {
            const literal = storedKeyAt(attribute, path)
            if (literal === undefined) return undefined
            tuple.push(literal)
        }
        return index.table.get(JSON.stringify(tuple))
    }

    /**
     * The same, from the stored side, where the member carried is what filters.
     *
     * **A lookup first, where the options pin distinct literals.** The option that the literals name
     * reads the attribute, and a success answers. A failure falls through to the attempt, so the
     * result and the message are the attempt's whatever the lookup found.
     */
    const read = (attribute: AttributeValue, enclosing: number): Result<T> => {
        // a decode takes the stored value as it comes, so the value is parsed here, one time
        const parsed = typeof attribute === 'object' && attribute !== null
        const hit = parsed ? named(attribute) : undefined
        if (hit !== undefined) {
            const direct = hit.pair.decode(attribute, enclosing)
            if (!failed(direct)) return direct
        }
        const member = parsed ? memberOf(attribute) : undefined
        const carriedMap = member === 'M' ? attribute.M : undefined
        const names = carriedMap ? namesOf(carriedMap) : undefined
        return only(
            (option) =>
                option.member === undefined ||
                member === undefined ||
                option.member === member,
            naming('this attribute', names),
            (option) => option.pair.decode(attribute, enclosing),
        )
    }
    const write = (
        value: unknown,
        enclosing: number,
    ): Result<AttributeValue> => {
        const held = asRecord(value)
        return onlyAdmitting(
            forValue(shapeOf(value)),
            naming('this value', held ? namesOf(held) : undefined),
            value,
            (option) => writeAny(option.pair, value, enclosing),
        )
    }

    return {
        pair: { encode: write, decode: read },
        only,
        onlyAdmitting,
        naming,
        named,
    }
}
/**
 * The assignment chooses the member, and the choice is a **lookup** rather than an attempt.
 *
 * **The index is the host's, and the model has no such term.** A dissection is a `Term.union` of
 * members whose structures are disjoint, certified by `Calculus.Closed.viewsDisjoint`; this table is an index
 * built over that union, so nothing in the model states it and nothing in the model needs it. What
 * makes the lookup answer the same question the union answers is the refusal at construction: two
 * members carrying one assignment are refused, so at most one member is reached either way.
 *
 * **A list and a scan.** Membership is decided by {@link sameAssignment}. An index keyed by a
 * rendered string would put an order on the keys to build the rendering, and a key set has none.
 * The members of one dissection are few, so the scan costs what the walk over the keys costs.
 */
export const byTagSem = <V>(
    ks: readonly string[],
    members: readonly Member<V>[],
    written?: Written<V>,
): {
    readonly pick: (assignment: Readonly<Record<string, string>>) => Result<V>
    readonly tagOf: (
        item: Readonly<Record<string, unknown>>,
    ) => Result<Readonly<Record<string, string>>>
} => ({
    pick: (assignment) => {
        const found = members.find(([one]) =>
            sameAssignment(ks, one, assignment),
        )
        if (found !== undefined) return found[1]
        // **which discriminator was wrong, decided without an order.** A key whose tag no member
        // carries is wrong on its own, so it is named with the tags that would have matched.
        // Where every key matches some member and no member carries them all, the combination is
        // what failed, and that is what the message says
        for (const name of ks) {
            const carried = members.map(([one]) => one[name])
            if (!carried.includes(assignment[name])) {
                const expected = [...new Set(carried)]
                    .map((tag) => `'${tag}'`)
                    .join(', ')
                return new CodecError(
                    `'${assignment[name]}' is not a variant of '${name}'; expected ${expected}`,
                ).under(name)
            }
        }
        const wrote = ks
            .map((name) => `${name}='${assignment[name]}'`)
            .join(', ')
        return new CodecError(
            `no variant carries ${wrote}; each tag names a variant and no variant names them together`,
        )
    },
    tagOf: (item) => {
        const out: Record<string, string> = {}
        for (const name of ks) {
            const tag = own(item, name)
            if (tag === undefined) {
                return new CodecError(
                    `'${name}' chooses the variant and was not given`,
                )
            }
            const stored = storedTag(members, written, name, tag)
            if (failed(stored)) return stored
            setOwn(out, name, stored)
        }
        return out
    },
})

/** The value that a member's tag decodes to at each key, as {@link decodedTagOf} reads it. */
type Decoded = Readonly<Record<string, unknown>>

/** A member of a dissection: the stored text of each tag, the variant, and the decoded value of each tag. */
type Member<V> = readonly [Readonly<Record<string, string>>, V, Decoded]

/**
 * The write of a member that holds a tag under the adapter of a caller: `undefined` for any other
 * member. The scope `adapter` writes only a name that holds an adapter in the member. The scope
 * `member` writes the whole patch through the member.
 */
type Written<V> = (
    member: V,
    patch: Readonly<Record<string, unknown>>,
    scope: 'member' | 'adapter',
) => unknown | undefined

/**
 * The stored text of a tag. A tag is the stored literal on both sides. Where a member holds the
 * tag under the adapter of a caller, `written` is given for that member, and the caller's value
 * goes through the tag field of the member: the first member that writes it decides the text. The
 * adapter writes `'dog'` as `'D'`, and a member that does not admit the value refuses it. A member
 * with no adapter of a caller writes the literal as it is, so the value matches only where it is
 * the value that the member decodes to: numbers by digits, bytes by content, any other by `===`,
 * and no refusal is built. A member whose held side does not admit the value is no write and no
 * refusal. Where no member writes the value and the adapter of some member refuses it, the answer is
 * the refusal of that adapter at the path of the tag, and the reasons of several adapters are joined
 * in one refusal. A value that no member writes or refuses keeps its own text, and the pick names it. A
 * number spells its text through the carrier: `String(1e21)` is '1e+21', and the store
 * holds '1000000000000000000000'. The write of a dissection and the refusal of {@link membersOf}
 * read this one function, so the two cannot differ.
 */
const storedTag = <V>(
    members: readonly Member<V>[],
    written: Written<V> | undefined,
    name: string,
    tag: unknown,
): Result<string> => {
    const asText = typeof tag === 'number' ? DynamoNumber.fromNumber(tag) : tag
    const plain = failed(asText) ? asText : rendered(asText)
    if (written) {
        const refused: CodecError[] = []
        for (const [, member, decoded] of members) {
            const row = written(member, { [name]: tag }, 'adapter')
            if (row === undefined) {
                // a member with no adapter of a caller matches the value that it decodes to, so
                // the number 1 never matches the text '1'
                if (sameLiteral(decoded[name], tag)) return plain
                continue
            }
            // a member that does not admit the value is no write and no refusal of an adapter: the
            // pick names the variants instead
            if (row instanceof HeldSideRefusal) continue
            if (failed(row)) {
                refused.push(row)
                continue
            }
            const attribute = own(row as Record<string, unknown>, name) as
                | { readonly S?: string; readonly N?: string }
                | undefined
            const text = attribute?.S ?? attribute?.N
            if (text !== undefined) return text
        }
        const [first, ...others] = refused
        if (first !== undefined) {
            return others.length === 0
                ? first
                : restated(
                      first,
                      `'${name}' = '${rendered(tag)}' is refused by each option that refuses it: ${refused.map((one) => one.reason).join('; ')}`,
                  )
        }
    }
    return plain
}

/**
 * The value that a member's tag decodes to at each key. The stored literal goes through each `refine`
 * and one `held`, as `assignmentOf` reads the text, and as the model reads a tag. The caller's value
 * is `g` of the stored literal, because a `held` owes that the pair cancels. A refusal or a throw of
 * the adapter is a refusal of the construction.
 */
const decodedTagOf = (tags: readonly Tag[]): Result<Decoded> => {
    const out: Record<string, unknown> = {}
    for (const { name, literal, pin } of tags) {
        let value: unknown
        try {
            value = throughAdapter(pin, literal)
        } catch (cause) {
            return new CodecError(
                `'${name}' is a tag under the adapter of a caller, and the adapter threw while construction read the value that it decodes the stored literal to. A throw of caller code is a bug in the adapter, and a refusal is a returned value.`,
                'refused',
                { cause },
            )
        }
        if (failed(value)) {
            return restated(
                value,
                `'${name}' is a tag under the adapter of a caller, and the adapter refuses to read its own stored literal: ${value.reason}`,
            )
        }
        setOwn(out, name, value)
    }
    return out
}

/**
 * **The members of a dissection, as a set.** Every member's assignment, read off its own body, and
 * a refusal where two members carry one assignment.
 *
 * **The index must be a lookup, and that is what this refuses.** Two members carrying one
 * assignment leave the table unable to say which member an item reaches. The model states nothing
 * here, because no term carries the table; the refusal is the host's alone, and it is stated at
 * construction because the type cannot state it.
 *
 * **The write must give each member its own text.** A member that decodes a value at a key owes
 * that the write of the value at the key gives the text of the member, so no order of the members
 * decides the text. The refusal and the write read one function.
 *
 * The one caller is `dissectionOf`. It reads the term and not the constructor, so a term that was
 * not built through `discriminatedUnion` meets the same rule.
 */
export const membersOf = <V>(
    ks: readonly string[],
    bodies: readonly (readonly [Body, V])[],
    written?: Written<V>,
): Result<readonly Member<V>[]> => {
    const out: Member<V>[] = []
    for (const [body, value] of bodies) {
        const tags = tagsOf(ks, body)
        if (failed(tags)) return tags
        const assignment = textsOf(tags)
        const clash = out.findIndex(([one]) =>
            sameAssignment(ks, one, assignment),
        )
        const decoded = decodedTagOf(tags)
        if (failed(decoded)) return decoded
        if (clash !== -1) {
            // one template at every arity: at one key this reads `'type' = 'A'`, which is what the
            // one-key refusal always said, and at several it reads the whole assignment
            const wrote = ks
                .map((name) => `'${name}' = '${assignment[name]}'`)
                .join(' and ')
            return new CodecError(
                `two options answer to ${wrote} (options ${clash} and ${out.length}), and a lookup reaches only one of them — give them distinct values`,
            )
        }
        out.push([assignment, value, decoded] as const)
    }
    // the law that `held` owes, `decode` then `encode` is the identity, stated at the tag table
    for (const [at, [assignment, member, decoded]] of out.entries()) {
        for (const name of ks) {
            const said = `'${name}' = '${rendered(decoded[name])}'`
            // the member under check owes a write of its own value, so its refusal is the answer
            const own = written?.(member, { [name]: decoded[name] }, 'member')
            if (failed(own)) {
                return restated(
                    own,
                    `option ${at} decodes ${said}, and the write of that value refuses: ${own.reason}`,
                )
            }
            const stored = storedTag(out, written, name, decoded[name])
            if (stored === assignment[name]) continue
            if (failed(stored)) {
                return restated(
                    stored,
                    `option ${at} decodes ${said}, and a later write of that value refuses: ${stored.reason} — give the adapter a pure pair`,
                )
            }
            const owner = out.findIndex(([one]) => one[name] === stored)
            return new CodecError(
                owner < 0
                    ? `option ${at} decodes ${said}, and a later write of that value gives '${stored}', which no option carries — give the adapter a pure pair`
                    : `two options decode to ${said}, and a write of that value gives '${stored}', the text of option ${owner}, so option ${at} is never written — give them distinct values`,
            )
        }
    }
    return out
}

/**
 * The two directions over a bare attribute map — a term's reading with the top-level `M` taken off.
 *
 * The split, as a type: a codec writes the attributes of that codec, and the top-level map belongs
 * to the *view* rather than to the codec. This is the view's half, and `denote`'s rows are that
 * half carried into an `'M'`.
 */
export type ItemPair = {
    /** `enclosing` is the level of each attribute in the map: `0` for an item, as {@link Pair} counts. */
    readonly encode: (
        held: Record<string, unknown>,
        enclosing?: number,
        /** A patch: the write of the names that the map holds, with no name required. */
        partial?: boolean,
    ) => Result<Record<string, AttributeValue>>
    readonly decode: (
        item: Readonly<Record<string, AttributeValue>>,
        enclosing?: number,
    ) => Result<Record<string, unknown>>
}

/**
 * **One item pair per term, for the life of the term** — the counterpart of `codecOfTerm` of `capabilities.ts`.
 *
 * Every `object(...)` used to build **two** body pairs and keep both: one in the constructor for
 * `item`, and a second inside `denote` when the codec was first used. They were separate objects,
 * `item.encode === codec.encode` answered `false`, and nothing said which of the two a caller was
 * running. Both come from here now, so a term has one item reading and the map-writing pair wraps
 * that one.
 *
 * The memo is keyed on the frozen term for the reason `codecOfTerm`'s is: the term is the datum, a
 * pair built from it is a function of it, and the freeze is what makes the key stable rather than
 * probable.
 */
const itemPairs = new WeakMap<TermNode<'object'>, ItemPair>()

export const itemSem = (def: TermNode<'object'>): ItemPair => {
    const built = itemPairs.get(def)
    if (built) return built
    const made = bodySem(def.body, pairOf)
    itemPairs.set(Object.freeze(def), made)
    return made
}

/** Records the item pair of an object term that a constructor built from the pairs of its fields. */
export const seedItemPair = (def: TermNode<'object'>, pair: ItemPair): void => {
    itemPairs.set(Object.freeze(def), pair)
}

/**
 * The pair of a ground term, and the one description of it: `denote` reads it for the three terms,
 * and the constructor of each reads it with no switch over the other kinds.
 */
export const groundOf = (
    kind: 'string' | 'boolean' | 'binary' | 'number',
): Pair => {
    switch (kind) {
        /**
         * The rule `(number)`. The model's row is the ground base at `N`, and `lawful_baseCodec .number`
         * is the lemma. The write asks the kind. The read gates the stored form through
         * {@link storedNumber}. The model states the stored form at the port (`storeCodec`), not
         * in this row.
         *
         * **The carrier is `DynamoNumber`**, which proves the numeral gate at construction and is
         * already in the spelling the store returns, so this row asks the kind and nothing else. It
         * is DynamoDB's own `N` and the one native numeric term; `number` and `decimal` are
         * adapters over it and carry their own conversions.
         */
        case 'number':
            return {
                encode: (value: unknown) =>
                    value instanceof DynamoNumber
                        ? carrying('N', value.digits)
                        : new CodecError(
                              `${rendered(value)} is not a DynamoNumber; build one with DynamoNumber.from or DynamoNumber.fromNumber`,
                          ),
                decode: (attribute) =>
                    andThen(expect('N', attribute), storedNumber),
            }
        case 'string':
            return groundCodec('string', 'S', 'a string', "an 'S'")
        case 'boolean':
            return groundCodec('boolean', 'BOOL', 'a boolean', "a 'BOOL'")
        case 'binary':
            return groundCodec('binary', 'B', 'a `Uint8Array`', "a 'B'")
    }
}

/**
 * The pair of a literal of one value: the ground pair of its base, and the membership test.
 * `denote` reads it for a literal primitive, and `literalCodec` reads it for a one-value literal,
 * so one statement answers for both routes.
 */
export const literalPair = (def: Literal): Pair => {
    const allowed: readonly LiteralValue[] = [def.v]
    /**
     * `inL`, answering with the **member of `ℓ`** rather than with `true`.
     *
     * The model's is a `Bool` and it does not need to be more: Lean has no reference
     * identity, so two `ByteArray`s with the same octets *are* one value and `p` returning
     * "the value" is unambiguous. JS has two objects for that one value, and returning the
     * declared one is how this language spells the model's answer — a `decode` that handed
     * back the array off the wire would answer with a value the type says is one of `ℓ`
     * and `===` says is not.
     */
    const member = (value: unknown): LiteralValue | undefined =>
        allowed.find((one) => sameLiteral(one, value))
    const refuse = (value: unknown) =>
        new CodecError(
            `${namedLiteral(value)} is not one of ${allowed
                .map(namedLiteral)
                .join(', ')}`,
        )
    const base = groundOf(def.base)
    return {
        encode: (value: unknown, enclosing) =>
            member(value) === undefined
                ? refuse(value)
                : writeAny(base, value, enclosing),
        decode: (attribute, enclosing) =>
            andThen(base.decode(attribute, enclosing), (read) => {
                const found = member(read)
                return found === undefined ? refuse(read) : found
            }),
    }
}

/**
 * The pair of a choice among one-value literals of one base: a membership test on the ground pair
 * of the base. The general union reads the same choice through `altSem`, and its refusals are the
 * sentences of {@link naming} and {@link unmatchedAmong}, so the two routes give one text. The
 * ground pair of the base refuses an attribute of another member, so the read needs no filter by
 * member, and the attempt of each option is one test of membership.
 */
export const literalsPair = (
    options: readonly [Literal, ...Literal[]],
): Pair => {
    const [head] = options
    const base = head.base
    const values = options.map((one) => one.v)
    const ground = groundOf(base)
    const member = (value: unknown): LiteralValue | undefined =>
        values.find((one) => sameLiteral(one, value))
    const listed = values
        .map((one) => `${literalForm(base, undefined)}(${namedLiteral(one)})`)
        .join(' | ')
    return {
        encode: (value: unknown, enclosing) => {
            if (member(value) !== undefined)
                return writeAny(ground, value, enclosing)
            const held = asRecord(value)
            return unmatchedAmong(
                naming('this value', held ? namesOf(held) : undefined),
                listed,
            )
        },
        decode: (attribute, enclosing) => {
            // a decode takes the stored value as it comes, and the value is not parsed here
            const carried =
                typeof attribute === 'object' && attribute !== null
                    ? memberOf(attribute)
                    : undefined
            const map = carried === 'M' ? attribute.M : undefined
            const refused = () =>
                unmatchedAmong(
                    naming('this attribute', map ? namesOf(map) : undefined),
                    listed,
                )
            const read = ground.decode(attribute, enclosing)
            if (failed(read)) return refused()
            return member(read) ?? refused()
        },
    }
}

/**
 * The pair of a list, from the pairs of its positions: `denote` reads the pairs of the child terms,
 * and `array` and `list` read the pairs that the child codecs carry. The shape word of a message
 * comes from the positions: no declared position and one spread is what `array` builds, an empty
 * suffix is what `tuple` builds, and everything else only `list` can spell.
 */
export const listPair = (
    pre: readonly Pair[],
    spread: Pair | undefined,
    suf: readonly Pair[],
): Pair => {
    const declared = pre.length + suf.length
    const shape =
        declared === 0 && spread ? 'array' : suf.length === 0 ? 'tuple' : 'list'
    /** `align`: the arity test, which comes before any position is read. */
    const aligned = (
        length: number,
        say: (arity: number) => string,
    ): CodecError | undefined =>
        (spread ? length < declared : length !== declared)
            ? new CodecError(`${say(declared)}, found ${length}`)
            : undefined
    const atLeast = spread ? 'at least ' : ''
    /**
     * The codec at one position, which needs the **length** as well as the index: the
     * suffix aligns from the right, so which positions it holds depends on how long the
     * value is. The prefix and the suffix cannot overlap here, because `aligned` has
     * already turned down every length below `declared`.
     */
    // each read follows the length test that bounds the index. The checker adds `undefined` to an index read (TS2322).
    const at = (index: number, length: number): Pair =>
        index < pre.length
            ? (pre[index] as Pair)
            : index >= length - suf.length
              ? (suf[index - (length - suf.length)] as Pair)
              : (spread as Pair)
    return carriedCodec(
        (value): value is readonly never[] => Array.isArray(value),
        'L',
        (value) =>
            new CodecError(
                `${describeShape(value)} is not an array, and \`${shape}\` writes an 'L' — a codec's input is typed, so this is a value that reached \`encode\` past its type`,
            ),
        (held, enclosing) =>
            aligned(
                held.length,
                (arity) => `expected ${atLeast}${arity} elements`,
            ) ??
            every(held, (one, index) =>
                at(index, held.length).encode(one, enclosing),
            ),
        (carried: readonly AttributeValue[], enclosing) =>
            aligned(
                carried.length,
                (arity) => `expected a list of ${atLeast}${arity}`,
            ) ??
            every(carried, (one, index) =>
                at(index, carried.length).decode(one, enclosing),
            ),
    )
}

/**
 * The pair of a set, over the term of its element and the codec of the element. `denote` reads the
 * codec of the child term, and `set` reads the codec that the caller passed. Which wire set follows
 * from the member of the element, which `judge` checked is `S`, `N` or `B`.
 */
export const setPair = (
    elem: Term,
    inner: Pick<AnyCodec, 'encode' | 'decode'>,
): Pair => {
    const one = termMember(elem)
    if (one !== 'S' && one !== 'N' && one !== 'B') {
        // `judge` refuses a set of any other member first, so this narrows `one` for `setMember`
        throw new CodecError(
            'codecOfTerm received a set that the judge did not refuse',
        )
    }
    const member = one
    const setMember = setMembers[one]
    // `member` is the member that the term of the element states (`one` above), so the read exists.
    // The checker types the read as the whole `Result` (TS2322).
    const carried = (value: unknown): Result<string | Uint8Array> =>
        andThen(
            encodeAny(inner, value),
            (written) => written[member] as string | Uint8Array,
        )
    return {
        encode: (value: unknown) =>
            !(value instanceof Set)
                ? new CodecError(
                      `${describeShape(value)} is not a \`Set\`, and a ${setMember} is written from one — a codec's input is typed, so this is a value that reached \`encode\` past its type`,
                  )
                : andThen(every([...value], carried), (written) =>
                      // two members that write one stored member make a set that DynamoDB
                      // refuses, and a merge would decode to a smaller set
                      wireSet(setMember, written, {
                          empty: `DynamoDB has no empty ${setMember}; omit the attribute or use array(...)`,
                          repeated: `two members of this set write one ${member}, and DynamoDB refuses a ${setMember} that repeats a member`,
                      }),
                  ),
        decode: (attribute) =>
            andThen(
                andThen(expect(setMember, attribute), (carried) => {
                    // `expect` returns the payload of the set member, which holds text or bytes. The checker types it as
                    // the union of the three set payloads (TS2345).
                    const members = carried as readonly (string | Uint8Array)[]
                    const fault = faultOfSet(setMember, members)
                    if (fault !== undefined) {
                        return setFaultError(setMember, fault)
                    }
                    return every(members, (raw) =>
                        inner.decode(carrying(member, raw)),
                    )
                }),
                (read) => {
                    // the model's `setImage` refuses an image that is not injective, and
                    // `Set` would merge the two members into one value. An element that is a
                    // `legacy` takes the merge as the migration, and any other element refuses it:
                    // the refusal guards an `IsoCancels` that nothing checks
                    const first = new Map<unknown, number>()
                    for (const [at, one] of read.entries()) {
                        const earlier = first.get(one)
                        if (earlier !== undefined && !isLegacyElement(elem)) {
                            return new CodecError(
                                `members ${earlier} and ${at} of this ${setMember} read to one value, and a set holds each value one time, so the value read would not write back as this attribute`,
                            )
                        }
                        first.set(one, at)
                    }
                    return new Set(read)
                },
            ),
    }
}

/**
 * The pair of an object, from the pair of its body: {@link bodySem} carried into an `M`. The row is
 * the wrapper and the body is the content, which is the split of the attributes — a codec writes
 * the attributes of that codec, and `item` is the one place that writes no map. `denote` reads the
 * body of the term, and `object` reads the body that it composed from the pairs of its fields.
 */
export const objectPair = (body: ItemPair): Pair =>
    carriedCodec(
        (value): value is Record<string, unknown> =>
            asRecord(value) !== undefined,
        'M',
        (value) =>
            new CodecError(
                `${describeShape(value)} is not a plain object, and an object writes an 'M' — a codec's input is typed, so this is a value that reached \`encode\` past its type`,
            ),
        body.encode,
        (carried: Readonly<Record<string, AttributeValue>>, enclosing) =>
            body.decode(carried, enclosing),
    )

/**
 * **What a term means**, as one function on the definition.
 *
 * Every constructor's pair comes from here, so there is one description of what a term denotes
 * rather than one per constructor beside a definition that says the same thing. The model's
 * `denote` is this function and the rows below answer to its combinators one for one.
 *
 * **A definition's children are terms, and no row here reaches into a child codec's pair.** Where a
 * row needs one it calls `pairOf`, which memoises on the frozen term and answers what was already
 * built, so recovering a child costs a lookup rather than a construction. A row that needs the
 * codec of a child judges the child with `judged`, and then calls `codecAtLevel` at the level `0`,
 * which reads that memoised pair. A term that no former built has no other judgment of its child. A
 * container writes a child through `pairOf`, because the pair takes the level of the child. The
 * checker holds this rather than a reader: every child position of a `Term` is a `Term`, so
 * `def.elem.encode` is a type error and not a habit to avoid.
 *
 * **There is no `default`, and that is the guard.** Every `Term` kind has a row, so the switch
 * is exhaustive and the type checker knows it — a new kind with no row makes `def` something other
 * than `never` at the end of the switch and stops the build. A thrown default would replace that
 * with a runtime message, which is the weaker of the two and the one a test has to go looking for.
 */
export const denote = (def: Term): Pair => {
    switch (def.kind) {
        /**
         * The rule `(list)`: the one positional container, with the arity test before any position.
         *
         * The model's two builder shapes, `arrayCodec` and `tupleCodec`, are abbreviations of
         * `listCodec`. The row is the `list` case of `Alg.Scoped.TOp.run`, and `Alg.lawful_listCodec` is the lemma.
         * `Alg.alignL_eq_some` settles the spread: the arity test comes **before** the
         * positions, because a list of the wrong length has no entrywise reading at all. `alignL`
         * is the model's name for that step; here it is the two length tests, and they are the
         * same fact — a list with a spread aligns at *at least* its declared positions, one
         * without at exactly them.
         *
         * A `Uint8Array` of the right length has the right `length` and is not a list, which is
         * what the length tests alone could not say. The term's `list` row asks `Array.isArray`
         * before it counts, and so does this, which is what makes the arity messages mean what
         * they say.
         *
         * The element codecs are handed over rather than closed over per call: a closure per call
         * to encode a list is a closure per list in every item written. `every` iterates whatever
         * is iterable, so a string arrived as its characters until the shape was asked first.
         *
         * The shape word comes from the term, because the term is what says which shape it is:
         * no declared position and one spread is what `array` builds, an empty suffix is what
         * `tuple` builds, and everything else only `list` can spell.
         */
        case 'list':
            return listPair(
                def.pre.map(pairOf),
                def.spread && pairOf(def.spread),
                def.suf.map(pairOf),
            )
        /**
         * The rule `(set)`, and the one product that is **not** a {@link carriedCodec}. The model says
         * why: its attribute side is a choice among three wire sets rather than one member, so
         * there is no single `A` prism to carry a payload into.
         *
         * The set is the lift of its element's codec: each member is written and read through the
         * element, so a restriction, a literal and an adapter at the element run on every member.
         * Which wire set follows from the element's member, which `judge` checked is `S`, `N`
         * or `B`, the DynamoDB set obligation.
         *
         * **Empty is refused in both directions, and the read side is the one that matters.**
         * DynamoDB never stores an empty `SS`, so an item carrying one was written by something
         * else; decoding it would hand back a value this codec's own `encode` refuses, which is
         * the pair's two halves disagreeing about what it holds — **(C)** failing.
         *
         * `value.size` is `undefined` on anything that is not a `Set`, so `=== 0` was false for a
         * string and `[...value]` then spread it into its characters: `set(string)` wrote
         * `{ SS: ['a','b','c'] }` for `'abc'`. The `set` row asks `instanceof Set` first.
         */
        case 'set': {
            // a slice, a meet or an opening builds a term whose children no former built, so this
            // row is where the judgment of such an element runs
            judged(def.elem)
            return setPair(def.elem, codecAtLevel(def.elem, 0))
        }
        /**
         * The object: {@link bodySem} carried into an `M`. The row is the wrapper and the body is
         * the content, which is the split of the attributes — a codec writes the attributes of that codec,
         * and `item` is the one place that writes no map.
         */
        case 'object':
            return objectPair(itemSem(def))
        /** The rule `(held)`. `Lawful.held1` is the lemma; the adapter is data the term carries. */
        case 'held':
            return heldPair(pairOf(def.inner), def)
        /** The rule `(refine)`. `Lawful.restrict` is the lemma; `q` is data the term carries. */
        case 'refine':
            return refinePair(pairOf(def.inner), def.q)
        /**
         * The rule `(legacy)`: the current reading, extended by an older one — the model's
         * `Codec.extendRead`. The model proves the core laws only (`LawfulCore.extendRead`): a
         * canonical read fails, and `legacy_breaks_MP` is the refutation. A `legacy` is the union of
         * the current codec and an older option that writes nothing (`extendRead_f_eq_alt`), so the
         * write side is the current one.
         *
         * The order of the two reads is how the host computes that union: where `legacyOk` admits the
         * declaration, no attribute observes the order (`legacy_isJoin`). The host union would decide
         * admission on each write, so this special form keeps the write and the current read cheap.
         * The current encoding is tried first and on its own, so the path every row written since
         * the migration takes allocates nothing — no `[current, ...older]` to walk and no list of
         * reasons collected for a failure that did not happen.
         *
         * The rule `(legacy)`'s first premise, `ran(r) ⊆ dom(e)`, is checked here and nowhere earlier:
         * `older` is a function, so what it returns is known only once it has answered. Without
         * the check the row decodes and the write-back refuses, which is **(C)** broken at the
         * migrated row and reported at the next write instead of at this read.
         */
        case 'legacy':
            return legacyPair(pairOf(def.inner), pairOf(def.from), def.r)
        /**
         * A `ref`: the pair of its target, read on use, because `ref` builds the pair before a
         * scope binds the name. The row recurses on the **value**, never on the term, which is
         * what makes it terminate: a value is finite.
         */
        case 'ref':
            return {
                encode: (value, enclosing) =>
                    pairOf(usedTargetOf(def)).encode(value, enclosing),
                decode: (attribute, enclosing) =>
                    pairOf(usedTargetOf(def)).decode(attribute, enclosing),
            }
        /**
         * The rule `(union)`: the join, resolved by the first option that admits. `lawful_altCodec` is the lemma and
         * `altSem` is the resolution — one rule, serving both the attribute pair here and the item
         * pair an all-object union also offers.
         *
         * **The write side decides and the read side attempts**, and that asymmetry is the model's.
         * Admission is the write domain of the meaning, so the writable side selects by
         * asking rather than by trying; the readable side has no port of `Closed.AdmA` in this library to ask, so
         * it tries. The same holds from the other end: the two families are independent,
         * and a pair separated on one side only is not separated.
         */
        case 'union':
            return altSem(def.options.map(optionOfTerm)).pair
        /**
         * The bottom: the codec that admits no value.
         *
         * `Codec.empty` on the model's side, whose laws hold vacuously because both domains are
         * empty. A refusal in both directions and a value rather than a throw, as every other row.
         */
        case 'never':
            return neverPair
        /**
         * The rule `(opaque)`: the recursive union of everything self-identifying, and total: a number
         * is a `DynamoNumber`. The two numeric policies are `held` over this row. `lawful_opaq` is the lemma, and it is a *theorem* rather
         * than an obligation — the model's `TOp.obl .opaq` is `True`, which is what makes
         * `opaque` a well-behaved `custom`: the same analysis with the opposite warranty. A
         * `custom` carries a premise its author owes; this carries none, because the calculus
         * proves the laws for it.
         *
         * The model's codec is `Ω`, which is `Alg.idCodec`: with one carrier, each datum identifies
         * itself. The host has two carriers, so the pair is this library's own recursion over the
         * input, and the row asks it.
         */
        case 'opaq':
            return opaquePair
        case 'prim': {
            /**
             * The rule `(literal)`, and it is **not** a sixth ground term: `literalCodec k x` is
             * `(baseCodec k).restrict (inL k x)`, the base's pair narrowed to membership of `x`. The
             * base is the index, so the row reaches it by denoting the primitive of the base.
             *
             * **What the base's own read gate buys, stated where it is now free.** The hand-written
             * row re-checked `isNumeral` before consulting `ℓ`, because `Number` is far more permissive
             * than an `N` — it reads `''`, whitespace, `0x10` and `0b11`, none of which DynamoDB hands
             * back, and membership in `ℓ` does not filter them out: `number(0, 1, 2)` read `{ N: '' }`
             * as `0`. Going through the base means that gate is the base's, asked once, and the row no
             * longer restates it.
             *
             * **At `number` the predicate is on the read value and not on the stored text**, which is
             * the model's `inL` at that base and the one place where the two literal rules part: a string
             * literal's stored text *is* its value, a numeric literal's is not.
             */
            if (def.v !== undefined) return literalPair(def)
            /**
             * **The `NULL` point, and it is not a {@link groundCodec} here.** The reason is this
             * library's and not the model's: the model has one construction for all five bases,
             * `fiberCodec`, the identity on the data of one member.
             *
             * `groundCodec` is not that construction. It is a shape test and a `carrying`, which
             * carries the *value* into the member — and `NULL`'s payload is the constant `true`, which
             * no value supplies. Being generic over it would mean taking the prism pair as arguments
             * rather than a shape and a member, which is a larger construction than four rows.
             *
             * `encode` checks, though the type already says so: the admissible set is one value and
             * this library owns it, so an unchecked `encode` would write `NULL` for anything that
             * reached it — a pair whose `e` is defined outside its own held set. A literal checks for
             * the same reason.
             */
            if (def.base === 'null') return nullPair
            return groundOf(def.base)
        }
    }
}

/** What a position declares: anything that holds a term at `def`, a codec and a pattern of `narrow` included, or a field. */
type Declared = { readonly def: Term } | Field

/**
 * What a declaration holds: a term, or a field that marks one.
 *
 * **The one refusal of a value that is no codec.** A bare spec, `null`, `undefined` and a number
 * have no definition, and every builder reads a child through this function or through
 * {@link termOf}, so the refusal stands here and nowhere else. A codec and a field each hold a term
 * at `def`, and a field has a `mark`. The types refuse each of these calls, so the caller is one that
 * arrived past a cast.
 */
export const defOf = (declared: Declared): Term | Field => {
    const def = declared?.def
    // a declaration with a kind of its own is a field, or a position that no name takes
    const kind: unknown =
        typeof def === 'object' && def !== null && 'kind' in declared
            ? declared.kind
            : undefined
    if (
        typeof def !== 'object' ||
        def === null ||
        !('kind' in def) ||
        (kind !== undefined && kind !== 'field')
    ) {
        throw new CodecError(
            'this position takes a codec, and the value is not one. To describe the attributes of an object, pass `object(...)` around the spec',
        )
    }
    return 'kind' in declared ? declared : def
}

/**
 * A declaration's term, refusing a field where a term is wanted.
 *
 * `optional(c)` and `fill(c, v)` denote a `Field`, and no `Term` position accepts one — which
 * the positional guards refuse in the *type* at every site that could go wrong. This is the runtime
 * half, at the one place a child is taken from a codec a caller handed over.
 */
export const termOf = (declared: Declared): Term => {
    // a declaration and not a codec, which is what keeps the refusal below reachable: a codec's
    // definition is a term, so a parameter of `AnyCodec` would make this a branch the checker
    // says cannot be taken, and the caller it is for is the one that arrived past a cast
    const def = defOf(declared)
    if (def.kind === 'field') {
        throw new CodecError(
            `\`${def.mark}\` marks a *field* — whether a name may be absent — and this position takes a term. The type says so too; this call reached here past a cast`,
        )
    }
    return def
}

/**
 * **The guard of the model, at one term**: a refusal where a recursion of the term reads the input
 * of its own entry (level `2` of {@link recursionUse}), or where caller code makes that input
 * through an adapter on its path (level `3`), and nothing otherwise. The refusal carries the term,
 * so a checker states the model's guard on the term that the host refused. `entry` names the scope
 * entry that the term defines, and the message names the entry.
 */
export const guard = (
    t: Term,
    entry?: string,
): RecursionRefused | undefined => {
    const use = recursionUse(t)
    if (use !== 2 && use !== 3) return undefined
    return new RecursionRefused(
        t,
        use,
        guardReason(
            entry === undefined
                ? `this \`${t.kind}\` term`
                : `[scope] '${entry}'`,
            use,
        ),
    )
}

/** The text of a refusal of the model's guard, at the subject that the caller names. */
const guardReason = (subject: string, use: 2 | 3): string =>
    use === 3
        ? `${subject} reaches a recursion with an adapter (\`held\` or \`legacy\`) on its path. Caller code makes the input of the inner term at any depth, so the model's guard refuses the recursion. Put no adapter on the path of a recursion`
        : `${subject} reaches a recursion with no list or object on its path. The model's guard refuses a recursion that reads the input of its own entry. Put the recursion below a list or an object`

/**
 * **A declared position that nothing fills makes the whole list unconstructible.** The model types
 * such a list and gives it an empty held set, which is correct as a model. The host refuses the
 * list, because the declaration is a second spelling of `never`, and the trap is that the
 * declaration looks like a schema. The spread is not a slot: a value of exactly the declared
 * length omits every spread position, as in the model's `Term.list`. `array` and `list` run this
 * and {@link guard} at the declaration, so they reach no judgment of another kind.
 */
export const judgeList = (t: TermNode<'list'>): CodecError | undefined => {
    const at = [...t.pre, ...t.suf].findIndex((child) => holdsNoValue(child))
    return at === -1
        ? undefined
        : new CodecError(
              `position ${at} of the declared positions is \`never\`, so nothing fills it and the list holds no value at all — use \`never\` itself if that is what you meant`,
          )
}

/**
 * **The DynamoDB set obligation, and a law.** A stored set holds elements of one member of `S`,
 * `N` or `B`, the model's `SetElem`. A `legacy` element (through `refine`) is accepted where its
 * current term and its older term read one member, as the options of a union must: the set read
 * takes the alias at the element, and a merge of an older value with a current value is the
 * migration. An element that reaches a `legacy` and is not one, as a
 * `held` over one, is refused. Such a set read would accept a merge through the adapter of the
 * `held`, and nothing tells that merge from an adapter that breaks `IsoCancels`, which nothing
 * checks.
 */
export const judgeSet = (t: TermNode<'set'>): CodecError | undefined => {
    const member = termMember(t.elem)
    if (member !== 'S' && member !== 'N' && member !== 'B')
        return new CodecError(
            isLegacyElement(t.elem)
                ? `a set holds elements of one carrier, and the current term and the older term of this \`legacy\` element do not read one member of \`S\`, \`N\` or \`B\`${member ? ` (they read '${member}')` : ''}. Put the \`legacy\` around the whole set`
                : `a set holds strings, numbers or binary, and this element writes ${member ? `'${member}'` : 'no single member'}`,
        )
    if (widensRead(t.elem) && !isLegacyElement(t.elem))
        return new CodecError(
            `a set's element reaches \`legacy\` and is not one: a merge through the adapter of a \`held\` cannot be told from an adapter that breaks \`IsoCancels\`, which nothing checks. Make the element the \`legacy\` itself, or put \`legacy\` around the whole set`,
        )
    return undefined
}

/**
 * **A name that the row always writes, at a node that holds no value.** The model gives such an
 * object an empty held set. The host refuses the object for the reason of the list. `optional` is
 * the mark that makes the name a non-slot.
 */
export const judgeObject = (t: TermNode<'object'>): CodecError | undefined => {
    for (const [name, field] of Object.entries(t.body.fields))
        if (alwaysWritten(field) && holdsNoValue(field.def))
            return new CodecError(
                `'${name}' is declared at \`never\` and the row always writes it, so the object holds no value at all — mark it \`optional\`, or use \`never\` itself`,
            )
    return undefined
}

/**
 * **Each two options of a union are compatible**, the model's obligation `TOp.obl` at `union`. A
 * pair that the declaration cannot show compatible is refused, and so is an option on a recursive
 * spine. The test runs where the options reach no unbound `ref`, or on the closed copy that a
 * scope judges.
 */
export const judgeUnion = (t: TermNode<'union'>): CodecError | undefined => {
    if (unboundRefs(t.options).size > 0) return undefined
    for (const [at, option] of t.options.entries()) {
        const use = recursionUse(option)
        if (use === 2 || use === 3)
            return new CodecError(
                guardReason(`option ${at + 1} of this union`, use),
            )
    }
    for (const [at, x] of t.options.entries())
        for (const y of t.options.slice(at + 1))
            if (!agrees(x, y))
                return new CodecError(
                    `${describeOf(x)} and ${describeOf(y)} are not shown compatible: an adapter or a \`ref\` is on a side, and the declaration cannot show that a value both admit is written to one attribute, or that an attribute both read is read to one value. Write the overlap as an option of its own and exclude it from the other two, for example with an \`optional(never)\` name, or give the entity a discriminator and use discriminatedUnion`,
                )
    return undefined
}

/**
 * **A `legacy` reads one value at each attribute that its two terms read**, the model's
 * `Closed.legacyOk`. The older reader runs only where the current term reads nothing, so an
 * attribute that both terms read is read through the current term and `decode` never sees it. The
 * declaration is refused unless the two terms read no attribute in common, or the older codec holds
 * the current type (no `decode`) and the two terms read one value at each shared attribute. The
 * test runs where the two terms reach no unbound `ref`, or on the closed copy that a scope judges.
 */
export const judgeLegacy = (
    inner: Term,
    from: Term,
    identity: boolean,
): CodecError | undefined => {
    if (unboundRefs([inner, from]).size > 0) return undefined
    if (storedApart(inner, from)) return undefined
    if (identity && agreesRead(inner, from)) return undefined
    const named = `${describeOf(inner)} and ${describeOf(from)}`
    // a list reads the empty list, so two lists share that attribute whatever their elements are
    const cure =
        inner.kind === 'list' || from.kind === 'list'
            ? '. A list stored term reads the empty list too: give the older list a first element, as in `list(x, spread(x))`, so that an old empty row reads through the current term'
            : ''
    return new CodecError(
        identity
            ? `\`legacy\` reads ${named}, and an attribute that both read is not shown to be read to one value. The older codec holds the current type, so the two terms must read one value at each attribute that they share. Name the older format by a codec that reads other attributes, or make the two terms agree`
            : `\`legacy\` reads ${named}, and both can read one attribute. The current term answers first, so \`decode\` never runs at an attribute that the current term reads. A reader that is not the identity needs a stored term that shares no attribute with the current term: name the older format by a codec that reads other attributes${cure}`,
    )
}

/** The pair of `opaque`: the recursion over the input, which a policy and the marshaller read through. */
export const opaquePair: Pair = {
    encode: (value: unknown, enclosing) => encodeUnknown(value, enclosing),
    decode: (attribute, enclosing) => decodeUnknown(attribute, enclosing),
}

/** The pair of the `NULL` point: the one value `null`. */
export const nullPair: Pair = {
    encode: (value) =>
        value === null
            ? carrying('NULL', true)
            : new CodecError(
                  `${describeShape(value)} is not null, and this codec holds nothing else`,
              ),
    decode: (attribute) => andThen(expect('NULL', attribute), () => null),
}

/** The pair of the bottom: a refusal in both directions. */
export const neverPair: Pair = {
    encode: () =>
        new CodecError(
            '`never` admits no value, so there is nothing to write through it',
        ),
    decode: () =>
        new CodecError(
            '`never` admits no value, so no stored attribute reads back through it',
        ),
}

/** The pair of a `held`: the pair of the inner term, through the adapter that the term carries. */
export const heldPair = (inner: Pair, def: TermNode<'held'>): Pair =>
    heldThrough(inner, { encode: def.f, decode: def.g })

/** The pair of a `refine`: the pair of the inner term, restricted to the values that `q` holds. */
export const refinePair = (inner: Pair, q: TermNode<'refine'>['q']): Pair =>
    restrict(inner, holds(q), (value) => refusedBy(q, value))

/**
 * The pair of a `legacy`: the current reading, extended by an older one. The write side is the
 * current one, and the older reader answers only where the current reading fails. The older
 * reader is the caller's, so a throw of it is a refusal of the read.
 */
export const legacyPair = (
    current: Pair,
    from: Pair,
    older: TermNode<'legacy'>['r'],
): Pair => {
    return {
        encode: current.encode,
        decode: (attribute, enclosing) => {
            const read = current.decode(attribute, enclosing)
            if (!failed(read)) return read
            // the older reader is the caller's, so it may throw rather than return, and
            // the throw is a refusal of this read, as `held` reads a throw of the caller
            let older_: unknown = from.decode(attribute, enclosing)
            try {
                if (!failed(older_) && older !== undefined)
                    older_ = older(older_)
            } catch (thrown) {
                older_ = new CodecError(
                    `the older reader threw: ${thrownReason(thrown)}`,
                )
            }
            if (!failed(older_)) {
                if (!writesAt(current, older_, enclosing)) {
                    return new CodecError(
                        `an older encoding read this attribute as ${describeShape(older_)}, which the current encoding cannot write. A migration has to land on values that can be written back, or the row reads and then refuses on the way out`,
                    )
                }
                return older_
            }
            return new CodecError(
                `no encoding could read this attribute; tried the current one and one older: ${read} | ${older_}`,
            )
        },
    }
}

/**
 * **A wall reaches no cycle.** A wall is a `held` or a `legacy` with an older reader, and reads its
 * argument through caller code at any depth. A wall that reads an entry on a cycle makes the flat
 * system non-contractive. The rule passes a wall that reads a `ref` that no scope binds, and the
 * scope judges the closed copy.
 */
export const judgeWall = (
    t: TermNode<'held' | 'legacy'>,
): CodecError | undefined => {
    const args = t.kind === 'held' ? [t.inner, t.outer] : [t.inner, t.from]
    const entry = unboundRefs(args).size > 0 ? undefined : cycleEntryOf(args)
    return entry === undefined
        ? undefined
        : new CodecError(
              `\`${t.kind === 'held' ? 'held' : 'legacy'}\` reads '${entry}', an entry on a cycle. A wall reads its argument through caller code at any depth, so a wall that reads an entry on a cycle makes the flat system non-contractive, and the meaning of the codec needs a DAG of scopes with constants. Put the wall over a codec that reaches no cycle`,
          )
}

/**
 * **The judgment of a container at its declaration**: the refusal of its own kind, then the guard
 * of the model. Each constructor passes the judge of its own kind, so a bundle of one container
 * holds the judge of that kind and no other. A refusal throws.
 */
export const judgedBy = (t: Term, own: CodecError | undefined): void => {
    const refusal = own ?? guard(t)
    if (refusal) throw refusal
}

/**
 * **The judgment of one node**: the refusal of the first host rule that the node breaks, or
 * nothing. Each rule reads the node that a child names (`nodeOf`), so a `ref` and its
 * target get one verdict. A rule that reads a `ref` that no scope binds passes, and the scope
 * judges the closed copy. `declaring` is false where a scope judges a copy.
 *
 * Each former builds its codec through `codecOfTerm` of `capabilities.ts`, so the judgment runs at each
 * declaration. A scope runs the guard on each entry, then the judgment of each copy. Each case
 * states its reason.
 */
export const judge = (t: Term, declaring: boolean): CodecError | undefined => {
    switch (t.kind) {
        // **A declared position that nothing fills makes the whole list unconstructible.** The
        // model types such a list and gives it an empty held set, which is correct as a model. The
        // host refuses the list, because the declaration is a second spelling of `never`, and the
        // trap is that the declaration looks like a schema. The spread is not a slot: a value of
        // exactly the declared length omits every spread position, as in the model's `Term.list`
        case 'list': {
            const refusal = judgeList(t)
            if (refusal) return refusal
            break
        }
        // **A name that the row always writes, at a node that holds no value.** The model gives
        // such an object an empty held set. The host refuses the object for the reason of the
        // list. `optional` is the mark that makes the name a non-slot
        case 'object': {
            const refusal = judgeObject(t)
            if (refusal) return refusal
            break
        }
        // **The DynamoDB set obligation, and a law.** A stored set holds elements of one member of
        // `S`, `N` or `B`, the model's `SetElem`. An element that reaches a `legacy` and is not one
        // is refused
        case 'set': {
            const refusal = judgeSet(t)
            if (refusal) return refusal
            break
        }
        // **A wall reaches no cycle.** A wall is a `held` or a `legacy` with an older
        // reader, and reads its argument through caller code at any depth. A wall that reads an
        // entry on a cycle makes the flat system non-contractive. With no such wall, the meaning of
        // a closed codec is one flat guarded system with a unique solution. A wall over an acyclic
        // entry stays legal, because the emitter prints an acyclic `ref` in place. A cycle anywhere
        // below the wall counts, so the rule passes a wall that reads a `ref` that no scope binds,
        // and the scope judges the closed copy. The scope runs its guard first, so a wall on a cycle
        // that the guard refuses keeps the refusal of the guard
        case 'held': {
            const refusal = judgeWall(t)
            if (refusal) return refusal
            break
        }
        // **A `legacy` reads one value at each attribute that its two terms read**, the model's
        // `Closed.legacyOk`. The current term answers first, so at an attribute that the current
        // term reads the older reader never runs. A reader that is not the identity is caller code,
        // so the declaration shows no agreement for it and admits it only where the two terms read
        // no attribute in common. The test runs where the two terms reach no unbound `ref`, or on
        // the closed copy that a scope judges
        case 'legacy': {
            const refusal =
                judgeWall(t) ?? t.judged(t.inner, t.from, t.r === undefined)
            if (refusal) return refusal
            break
        }
        // **Each two options of a union are compatible**, the model's obligation `TOp.obl` at
        // `union`, under which the meaning of the union is the join of its options
        // (`altCodec_eq_join`). Two compatible options that both admit a value write the value to
        // one attribute, and two that both read an attribute read it to one value, so no value and
        // no attribute observes the option order. A pair that the declaration cannot show
        // compatible is refused, because there the order would choose an owner of the overlap that
        // nobody named. The test reads through each `ref` on the spine of an option, and a
        // recursive spine does not end, so the guard of each option runs first. The test runs where
        // the options reach no unbound `ref`, or on the closed copy that a scope judges. A `union`
        // guards its options here, so the guard below skips the union itself
        case 'union': {
            const refusal = judgeUnion(t)
            if (refusal) return refusal
            break
        }
        // **A `ref` is guarded where a scope binds it.** An unbound `ref` closes no cycle, so the
        // guard reads nothing of it here, and the scope that binds the name runs the walk with every
        // name bound
        case 'ref':
            return undefined
        // a kind with no construction rule of its own reaches the guard only
        case 'prim':
        case 'refine':
        case 'opaq':
        case 'never':
            break
        // the arm for a kind that has no row is the build error, so a new kind states its rule
        default:
            return t satisfies never
    }
    // **A recursion that the model's guard refuses is refused where its term is declared.** A path
    // with no container reads the input of its own entry, and encode then overflows the stack. A
    // path with an adapter lets caller code make the input at any depth. A scope guards each entry
    // of its closed copy first, so the judgment of a copy skips the guard
    return declaring ? guard(t) : undefined
}

/** **The judgment of a node.** A refusal throws. */
export const judged = (t: Term, declaring = true): void => {
    const refusal = judge(t, declaring)
    if (refusal) throw refusal
}

/**
 * **One pair per term**, which a container reads to pass its level to a child. A public `encode`
 * starts the count again at `0`, so a container writes a child through this and not through
 * `codecOfTerm` of `capabilities.ts`.
 */
const pairs = new WeakMap<Term, Pair>()

/**
 * The pair that a codec carries in {@link pairSlot}. Every codec of this library has it, because
 * `codecWithPair` fills it. A codec without the slot is none that this library built, and a
 * container cannot take its pair, so the read refuses.
 */
export const pairOfCodec = (codec: AnyCodec): Pair => {
    // a slot is a symbol that no published type declares, and `codecWithPair` writes it. A declaration on
    // `AnyCodec` needs `Pair` from this layer, which `layer_order.py` counts, and the published declarations change
    const carried = (codec as { readonly [pairSlot]?: Pair })[pairSlot]
    if (carried === undefined) {
        throw new CodecError(
            'a container needs the pair of its element, and this codec carries none: build the element with a constructor of this library',
        )
    }
    return carried
}

/** Records the pair of a term that a constructor built, so a container reads that pair. */
export const seedPair = (def: Term, pair: Pair): void => {
    pairs.set(def, pair)
}

export const pairOf = (def: Term): Pair => {
    const built = pairs.get(def)
    if (built) return built
    const made = denote(Object.freeze(def))
    pairs.set(def, made)
    return made
}

/** The refusal of a container read at the bound: the read side of {@link tooDeeplyNested}, because the decode returns a value that the encode writes back. */
const storedTooDeep = (enclosing: number): CodecError =>
    new CodecError(
        `nesting reaches ${enclosing + 1} levels of list and map, and DynamoDB stores at most ${MAX_DOCUMENT_NESTING} — the store cannot hold this attribute, so the value read would not write back`,
    )

/**
 * Nothing, or the refusal of an attribute that nests past what DynamoDB stores.
 *
 * The read side of {@link tooDeeplyNested}. A decode returns a value that the encode writes back,
 * and the encode refuses past the bound, so the decode refuses at the same bound. `enclosing`
 * counts as {@link Pair} counts it. The walk stops at the bound, so a deep attribute is a refusal
 * and not an overflow of the call stack.
 */
export const storedTooDeeply = (
    attribute: AttributeValue,
    enclosing: number,
): CodecError | undefined => {
    // a list member or a map member that is no attribute reads no container, and no codec reads it
    if (asRecord(attribute) === undefined) return notAnAttribute(attribute)
    // a payload of another type is the refusal of `expect`, so this walk reads the two containers only
    const list = Array.isArray(attribute.L) ? attribute.L : undefined
    // `storedTooDeeply` parses each member first (`asRecord(attribute)` at the top), so the cast only types the map (TS2345 on `Record<string, unknown>`).
    const map = asRecord(attribute.M) as
        | Readonly<Record<string, AttributeValue | undefined>>
        | undefined
    if (list === undefined && map === undefined) return undefined
    if (enclosing >= MAX_DOCUMENT_NESTING) return storedTooDeep(enclosing)
    if (list !== undefined) {
        for (const [index, one] of list.entries()) {
            const deep = storedTooDeeply(one, enclosing + 1)
            if (deep) return deep.under(index)
        }
    }
    return map === undefined ? undefined : membersTooDeeply(map, enclosing + 1)
}

/** {@link storedTooDeeply} over each member of a map, or of an item, which sit at `enclosing`. */
export const membersTooDeeply = (
    map: Readonly<Record<string, AttributeValue | undefined>>,
    enclosing: number,
): CodecError | undefined => {
    for (const name in map) {
        const one = map[name]
        const deep =
            one === undefined ? undefined : storedTooDeeply(one, enclosing)
        if (deep) return deep.under(name)
    }
    return undefined
}

/**
 * The codec of a term whose attribute sits inside `enclosing` levels of `L` and `M`. A public
 * codec starts at `0`. `at` starts at the level of its path: each segment past the first crosses one
 * list or map.
 */
export const codecAtLevel = <T, A extends AttributeValue>(
    def: Term,
    enclosing: number,
): AttributeCodec<T, A> => codecWithPair(def, pairOf(def), enclosing)

/**
 * The codec of a term at a level, over the pair that the caller holds. A constructor that already
 * has the pair of its kind passes the pair, and no switch over the other kinds is reached.
 */
export const codecWithPair = <T, A extends AttributeValue>(
    def: Term,
    pair: Pair,
    enclosing: number,
): AttributeCodec<T, A> => {
    // **A codec is its pair and its term, and nothing else.** `arbitrary` and `shrink` were copied
    // onto the object here for `custom`, which made one fact reachable two ways; they are on the
    // term, `arbitraryOf` and `shrinkOf` read them there, and a caller that wants to share a
    // arbitrary names it rather than reading it back off a pair.
    // a term that reads a name that no scope binds refuses each use
    const atTop: Pick<Pair, 'decode'> & {
        readonly encode: (value: never) => Result<AttributeValue>
    } = {
        encode: (value) => openRefusal(def) ?? pair.encode(value, enclosing),
        decode: (attribute) =>
            openRefusal(def) ?? pair.decode(attribute, enclosing),
    }
    return codec<T, A>(
        {
            def,
            ...(atTop as Pick<Codec<T, A>, 'encode' | 'decode'>),
        },
        pair,
    )
}

const unrecoverable = (what: string, instead: string) =>
    new CodecError(
        `${what} cannot be stored as an unknown attribute, because decoding could not tell it apart from what it decodes to. ${instead}`,
    )

/**
 * Encodes a value whose type is recoverable from what is stored, and refuses one whose is not.
 *
 * The canonical `opaque`, and **total on the wire**: every attribute has one value here. The
 * domain is exactly the values whose type is recoverable, so `decode ∘ encode = id` holds for
 * everything accepted. Accepted: `null`, `string`, `boolean`, `Uint8Array`, a `DynamoNumber`, a
 * non-empty `Set` of strings, of binary or of `DynamoNumber`s, arrays, and plain objects,
 * recursively. A JS number is refused, because a float is not the exact number that `N` stores.
 */
export const encodeUnknown = (
    value: unknown,
    /** How many `L`/`M` this value already sits inside. See {@link MAX_DOCUMENT_NESTING}. */
    enclosing = 0,
): Result<AttributeValue> => {
    if (value === null) return carrying('NULL', true)
    if (typeof value === 'string') return carrying('S', value)
    if (typeof value === 'boolean') return carrying('BOOL', value)
    if (value instanceof Uint8Array) return carrying('B', value)
    if (value instanceof DynamoNumber) return carrying('N', value.digits)

    if (typeof value === 'number') {
        return new CodecError(
            "a JS number is a binary64 float, and `opaque` holds a number exactly, as a `DynamoNumber`. Build one with `DynamoNumber.from` or `DynamoNumber.fromNumber`, declare the attribute with `dynamoNumber` or `number`, or opt in with `opaque('lossy')`.",
        )
    }

    if (typeof value === 'bigint') {
        return unrecoverable(
            'a bigint',
            'It writes `N` and reads back as a `DynamoNumber`, so `1n` would not come back as `1n`. Pass `DynamoNumber.from(value.toString())`.',
        )
    }

    if (Array.isArray(value)) {
        const deep = tooDeeplyNested(enclosing)
        if (deep) return new CodecError(deep)
        return andThen(
            every(value, (x) => encodeUnknown(x, enclosing + 1)),
            (written) => carrying('L', written),
        )
    }

    if (value instanceof Set) {
        const members = [...value]
        const written = (
            family: SetFamily,
            stored: readonly (string | Uint8Array)[],
            repeated: string,
        ): Result<AttributeValue> =>
            wireSet(family, stored, {
                empty: 'DynamoDB has no empty set',
                repeated,
            })
        // an empty set has every kind, so the rule of the set names it
        if (members.every((x): x is string => typeof x === 'string')) {
            return written('SS', members, 'this set holds one string two times')
        }
        if (members.every((x): x is Uint8Array => x instanceof Uint8Array)) {
            // a `Set` keeps two `Uint8Array`s with one content as two members
            return written(
                'BS',
                members,
                'this set holds one byte sequence two times, as two `Uint8Array`s, and a `BS` holds each byte sequence one time',
            )
        }
        if (
            members.every((x): x is DynamoNumber => x instanceof DynamoNumber)
        ) {
            // the digits are normal, so two members that are one number have one spelling
            return written(
                'NS',
                members.map((x) => x.digits),
                'this set holds one number two times, as two `DynamoNumber`s, and an `NS` holds each number one time',
            )
        }
        return new CodecError(
            'a set writes `SS`, `BS` or `NS`, and each holds one kind: every member a string, every member binary, or every member a `DynamoNumber`',
        )
    }

    if (value instanceof Map) {
        return unrecoverable(
            'a Map',
            'DynamoDB has one map member, `M`, and it decodes as a plain object. Pass an object, or use `object([string, optional(...)])` to state the value type.',
        )
    }

    if (typeof value === 'object') {
        const record = asRecord(value)
        if (!record) {
            return unrecoverable(
                `an instance of ${value.constructor?.name ?? 'a class'}`,
                'Only plain objects survive: `M` carries the own enumerable properties and nothing that says how to rebuild the instance. Convert it first — a `Date`, for example, is faithful as an ISO string.',
            )
        }
        const deep = tooDeeplyNested(enclosing)
        if (deep) return new CodecError(deep)
        return andThen(
            everyEntry(record, (v, k) =>
                isEmptyName(k)
                    ? new CodecError(
                          `a map key has no character in its name: ${emptyNameReason}`,
                      )
                    : v === undefined
                      ? new CodecError(
                            `'${k}' is undefined, and DynamoDB has no attribute holding undefined. Omit the key, or use \`optional(...)\` on a declared attribute.`,
                        )
                      : encodeUnknown(v, enclosing + 1),
            ),
            (written) => carrying('M', written),
        )
    }

    return unrecoverable(`a ${typeof value}`, 'No DynamoDB member carries it.')
}

/**
 * The stored digits as a `DynamoNumber`. Every numeric read parses an `N` here: `number`, its
 * literals, its sets, the adapters over it, and `opaque`.
 *
 * **The read admits the stored form only**, which is `Numeral.Stored` and not `Numeral.WF`. The
 * carrier normalises, so a read of `'1.0'` holds `1` and writes `'1'`: the value read does not
 * write back to the attribute read, which is **(C)** failing. The store returns no such numeral,
 * so the read refuses the numeral rather than re-spell the numeral.
 */
export const storedNumber = (carried: string): Result<DynamoNumber> =>
    isNumeral(carried)
        ? andThen(DynamoNumber.from(carried), (read) =>
              isStoredNumeral(carried)
                  ? read
                  : new CodecError(
                        `'${carried}' is not in the form the store returns: the store returns '${read.digits}' for this numeral, so the value read would not write back`,
                    ),
          )
        : new CodecError(
              `'${carried}' is not a numeral, so this attribute was not written by DynamoDB`,
          )

/**
 * The wire set that a writer stores, or the refusal of the rule of a stored set. The writer gives
 * the text of its own refusal of an empty set and of a repeated member. The members are sorted, so
 * what is stored does not depend on insertion order.
 */
const wireSet = (
    family: SetFamily,
    stored: readonly (string | Uint8Array)[],
    texts: { readonly empty: string; readonly repeated: string },
): Result<AttributeValue> => {
    const fault = faultOfSet(family, stored)
    // `family` is a value, so the checker cannot tie it to the payload type of its set. The members are those of `family`, which `faultOfSet` checked
    return fault === undefined
        ? carrying(family, [...stored].sort() as never)
        : fault.fault === 'empty'
          ? new CodecError(texts.empty)
          : fault.fault === 'repeated'
            ? new CodecError(texts.repeated)
            : setFaultError(family, fault)
}

/**
 * The refusal of a stored set that breaks its rule. The text names the family and the position of
 * the member, and no stored value: a log line that writes the refusal writes no stored data.
 */
const setFaultError = (family: SetFamily, fault: SetFault): CodecError =>
    new CodecError(
        fault.fault === 'empty'
            ? `DynamoDB has no empty ${family}, so this attribute was not written by it`
            : fault.fault === 'repeated'
              ? `DynamoDB holds no ${family} that repeats a member, so this attribute was not written by it`
              : `member ${fault.at} of this ${family} is not ${family === 'BS' ? 'binary' : 'a string'}, so this attribute was not written by DynamoDB`,
    )

/**
 * **Reads every attribute back, with the read of an `N` given.** The one walker of an untyped read:
 * `opaque` reads an `N` as the `DynamoNumber` that the store holds, and `native` reads an `N` as
 * the SDK does, or by a deviation of the caller. Nothing else differs between the two.
 *
 * DynamoDB has no empty `SS`, `NS` or `BS`, and no set that repeats a member, so an attribute that
 * holds one was written by something else. Reading it would hand back a value that no writer of
 * this library produces, so the read refuses it. A refusal names the member and no stored value:
 * a log line that writes the refusal writes no stored data.
 */
export const decodeWith = (
    read: (digits: string) => Result<unknown>,
): ((attribute: AttributeValue, enclosing?: number) => Result<unknown>) => {
    const walk = (
        attribute: AttributeValue,
        enclosing: number,
    ): Result<unknown> => {
        if (asRecord(attribute) === undefined) return notAnAttribute(attribute)
        const member = memberOf(attribute)
        switch (member) {
            case 'NULL':
                return andThen(expect(member, attribute), () => null)
            case 'S':
            case 'B':
            case 'BOOL':
                return expect(member, attribute)
            case 'N':
                return andThen(expect(member, attribute), read)
            case 'NS':
            case 'SS':
            case 'BS':
                return andThen(expect(member, attribute), (carried) => {
                    const members: readonly unknown[] = carried
                    const fault = faultOfSet(member, members)
                    return fault !== undefined
                        ? setFaultError(member, fault)
                        : member === 'NS'
                          ? andThen(
                                every(members as readonly string[], read),
                                (numbers) => new Set(numbers),
                            )
                          : new Set(members)
                })
            case 'L':
                return andThen(expect(member, attribute), (carried) =>
                    enclosing >= MAX_DOCUMENT_NESTING
                        ? storedTooDeep(enclosing)
                        : every(carried, (one) => walk(one, enclosing + 1)),
                )
            case 'M':
                return andThen(expect(member, attribute), (carried) =>
                    enclosing >= MAX_DOCUMENT_NESTING
                        ? storedTooDeep(enclosing)
                        : everyEntry(carried, (one) =>
                              walk(one, enclosing + 1),
                          ),
                )
            default:
                return new CodecError('an AttributeValue carrying no member')
        }
    }
    return (attribute, enclosing = 0) => walk(attribute, enclosing)
}

/**
 * Reads every attribute back, and a number as the `DynamoNumber` that the store holds.
 *
 * `N` and `NS` read exactly: the canonical `opaque` writes both, so a read-modify-write keeps the
 * stored type. A `Set` of `DynamoNumber`s re-encodes as the `NS` it came from.
 */
export const decodeUnknown = decodeWith(storedNumber)

/**
 * **The map over the `DynamoNumber` leaves of a canonical value.** The `g` of a `held` over the
 * canonical `opaque` is this walk: a `DynamoNumber` is a leaf, a list and a map are walked, and a
 * `Set` follows the rule of the caller, because a policy refuses a numeric set and `native` reads
 * each member. Any other value is read as it is.
 */
export const mapNumberLeaves = (
    read: unknown,
    leaf: (number: DynamoNumber) => Result<unknown>,
    set: (
        members: ReadonlySet<unknown>,
        walk: (value: unknown) => Result<unknown>,
    ) => Result<unknown>,
): Result<unknown> => {
    const walk = (value: unknown): Result<unknown> => {
        if (value instanceof DynamoNumber) return leaf(value)
        if (Array.isArray(value)) return every(value, walk)
        if (value instanceof Set) return set(value, walk)
        const record = asRecord(value)
        return record === undefined ? value : everyEntry(record, walk)
    }
    return walk(read)
}

/**
 * **A numeric policy of `opaque`, as a walk that changes the number leaves and nothing else.**
 *
 * Each policy is a `held` over the canonical `opaque`. `f` walks the caller's value to the
 * canonical value, and `g` walks the read value back. Both keep the path labels of
 * `every` and `everyEntry`. The walk refuses each value that the policy refused before it was a
 * `held`, with the same text. The canonical codec then refuses the rest, with the same text again.
 *
 * `f` stops at the nesting limit and hands the value on unchanged, so a cyclic value reaches the
 * canonical codec, which refuses it at that depth.
 */
const numberPolicy = (numbers: OpaqueNumbers) => {
    const refuseText =
        "Declare the attribute with `number` or `decimal`, or opt in with `opaque('lossy')`."

    const into = (value: unknown, enclosing: number): Result<unknown> => {
        if (typeof value === 'number') {
            if (!Number.isFinite(value)) {
                return new CodecError(`DynamoDB has no number for ${value}`)
            }
            if (numbers === 'refuse') {
                return unrecoverable(
                    'a number',
                    `Reading it back is undecidable without a schema: as a \`number\` it rounds, and as a \`string\` it re-encodes as \`S\`, changing the attribute's stored type. ${refuseText}`,
                )
            }
            /**
             * **Writing an `N` means writing a numeral.** `Number.isFinite` is not that test: the
             * `Carries('N')` of the attribute domain is `Numerals`, bounded by 38 significant digits and magnitude
             * `1e-130 … 9.9…e125`, and `5e-324` is a finite double outside it. The digits that
             * reach the store are the normal form of `DynamoNumber`, which is the form the store
             * returns: `1e21` is stored `1000000000000000000000`.
             */
            return DynamoNumber.fromNumber(value)
        }
        if (typeof value === 'bigint') {
            return unrecoverable(
                'a bigint',
                'It shares `N` with `number` and decodes as one, so `1n` would come back as `1`. Use `decimal` and pass `value.toString()`.',
            )
        }
        // the canonical codec writes a `DynamoNumber`, and a policy holds a JS number or none
        if (value instanceof DynamoNumber) {
            return unrecoverable(
                'an instance of DynamoNumber',
                'A numeric policy of `opaque` holds a JS number and never a `DynamoNumber`. Declare the attribute with `dynamoNumber`, or hand over a JS number.',
            )
        }
        if (Array.isArray(value)) {
            return tooDeeplyNested(enclosing)
                ? value
                : every(value, (x) => into(x, enclosing + 1))
        }
        if (value instanceof Set) {
            const members = [...value]
            return members.length === 0 ||
                members.every((x) => typeof x === 'string') ||
                members.every((x) => x instanceof Uint8Array)
                ? value
                : unrecoverable(
                      'a set of numbers',
                      'NS decodes as strings, because its members are decimal strings. Use a set of strings, or `array(number)` if the order does not matter to you.',
                  )
        }
        const record = asRecord(value)
        if (record) {
            return tooDeeplyNested(enclosing)
                ? value
                : everyEntry(record, (v) =>
                      v === undefined ? v : into(v, enclosing + 1),
                  )
        }
        return value
    }

    const outOf = (read: unknown): Result<unknown> =>
        mapNumberLeaves(
            read,
            (stored) => {
                if (numbers === 'refuse') {
                    return unrecoverable(
                        `the stored number '${stored.digits}'`,
                        refuseText,
                    )
                }
                /**
                 * The second gate is not redundant: `Number('9.9…E+125')` rounds *up* past the
                 * maximum, so a numeral the store holds can read back as a value nothing here can
                 * write, which is **(C)** failing.
                 */
                const number = Number(stored.digits)
                return isNumeral(String(number))
                    ? number
                    : new CodecError(
                          `'${stored.digits}' reads back as ${number}, which is outside what DynamoDB stores, so it cannot be written again`,
                      )
            },
            /**
             * **A member this policy cannot write is a member it cannot read.** A numeric `Set` is
             * refused on the way in, so an `NS` has no write path, and reading one would re-encode
             * as `SS`. That is **(MP)** failing, and `Calculus.Alg.Lawful.no_read_without_write` proves
             * the general form.
             */
            (members) =>
                [...members].some((x) => x instanceof DynamoNumber)
                    ? unrecoverable(
                          'a stored set of numbers',
                          "`NS` has no counterpart this codec can write — a set of numbers is refused on the way in, because nothing without a schema says which of its members a JS number holds faithfully. Reading it would mean re-encoding it as `SS` and changing the attribute's stored type. Declare the attribute with `set(number)` or `set(decimal)`.",
                      )
                    : members,
        )

    return {
        f: (value: unknown) => into(value, 0),
        g: (read: unknown) => outOf(read),
    }
}

const canonicalOpaque: Term = { kind: 'opaq' }

/**
 * **The held side of `opaque('refuse')`**: every slot but `number`, as a union of the terms that
 * write one slot each. `'refuse'` takes no JS number, so a union reads its write side as before
 * it was a `held`. The term is a write occupancy only: `f` checks the held side itself.
 */
const everyButNumber: Term = {
    kind: 'union',
    options: [
        baseOf('string'),
        baseOf('boolean'),
        baseOf('binary'),
        baseOf('null'),
        { kind: 'set', elem: baseOf('string') },
        { kind: 'set', elem: baseOf('number') },
        { kind: 'set', elem: baseOf('binary') },
        { kind: 'list', pre: [], spread: canonicalOpaque, suf: [] },
        { kind: 'object', body: { fields: {}, rest: canonicalOpaque } },
    ],
}

const policyTerm = (numbers: OpaqueNumbers): TermNode<'held'> => {
    const { f, g } = numberPolicy(numbers)
    return {
        kind: 'held',
        inner: canonicalOpaque,
        outer: numbers === 'lossy' ? canonicalOpaque : everyButNumber,
        f,
        g,
        via: numbers === 'lossy' ? 'opaqueLossy' : 'opaqueRefuse',
    }
}

/**
 * The terms of `opaque`: the canonical one, and a `held` for each numeric policy.
 *
 * One object per term, so the codec cache and the identity of `def` hold across calls.
 */
export const canonicalOpaqueTerm: Term = canonicalOpaque
export const lossyOpaqueTerm: TermNode<'held'> =
    /* @__PURE__ */ policyTerm('lossy')
export const refuseOpaqueTerm: TermNode<'held'> =
    /* @__PURE__ */ policyTerm('refuse')
export const opaqueTerms: {
    readonly canonical: Term
    readonly lossy: Term
    readonly refuse: Term
} = {
    canonical: canonicalOpaqueTerm,
    lossy: lossyOpaqueTerm,
    refuse: refuseOpaqueTerm,
}

/**
 * `occV`'s answer, coarsened to the alphabet a **value** can be classified into.
 *
 * `occV` reads a term and answers a {@link SetSlot}, which splits the three wire set families because
 * a term carries its base. A value does not: `shapeOf` sees a `Set` and answers `'set'`, since
 * telling `strSet` from `numSet` means inspecting the elements and **an empty `Set` belongs to no
 * family at all**. So the two alphabets stay two, and this is the one-way map between them — from
 * the term's to the value's, which is the only direction that is total.
 *
 * **`occV` is the one reader of the term.** For `opaque` it gives the model's closed form, every
 * constructor at `lossy` and every one but the numeric at `refuse`, so a lone `opaque` that refuses
 * numbers is filtered out on a number instead of attempted and failed.
 */
export const valueKinds = (t: Term): readonly Shape[] => {
    const slots = occV(t)
    const out: Shape[] = []
    for (const slot of slots) {
        const shape: Shape =
            slot === 'strSet' || slot === 'numSet' || slot === 'binSet'
                ? 'set'
                : slot
        if (!out.includes(shape)) out.push(shape)
    }
    return out
}

/**
 * **Admission is "encode succeeds"**, and that is the law rather than a shortcut.
 *
 * `accepts(c, v)` is `!failed(c.encode(v))`. A value outside the type of the codec gives a refusal, never a throw. The reader this replaces
 * existed only because encoding did not validate — a codec's input is typed, so `string.encode(5)`
 * once wrote `{ S: 5 }`. Every row validates now, so
 * the description and the thing described are one question and asking it is the only honest form.
 *
 * **One cast, at the one place it belongs.** A codec's `encode` is typed to its own held set and
 * this takes an `unknown`, which is precisely a value arriving from outside that type — the
 * question being whether it belongs. Each caller shares this cast rather than writing it again.
 *
 * Asking terminates: an option's `encode` is one level below the union's. The direction that would
 * not is an `encode` that consults admission, which is why `opaque` and `custom` always asked their
 * pair instead of describing it.
 */
export const accepts = (codec: AnyCodec, value: unknown): boolean =>
    !failed(encodeAny(codec, value))

/** Whether a pair writes a value at a level, as {@link accepts} reads it. */
const writesAt = (pair: Pair, value: unknown, enclosing: number): boolean =>
    !failed(writeAny(pair, value, enclosing))

/** …and the read side, which the deleted reader asked of the definition and this asks of the pair. */
export const readsBack = (
    codec: AnyCodec,
    attribute: AttributeValue,
): boolean => !failed(codec.decode(attribute))

/**
 * A term's kind, as the **constructor the caller wrote**.
 *
 * A refusal names the option to remove, so it has to use the caller's vocabulary rather than the
 * model's. One kind differs: `Term.opaq` is written `opaque(...)`. Everything else is spelled the
 * same on both sides.
 *
 * Reached by `union`'s refusal, which is the one message that names an option by its kind. A
 * numeric policy of `opaque` is a `held`, and the caller wrote `opaque`, so it takes the same name.
 * The `opaq` row became reachable when the guard stopped exempting an `opaque` option: the message
 * read "opaq and string both take the same kind of value", naming something no caller had typed.
 *
 * **An adapter names the value it takes, not the combinator.** `number` and `decimal` are
 * `held` over one carrier, so the kind alone answered "held", which names nothing the caller
 * wrote. The held side is the slot the caller's value lands in, so it is the kind of value
 * the option takes, and a refusal that lists the options is asking exactly that. An adapter
 * whose held side is `opaque` keeps the combinator's name, which is all this can honestly
 * say about one.
 *
 * **A literal option names its alternatives.** Two options at one form differ only in their
 * literals, so a refusal that names the form alone names both options with one word.
 */
const namedKind = (t: Term): string => {
    const pinned = literalAlternatives(t)
    return t.kind === 'opaq' || (t.kind === 'held' && isOpaqueSugar(t.via))
        ? 'opaque'
        : t.kind === 'held' && t.via === 'native'
          ? 'native'
          : pinned !== undefined
            ? namedLiterals(literalForm(pinned.base, undefined), pinned)
            : t.kind !== 'held' || t.outer.kind === 'opaq'
              ? kindName(t)
              : namedAdapter(t)
}

/** A literal form with its alternatives, as the caller writes the call. */
const namedLiterals = (form: string, alts: Alternatives): string =>
    `${form}(${alts.ls.map(namedLiteral).join(', ')})`

/**
 * An adapter over a ground base, named by its form and the literals that the caller wrote.
 * The held side holds the caller's literals where the held side pins them: `decimal('1', '2.5')`
 * stores numerals and holds the texts. Otherwise the stored literals are the caller's. An adapter
 * over no ground base names the kinds of its held side. @see {@link namedKind}
 */
const namedAdapter = (t: TermNode<'held'>): string => {
    const { inner, outer } = t
    const stored = literalAlternatives(inner)
    const base = heldBase(inner) ?? stored?.base
    if (base === undefined) return occV(outer).join(' | ')
    const written = literalAlternatives(outer) ?? stored
    const form = literalForm(base, t)
    return written === undefined ? form : namedLiterals(form, written)
}

/** The ground base a declared adapter carries, where it carries one. @see {@link namedKind} */
const heldBase = (t: Term): LiteralBase | undefined =>
    t.kind === 'prim'
        ? t.base === 'null'
            ? undefined
            : t.base
        : t.kind === 'refine' || t.kind === 'legacy'
          ? heldBase(t.inner)
          : undefined

/**
 * Everything about an option but `item`, from the **term**. `optionOf` in `sums.ts` adds `item`, which is a
 * function of the term too.
 *
 * `denote`'s `union` row builds its options from the definition and asks {@link altSem} for the
 * attribute pair, and that pair reads `codec`, `member` and `carries` — it never reads
 * `item`. So the resolution is a function of the terms, and this is it.
 *
 * **The names come from the fields, not from a `spec`.** A `spec` is a caller's argument and a
 * `Field`'s `mark` is what that argument became, so the names that a message marks optional are
 * read from the term here. The names select no option: every option is attempted. An object
 * option has the member `M` and the kind `map`, which the filters read.
 *
 * The term decides, and every codec has one, so the former that built a codec classifies no
 * option.
 */
export const optionOfTerm = (def: Term): Option<never> => {
    // a slice, a meet or an opening builds a term whose options no former built, so this is where
    // the judgment of such an option runs
    judged(def)
    return optionFrom(def, codecAtLevel(def, 0), pairOf(def))
}

/** **The union of objects is an object option too**: the term, the codec and the pair give the option. */
const isObjectUnion = (def: Term): def is TermNode<'union'> =>
    def.kind === 'union' &&
    def.options.length > 0 &&
    def.options.every((o) => o.kind === 'object')

/**
 * How a message names an option, from the term. A union of objects is named by its members' names
 * taken together: a name that every member always writes is required, and any other name is
 * optional.
 */
export const describeOf = (def: Term): string => {
    if (isObjectUnion(def)) {
        const bodies = def.options.map(
            // `every` carries no guard, so `o` stays a `Term` (TS2339 on `body`). A predicate that narrows `def.options` fails the same way,
            // because the narrowed `def` holds the intersection of two array types, which maps with the element type of the first.
            (o) => (o as TermNode<'object'>).body,
        )
        const names = new Set<string>()
        for (const body of bodies) {
            for (const name in body.fields) names.add(name)
        }
        const requires = [...names].filter((name) =>
            bodies.every((body) => {
                const field = own(body.fields, name)
                return !!field && alwaysWritten(field)
            }),
        )
        return `${namedKind(def)} { ${[...names]
            .map((name) => (requires.includes(name) ? name : `${name}?`))
            .join(', ')} }`
    }
    if (def.kind !== 'object') return namedKind(def)
    // an open block holds every undeclared name, and `...` names it
    return `{ ${[
        ...Object.entries(def.body.fields).map(([name, field]) =>
            alwaysWritten(field) ? name : `${name}?`,
        ),
        ...(def.body.rest === undefined ? [] : ['...']),
    ].join(', ')} }`
}

/**
 * The option of a term whose codec and pair the caller holds. A constructor passes the codec that
 * it was given and the pair that the codec carries, so the option reads no `denote`.
 * **A union of objects is an object option too**, and the names select nothing.
 */
export const optionFrom = (
    def: Term,
    codec: AnyCodec,
    pair: Pair,
): Option<never> => {
    const objectLike = def.kind === 'object' || isObjectUnion(def)
    return {
        codec,
        pair,
        admits:
            !objectLike &&
            def.kind === 'prim' &&
            def.v !== undefined &&
            (def.base === 'string' || def.base === 'boolean')
                ? (value) => value === def.v
                : (value) => accepts(codec, value),
        member: objectLike ? 'M' : readMember(def),
        carries: objectLike ? ['map'] : valueKinds(def),
        item: undefined,
        describe: describeOf(def),
    }
}
