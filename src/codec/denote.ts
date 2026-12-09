/**
 * The pair of each term: one pair for each constructor, and one memo that keeps one pair per term.
 *
 * The constructor files and `capabilities.ts` take their pair from here. Nothing here reaches back
 * for a value in one of them. A value that did would close the import direction into a cycle, which
 * is why `value.ts` exists. A type that these signatures name lives here or in a lower file.
 *
 * An object term builds its body pair once, so `item.encode === codec.encode`. The memo keys on the
 * frozen term, because the freeze keeps the key stable.
 */

import type { AttributeName, AttributeValue } from './attribute'
import {
    carrying,
    DynamoNumber,
    isNumeral,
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
    type RecursionRefusal,
    RecursionRefused,
    recursionRefusal,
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
    carriedBy,
    describeShape,
    expect,
    faultOfSet,
    fillRead,
    namedLiteral,
    namesOf,
    notAnAttribute,
    own,
    rendered,
    sameLiteral,
    shapeOf,
    thrownReason,
} from './value'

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
 * A literal carries one value, so several alternatives form a union of singletons.
 *
 * The builder stays a builder. A hand-written union of twenty-six literals cost the type checker
 * 26.8 times this form.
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

/** The check narrows `value` to its base, so no cast is needed. */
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
 * The one cast from `unknown` to the predicate input type. The type cannot prove that the value
 * belongs to that type, because that is the question.
 */
const satisfies = (q: Refinement, value: unknown): boolean =>
    q.is(value as never)

export const holds =
    (q: Refinement): ((value: unknown) => boolean) =>
    (value) =>
        satisfies(q, value)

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

type Tag = {
    readonly name: string
    readonly literal: Alternatives['ls'][number]
    readonly pin: StoredPin
}

const manyTags = (name: string, tags: readonly unknown[]): CodecError =>
    new CodecError(
        `'${name}' names ${tags.length} values at one option (${tags.join(', ')}), and a variant answers to exactly one tag — split it into one option per value`,
    )

/** A union of adapters over literals pins nothing, so no tag reads it. */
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
        // a union of same-base literals names one tag per option. The arity refusal below answers it.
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
 * A member's assignment: one tag per key, read off the member's body. Only a `req` field is a tag.
 * A discriminator that fills an absent tag with a default would key a member on a value no item carries.
 */
export const assignmentOf = (
    ks: readonly string[],
    body: Body,
): Result<Readonly<Record<string, string>>> => {
    const tags = tagsOf(ks, body)
    return failed(tags) ? tags : textsOf(tags)
}

const textsOf = (tags: readonly Tag[]): Record<string, string> => {
    const out: Record<string, string> = {}
    for (const { name, literal } of tags) setOwn(out, name, String(literal))
    return out
}

/** Walks the keys and never renders. A rendering encodes an order, and the term carries no order. */
const sameAssignment = (
    ks: readonly string[],
    a: Readonly<Record<string, string>>,
    b: Readonly<Record<string, string>>,
): boolean => ks.every((name) => a[name] === b[name])

/**
 * The two halves of a term, with neither half's TypeScript type known. A term carries no
 * TypeScript type, so `codecOfTerm` restores the type once, where the constructor knows it.
 */
export type Pair = {
    /**
     * The count of `L` and `M` around the written attribute. A container passes its level plus one
     * to each child. A public `encode` starts at `0`.
     */
    readonly encode: (value: never, enclosing: number) => Result<AttributeValue>
    /** Counts `enclosing` as `encode` does, so a write and a read check the same depth. */
    readonly decode: (
        attribute: AttributeValue,
        enclosing: number,
    ) => Result<unknown>
}

const writeAny = (
    pair: Pair,
    value: unknown,
    enclosing: number,
): Result<AttributeValue> => pair.encode(value as never, enclosing)

/**
 * An option admits a value by attempt. The kind of the value is a filter in front of the attempt,
 * and the names present select nothing. Two options that admit one value form a union, because the
 * order of the attempts is unobservable.
 */
export type Option<Item = unknown> = {
    readonly codec: AnyCodec
    readonly pair: Pair
    readonly member: AttributeName | undefined
    readonly carries: readonly Shape[]
    readonly item: Item | undefined
    /** A literal of base `string` or `boolean` decides by `===`, so no refusal is built. */
    readonly admits: (value: unknown) => boolean
    readonly describe: string
}

/** The numeric policies of `opaque`: what the canonical codec does with a JS `number`. */
export type OpaqueNumbers = 'refuse' | 'lossy'

/** The shape test calls `shapeOf`, the function that `accepts` calls, so the two cannot disagree. */
const groundCodec = (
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
 * A pair between a value shape and a member, with the payload transformed on the way.
 *
 * `set` is not an instance of this pair: its attribute side picks one of three wire sets, not one member.
 */
const carriedCodec = <Payload, Written, Read>(
    holds: (value: unknown) => value is Payload,
    member: AttributeName,
    refuse: (value: unknown) => CodecError,
    into: (payload: Payload, enclosing: number) => Result<Written>,
    outOf: (carried: Read, enclosing: number) => Result<unknown>,
): Pair => ({
    // two casts, one reason: the checker cannot tie `member`, a value, to the payload types. The row
    // ties them: `'L'` with a list, `'M'` with a map.
    //
    // The nesting bound is asked before `into` runs, so a deep value is a refusal and not a crash.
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
 * The body writes a bare map, not an `M`, so `item` can expose it without a map. The member wrapper
 * is added by the caller.
 *
 * **A field's mark is read here and nowhere else.** No other place asks what `optional` means.
 *
 * The copy flag of a fill value is set once, here, because copying is a runtime fact, not a term fact.
 */
export const bodySem = (
    { fields: of, rest }: Body,
    pairFor: (t: Term) => Pair,
): ItemPair => {
    const declared: {
        readonly name: string
        readonly pair: Pair
        readonly field: Field
        readonly fill: () => unknown
    }[] = []
    for (const name in of) {
        const field = of[name]
        if (field === undefined) continue
        declared.push({
            name,
            pair: pairFor(field.def),
            field,
            fill: field.mark === 'fill' ? fillRead(field.v) : () => undefined,
        })
    }
    const restPair = rest && pairFor(rest)
    return {
        encode: (held, enclosing = 0, partial = false) => {
            const out: Record<string, AttributeValue> = {}
            for (const { name, pair: attribute, field } of declared) {
                const value = own(held, name)
                if (value === undefined) {
                    // a partial write names only the keys it holds, so no key is required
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
                // a closed body refuses an undeclared name on both sides. A write that dropped the
                // name would read back a different value, and a union tells closed options apart by this refusal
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
         * A row written before a field existed decodes without an `optional` field, and round-trips.
         * A required field refuses the row. A `fill` field decodes to its default, so `encode ∘ decode`
         * is not identity on a row that lacks it.
         */
        decode: (item, enclosing = 0) => {
            const out: Record<string, unknown> = {}
            for (const {
                name,
                pair: attributeCodec,
                field,
                fill,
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
                            setOwn(out, name, fill())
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
                // decode reads the empty name as any name, because DynamoDB stores none. A name that holds `undefined` is absent, as the write reads it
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

/** The adapter is caller code, so a throw refuses the value. The compiled read calls the same guard. */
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

/** The read of one `held` node after its inner read, as `heldThrough` reads it. */
export const readThrough = (
    decode: (held: never) => unknown,
): ((value: never) => Result<unknown>) => guarded(decode, 'reading')

/**
 * A pair reached through an adapter. The adapter changes what the value is held as, and leaves
 * what it is stored as alone.
 *
 * **A throw is a refusal like any other.** The two functions are caller code, so either may throw.
 * The guard turns that throw into a value.
 */
const heldThrough = (
    inner: Pair,
    adapt: {
        readonly encode: (value: never) => unknown
        readonly decode: (held: never) => unknown
    },
): Pair => {
    const into = guarded(adapt.encode, 'writing')
    const outOf = guarded(adapt.decode, 'reading')
    return {
        encode: (value, enclosing) =>
            andThen(into(value), (held) => writeAny(inner, held, enclosing)),
        decode: (attribute, enclosing) => {
            // `Result<unknown>` is `unknown`, so the type does not show the failure. The test is made here.
            const read = inner.decode(attribute, enclosing)
            return failed(read) ? read : outOf(read as never)
        },
    }
}

/** The predicate is caller code, so a throw is a refusal of the value. */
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
 * A pair narrowed by a predicate on values. Both halves gate on the same predicate.
 *
 * The read side asks after the base has read, because the predicate tests the value that a read
 * produces. No attribute set bounds that value, so the gate cannot move in front of the base row.
 *
 * **The predicate runs on the write too.** A brand whose predicate a write skips is a brand that a cast can forge.
 */
const restrict = (
    base: Pair,
    holds: (value: unknown) => boolean,
    refuse: (value: unknown) => CodecError,
): Pair => ({
    // the base writes first, so the predicate sees only a value of the base type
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
 * The literals that the guard of an option pins, by key path, as stored keys. An attribute with
 * another literal at a pinned path lies outside the option. Binary has no stored key, so a binary
 * pin gives no index and the union attempts.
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

type Pins = ReadonlyMap<
    string,
    {
        readonly path: readonly (string | number)[]
        readonly ls: readonly string[]
    }
>

type Entry = { readonly option: Option; readonly pins: Pins }

/**
 * A decision tree over the stored literals. A split reads one key path, and each stored literal at
 * the path leads to the options that pin it. A leaf holds one option. A branch that no path splits
 * has no child, so the lookup returns no option there and the union attempts.
 */
type LiteralTree =
    | { readonly kind: 'leaf'; readonly option: Option }
    | {
          readonly kind: 'split'
          readonly path: readonly (string | number)[]
          readonly children: ReadonlyMap<string, LiteralTree>
      }

/**
 * The tree of the options that hold entries. A path splits when every stored literal leads to fewer
 * options than the entries hold, so each recursion narrows the set. A path that one literal leads to
 * every entry does not split. No path splits gives no tree.
 */
const literalTree = (entries: readonly Entry[]): LiteralTree | undefined => {
    const [first, ...rest] = entries
    if (first === undefined) return undefined
    if (rest.length === 0) return { kind: 'leaf', option: first.option }
    for (const [id, pin] of first.pins) {
        const holds = entries.filter((entry) => entry.pins.has(id))
        if (holds.length !== entries.length) continue
        const literals = new Set(
            holds.flatMap((entry) => entry.pins.get(id)?.ls ?? []),
        )
        const children = new Map<string, LiteralTree>()
        let splits = true
        for (const literal of literals) {
            const group = holds.filter((entry) =>
                entry.pins.get(id)?.ls.includes(literal),
            )
            if (group.length === entries.length) {
                splits = false
                break
            }
            const child = literalTree(group)
            if (child !== undefined) children.set(literal, child)
        }
        if (splits) return { kind: 'split', path: pin.path, children }
    }
    return undefined
}

/**
 * The tree over the options of a union. Each option pins its literals by key path, and an option
 * that pins nothing at a path is not in the tree of that path.
 */
const literalTreeOf = (all: readonly Option[]): LiteralTree | undefined => {
    if (all.length < 2) return undefined
    return literalTree(
        all.map((option) => ({ option, pins: pinsOf(option.codec.def) })),
    )
}

/** The option that the stored literals name, or none where the tree holds no branch for them. */
const lookupIn = (
    node: LiteralTree | undefined,
    attribute: AttributeValue,
): Option | undefined => {
    if (node === undefined) return undefined
    if (node.kind === 'leaf') return node.option
    const literal = storedKeyAt(attribute, node.path)
    if (literal === undefined) return undefined
    return lookupIn(node.children.get(literal), attribute)
}

/**
 * The index of the option that the read of a union tries first: the option that the stored literals
 * name, or else the first option whose member is the member of the attribute. Where that option reads
 * the attribute, the read of the union answers that read.
 */
export const firstOption = (
    options: readonly Term[],
): ((attribute: AttributeValue) => number) => {
    const all = options.map(optionOfTerm)
    const tree = literalTreeOf(all)
    return (attribute) => {
        const hit = lookupIn(tree, attribute)
        if (hit !== undefined) return all.findIndex((option) => option === hit)
        const member = memberOf(attribute)
        return all.findIndex(
            (option) =>
                option.member === undefined ||
                member === undefined ||
                option.member === member,
        )
    }
}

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
 * The names of the attributes say which option was expected. A value that is not a record has no names.
 */
const naming = (label: string, names: ReadonlySet<string> | undefined) =>
    names
        ? `${label} with attributes ${[...names].map((x) => `'${x}'`).join(', ') || '(none)'}`
        : label

const unmatchedAmong = (what: string, listed: string) =>
    new CodecError(`no option admits ${what}; options are ${listed}`)

/**
 * Which option an input is for, and the pair that follows.
 *
 * Two views need the same answer: the attribute pair, and the item pair of an all-object union. A sum
 * resolved by two copies of one rule would drift apart, so the resolution is the return value, and the pair is one use of it.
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
    const listed = () => all.map((option) => option.describe).join(' | ')

    const unmatched = (what: string) => unmatchedAmong(what, listed())

    /**
     * The option this is for, or why no option is.
     *
     * The kind filter comes first, and an option that reads only `S` cannot read an `N`. If one option
     * survives, its failure is the answer, reported as itself. If several survive, the first that
     * succeeds answers, because the options of every union this library builds are compatible.
     *
     * **This is the read side.** The write side decides instead, with onlyAdmitting. Nothing
     * decides a stored attribute, so this side attempts.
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
     * Every option is admitted by accepts, an object option included. The names present select
     * nothing, because a name set that fits two options can hold a value that only one of them encodes.
     */
    const admitOption = (option: Option, value: unknown) => option.admits(value)

    /**
     * The write side decides instead of attempting. The first option that admits the value writes it,
     * and compatibility makes every admitting option write one attribute. A `held` option whose adapter
     * throws on a value it does not own is filtered out here, and does not propagate.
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

    /** Which options a value could be for, by kind. The names present select nothing. */
    const forValue = (shape: Shape | undefined) => (option: Option) =>
        !shape || option.carries.includes(shape)

    type T = unknown

    /**
     * The option that the stored literals name. The index is built on the first read, because the
     * write side never reads it. A `dispatch` of `false` attempts only, and dispatch.spec.ts compares the lookup with that attempt.
     */
    let index: LiteralTree | undefined | null = null
    const named = (attribute: AttributeValue): Option | undefined => {
        if (!dispatch) return undefined
        if (index === null) index = literalTreeOf(all)
        return lookupIn(index, attribute)
    }

    /**
     * **A lookup first, where the options pin distinct literals.** A failure falls through to the
     * attempt, so the result and the message are the attempt's whatever the lookup found.
     */
    const read = (attribute: AttributeValue, enclosing: number): Result<T> => {
        // `parsed` checks only that the attribute is an object. Nothing else parses it here.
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
 * The assignment chooses the member, by a lookup rather than an attempt.
 *
 * Two members that carry one assignment are refused at construction, so at most one member is reached.
 * Membership is a scan with sameAssignment. A rendered key would put an order on the keys, and a key set has none.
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
        // a key whose tag no member carries is wrong on its own. Where each key matches some member,
        // the combination failed.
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

type Decoded = Readonly<Record<string, unknown>>

type Member<V> = readonly [Readonly<Record<string, string>>, V, Decoded]

/**
 * The scope `adapter` writes only a name that holds an adapter in the member. The scope `member`
 * writes the whole patch. `undefined` means that the member holds no adapter at the name.
 */
type Written<V> = (
    member: V,
    patch: Readonly<Record<string, unknown>>,
    scope: 'member' | 'adapter',
) => unknown | undefined

/**
 * The stored text of a tag. The first member that writes the value decides the text. A value that no
 * member writes keeps its own text, and the pick names it. A number spells its text through the
 * carrier: `String(1e21)` is '1e+21', and the store holds '1000000000000000000000'.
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
 * The value that a member's tag decodes to at each key. The caller value is `g` of the stored literal,
 * because a `held` pair must cancel. A refusal or a throw of the adapter refuses the construction.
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
 * The members of a dissection, as a set of assignments. Two members with one assignment would leave
 * the lookup unable to say which member an item reaches, so the refusal is at construction.
 *
 * The write of the value that a member decodes must give the text of that member, so no order of the
 * members decides the text. A term that was not built through `discriminatedUnion` meets the same rule.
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
    // the law that `held` owes: `decode` then `encode` is the identity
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

/** The top-level map belongs to the view. A codec writes the attributes of that codec. */
export type ItemPair = {
    readonly encode: (
        held: Record<string, unknown>,
        enclosing?: number,
        partial?: boolean,
    ) => Result<Record<string, AttributeValue>>
    readonly decode: (
        item: Readonly<Record<string, AttributeValue>>,
        enclosing?: number,
    ) => Result<Record<string, unknown>>
}

const itemPairs = new WeakMap<TermNode<'object'>, ItemPair>()

export const itemSem = (def: TermNode<'object'>): ItemPair => {
    const built = itemPairs.get(def)
    if (built) return built
    const made = bodySem(def.body, pairOf)
    itemPairs.set(Object.freeze(def), made)
    return made
}

// objects.ts builds the body pair from its fields. Seeding it keeps `item.encode === codec.encode`.
export const seedItemPair = (def: TermNode<'object'>, pair: ItemPair): void => {
    itemPairs.set(Object.freeze(def), pair)
}

export const groundOf = (
    kind: 'string' | 'boolean' | 'binary' | 'number',
): Pair => {
    switch (kind) {
        /**
         * The carrier is `DynamoNumber`, which proves the numeral gate at construction and is already
         * in the spelling the store returns. So this row asks the kind and nothing else.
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

const literalPair = (def: Literal): Pair => {
    const allowed: readonly LiteralValue[] = [def.v]
    // JS has two objects for one binary value. The member returns the declared one, so `===` holds.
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
 * A membership test on the ground pair of one base. The general union shares the refusal text of
 * `naming` and `unmatchedAmong`, so both routes give one text.
 */
const literalsPair = (options: readonly [Literal, ...Literal[]]): Pair => {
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
            // memberOf reads the member name only. The ground decode parses the payload.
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

export const listPair = (
    pre: readonly Pair[],
    spread: Pair | undefined,
    suf: readonly Pair[],
): Pair => {
    const declared = pre.length + suf.length
    const shape =
        declared === 0 && spread ? 'array' : suf.length === 0 ? 'tuple' : 'list'
    const aligned = (
        length: number,
        say: (arity: number) => string,
    ): CodecError | undefined =>
        (spread ? length < declared : length !== declared)
            ? new CodecError(`${say(declared)}, found ${length}`)
            : undefined
    const atLeast = spread ? 'at least ' : ''
    // The suffix aligns from the right, so the codec at an index depends on the length. `aligned`
    // refuses each length below `declared`, so prefix and suffix do not overlap. The checker adds `undefined` to an index read (TS2322).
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

/** The wire set follows from the member of the element. `judge` refuses any other member. */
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
    // `member` is the member the term states, so the read exists. The checker types the read as the whole `Result` (TS2322).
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
                    // a `Set` holds each value one time, so two members that read to one value would merge.
                    // A `legacy` element takes the merge as its migration. Any other element refuses it.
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

/** `item` is the one place that writes no map. */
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
 * What a term means, as one function on the definition. Every constructor's pair comes from here.
 *
 * A row reaches a child pair through `pairOf`, which answers a pair that was already built. A child
 * position is a `Term`, so a row cannot read `def.elem.encode`: the checker refuses it.
 *
 * There is no `default`. A new `Term` kind without a row fails the build, because the switch is
 * exhaustive. A thrown default would move that failure to runtime.
 */
export const denote = (def: Term): Pair => {
    switch (def.kind) {
        /**
         * The arity test comes before the positions, because a list of the wrong length has no
         * entrywise reading. `Array.isArray` is asked before the length, because a `Uint8Array` has
         * the right length and is not a list. The element codecs are handed over, not closed over,
         * so no closure is built per call.
         */
        case 'list':
            return listPair(
                def.pre.map(pairOf),
                def.spread && pairOf(def.spread),
                def.suf.map(pairOf),
            )
        /**
         * `wireSet` refuses an empty set on encode, and `setFaultError` refuses it on decode. DynamoDB
         * never stores an empty `SS`, so decoding one would return a value that `encode` refuses.
         * `instanceof Set` is asked first, because a string spreads into its characters.
         */
        case 'set': {
            // a term that no constructor built has children that no constructor judged, so this
            // row is where the judgment of such an element runs
            judged(def.elem)
            return setPair(def.elem, codecAtLevel(def.elem, 0))
        }
        case 'object':
            return objectPair(itemSem(def))
        /** The adapter is data that the term carries. */
        case 'held':
            return heldPair(pairOf(def.inner), def)
        /** The predicate `q` is data that the term carries. */
        case 'refine':
            return refinePair(pairOf(def.inner), def.q)
        /**
         * The current read is tried first and alone, so a current row allocates nothing. No attribute
         * observes the order of the two reads once `judgeLegacy` admits the declaration.
         *
         * The check that the read map's range lies in the older domain runs here, and nowhere
         * earlier. `older` is a function, so its result is known only once it answers.
         */
        case 'legacy':
            return legacyPair(pairOf(def.inner), pairOf(def.from), def.r)
        /**
         * Read on use, because `ref` builds before a scope binds the name. The row recurses on the
         * value, not the term, so the recursion terminates: a value is finite.
         */
        case 'ref':
            return {
                encode: (value, enclosing) =>
                    pairOf(usedTargetOf(def)).encode(value, enclosing),
                decode: (attribute, enclosing) =>
                    pairOf(usedTargetOf(def)).decode(attribute, enclosing),
            }
        /**
         * The first option that admits the value answers. The write side decides, and the read side
         * attempts, because no decision exists for a stored attribute. Separation on one side alone
         * does not separate the pair.
         */
        case 'union':
            return altSem(def.options.map(optionOfTerm)).pair
        case 'never':
            return neverPair
        /**
         * Total: each number is a `DynamoNumber`. The two numeric policies wrap this row in `held`.
         * The row owes no premise.
         */
        case 'opaq':
            return opaquePair
        case 'prim': {
            /**
             * Going through the base keeps the read gate of `N` in one place. A `Number` reads `''`
             * and `0x10`, which DynamoDB never returns.
             */
            if (def.v !== undefined) return literalPair(def)
            /**
             * `NULL` is not a groundCodec: its payload is the constant `true`, which no value
             * supplies. `encode` checks, because the admissible set is one value that this library owns.
             */
            if (def.base === 'null') return nullPair
            return groundOf(def.base)
        }
    }
}

type Declared = { readonly def: Term } | Field

/**
 * The one refusal of a value that is no codec. Every builder reads a child through this function or
 * through `termOf`.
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

/** Refuses a field where a term is wanted. The type refuses it too, so this is the runtime half. */
export const termOf = (declared: Declared): Term => {
    // the parameter is a declaration, not a codec, so the refusal below stays reachable
    const def = defOf(declared)
    if (def.kind === 'field') {
        throw new CodecError(
            `\`${def.mark}\` marks a *field* — whether a name may be absent — and this position takes a term. The type says so too; this call reached here past a cast`,
        )
    }
    return def
}

/**
 * Refuses a recursion with no container on its path, or with an adapter on its path. `entry` names
 * the scope entry that the term defines.
 */
export const guard = (
    t: Term,
    entry?: string,
): RecursionRefused | undefined => {
    const cause = recursionRefusal(t)
    if (cause === undefined) return undefined
    return new RecursionRefused(
        t,
        cause,
        guardReason(
            entry === undefined
                ? `this \`${t.kind}\` term`
                : `[scope] '${entry}'`,
            cause,
        ),
    )
}

const guardReason = (subject: string, cause: RecursionRefusal): string =>
    cause === 'wall'
        ? `${subject} reaches a recursion with an adapter (\`held\` or \`legacy\`) on its path. Caller code makes the input of the inner term at any depth, so the model's guard refuses the recursion. Put no adapter on the path of a recursion`
        : `${subject} reaches a recursion with no list or object on its path. The model's guard refuses a recursion that reads the input of its own entry. Put the recursion below a list or an object`

/**
 * A declared position that nothing fills makes the list unconstructible. The spread is not a slot:
 * a value of exactly the declared length omits every spread position.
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
 * A `legacy` element is accepted where its current term and its older term read one member. An
 * element that reaches a `legacy` through an adapter is refused. No check shows that such an adapter
 * keeps a merge lawful.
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
 * The row always writes a name at `never`, so the object holds no value. `optional` makes the name a non-slot.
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
 * Each two options must be compatible. The test runs where no option reaches an unbound `ref`, or
 * on the closed copy that a scope judges.
 */
export const judgeUnion = (t: TermNode<'union'>): CodecError | undefined => {
    if (unboundRefs(t.options).size > 0) return undefined
    for (const [at, option] of t.options.entries()) {
        const cause = recursionRefusal(option)
        if (cause !== undefined)
            return new CodecError(
                guardReason(`option ${at + 1} of this union`, cause),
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
 * A `legacy` reads one value at each attribute that both terms read. The older reader runs only
 * where the current term reads nothing, so `decode` never sees a shared attribute. The test runs
 * where the two terms reach no unbound `ref`, or on the closed copy that a scope judges.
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

export const opaquePair: Pair = {
    encode: (value: unknown, enclosing) => encodeUnknown(value, enclosing),
    decode: (attribute, enclosing) => decodeUnknown(attribute, enclosing),
}

export const nullPair: Pair = {
    encode: (value) =>
        value === null
            ? carrying('NULL', true)
            : new CodecError(
                  `${describeShape(value)} is not null, and this codec holds nothing else`,
              ),
    decode: (attribute) => andThen(expect('NULL', attribute), () => null),
}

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

export const heldPair = (inner: Pair, def: TermNode<'held'>): Pair =>
    heldThrough(inner, { encode: def.f, decode: def.g })

export const refinePair = (inner: Pair, q: TermNode<'refine'>['q']): Pair =>
    restrict(inner, holds(q), (value) => refusedBy(q, value))

/** The write side is the current one. A throw of the older reader, which is caller code, refuses the read. */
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
 * A wall reads its argument through caller code at any depth, so no cycle may reach it. The rule
 * passes a wall that reads an unbound `ref`, and the scope judges the closed copy.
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

/** Each container constructor calls this with its own judge. A refusal throws, and the kind's refusal runs before the guard. */
export const judgedBy = (t: Term, own: CodecError | undefined): void => {
    const refusal = own ?? guard(t)
    if (refusal) throw refusal
}

/**
 * The refusal of the first host rule that the node breaks, or nothing. A rule that reads an unbound
 * `ref` passes, and the scope judges the closed copy. `declaring` is false where a scope judges a copy.
 */
export const judge = (t: Term, declaring: boolean): CodecError | undefined => {
    switch (t.kind) {
        case 'list': {
            const refusal = judgeList(t)
            if (refusal) return refusal
            break
        }
        case 'object': {
            const refusal = judgeObject(t)
            if (refusal) return refusal
            break
        }
        case 'set': {
            const refusal = judgeSet(t)
            if (refusal) return refusal
            break
        }
        // a wall over an acyclic entry stays legal, because the emitter prints an acyclic `ref` in place.
        // The scope runs its guard first, so a wall on a cycle keeps the refusal of the guard.
        case 'held': {
            const refusal = judgeWall(t)
            if (refusal) return refusal
            break
        }
        case 'legacy': {
            // term.ts sits below this file, so the node carries its judge
            const refusal =
                judgeWall(t) ?? t.judged(t.inner, t.from, t.r === undefined)
            if (refusal) return refusal
            break
        }
        // judgeUnion refuses first. The guard below then runs on the union too.
        case 'union': {
            const refusal = judgeUnion(t)
            if (refusal) return refusal
            break
        }
        // an unbound `ref` closes no cycle, so the scope that binds the name runs the walk
        case 'ref':
            return undefined
        case 'prim':
        case 'refine':
        case 'opaq':
        case 'never':
            break
        // a kind with no row fails the build here
        default:
            return t satisfies never
    }
    // a path with no container reads the input of its own entry, and encode overflows the stack. A
    // path with an adapter lets caller code make the input at any depth. A scope guards each entry
    // of its closed copy first, so the judgment of a copy skips the guard
    return declaring ? guard(t) : undefined
}

export const judged = (t: Term, declaring = true): void => {
    const refusal = judge(t, declaring)
    if (refusal) throw refusal
}

const pairs = new WeakMap<Term, Pair>()

/** `codecWithPair` fills the slot. A codec without it is not one this library built. */
export const pairOfCodec = (codec: AnyCodec): Pair => {
    // the slot is a symbol, so no published declaration names it. A declaration on `AnyCodec` would need `Pair`, which `layer_order.py` counts.
    const carried = (codec as { readonly [pairSlot]?: Pair })[pairSlot]
    if (carried === undefined) {
        throw new CodecError(
            'a container needs the pair of its element, and this codec carries none: build the element with a constructor of this library',
        )
    }
    return carried
}

// codecOfPair seeds the pair that its caller built, and containers read it through `pairOf`.
export const seedPair = (def: Term, pair: Pair): void => {
    pairs.set(def, pair)
}

// a container writes a child through `pairOf`, so the child count starts at the level of the container
export const pairOf = (def: Term): Pair => {
    const built = pairs.get(def)
    if (built) return built
    const made = denote(Object.freeze(def))
    pairs.set(def, made)
    return made
}

const storedTooDeep = (enclosing: number): CodecError =>
    new CodecError(
        `nesting reaches ${enclosing + 1} levels of list and map, and DynamoDB stores at most ${MAX_DOCUMENT_NESTING} — the store cannot hold this attribute, so the value read would not write back`,
    )

/**
 * The decode refuses at the bound where the encode refuses, so the value read writes back. The walk
 * stops at the bound, so a deep attribute is a refusal and not a stack overflow.
 */
const storedTooDeeply = (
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

/** The codec of a term whose attribute sits inside `enclosing` levels of `L` and `M`. A public codec starts at `0`. */
export const codecAtLevel = <T, A extends AttributeValue>(
    def: Term,
    enclosing: number,
): AttributeCodec<T, A> => codecWithPair(def, pairOf(def), enclosing)

/** A constructor that holds its pair passes it, so no switch over the kinds runs. */
export const codecWithPair = <T, A extends AttributeValue>(
    def: Term,
    pair: Pair,
    enclosing: number,
): AttributeCodec<T, A> => {
    // `arbitrary` and `shrink` live on the term only. Copying them onto the codec would make one fact reachable two ways.
    // a term that reads a name that no scope binds refuses each use
    const atTop: Pick<Pair, 'decode'> & {
        readonly encode: (value: never) => Result<AttributeValue>
    } = {
        encode: (value) => openRefusal(def) ?? pair.encode(value, enclosing),
        decode: (attribute) =>
            openRefusal(def) ?? pair.decode(attribute, enclosing),
    }
    // the erased pair takes `never`, so the cast restores the input type of `codec`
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
 * Encodes a value whose type the stored attribute recovers, and refuses any other value. Each stored
 * attribute has one value here, so `decode ∘ encode` is the identity on accepted values. A JS number
 * is refused, because a float is not the exact number that `N` stores.
 */
const encodeUnknown = (
    value: unknown,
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
        // an empty set takes the `SS` branch, and `wireSet` refuses it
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
 * The stored digits as a `DynamoNumber`. Every numeric read parses an `N` here.
 *
 * The read admits the stored form only. The carrier normalises, so `'1.0'` would read as `1` and
 * write back as `'1'`. The read refuses the numeral instead.
 */
const storedNumber = (carried: string): Result<DynamoNumber> => {
    const read = DynamoNumber.from(carried)
    if (failed(read))
        return new CodecError(
            `'${carried}' is not a numeral, so this attribute was not written by DynamoDB`,
        )
    // the stored form is the normal spelling, so a numeral is stored exactly when it normalises to itself
    return read.digits === carried
        ? read
        : new CodecError(
              `'${carried}' is not in the form the store returns: the store returns '${read.digits}' for this numeral, so the value read would not write back`,
          )
}

/** The members are sorted, so the stored form does not depend on insertion order. */
export const wireSet = (
    family: SetFamily,
    stored: readonly (string | Uint8Array)[],
    texts: { readonly empty: string; readonly repeated: string },
): Result<AttributeValue> => {
    const fault = faultOfSet(family, stored)
    // `family` is a value, so the checker cannot tie it to the payload type. `faultOfSet` checked the members.
    return fault === undefined
        ? carrying(family, [...stored].sort() as never)
        : fault.fault === 'empty'
          ? new CodecError(texts.empty)
          : fault.fault === 'repeated'
            ? new CodecError(texts.repeated)
            : setFaultError(family, fault)
}

/** The text names the family and the position of the member, and no stored value. */
const setFaultError = (family: SetFamily, fault: SetFault): CodecError =>
    new CodecError(
        fault.fault === 'empty'
            ? `DynamoDB has no empty ${family}, so this attribute was not written by it`
            : fault.fault === 'repeated'
              ? `DynamoDB holds no ${family} that repeats a member, so this attribute was not written by it`
              : `member ${fault.at} of this ${family} is not ${family === 'BS' ? 'binary' : 'a string'}, so this attribute was not written by DynamoDB`,
    )

/**
 * The one walker of an untyped read. `read` decides how an `N` reads.
 *
 * DynamoDB has no empty `SS`, `NS` or `BS`, and no set that repeats a member. An attribute that holds
 * one was written by something else, so the read refuses it.
 */
const decodeWith = (
    read: (digits: string) => Result<unknown>,
): ((attribute: AttributeValue, enclosing?: number) => Result<unknown>) => {
    const walk = (
        attribute: AttributeValue,
        enclosing: number,
    ): Result<unknown> => {
        if (asRecord(attribute) === undefined) return notAnAttribute(attribute)
        const member = memberOf(attribute)
        if (member === undefined) {
            return new CodecError('an AttributeValue carrying no member')
        }
        const carried = carriedBy(member, attribute)
        if (failed(carried)) return carried
        const deeper = enclosing + 1
        switch (member) {
            case 'NULL':
                return null
            case 'N':
                return read(carried as string)
            case 'NS':
            case 'SS':
            case 'BS': {
                const members = carried as readonly unknown[]
                const fault = faultOfSet(member, members)
                return fault !== undefined
                    ? setFaultError(member, fault)
                    : member === 'NS'
                      ? andThen(
                            every(members as readonly string[], read),
                            (numbers) => new Set(numbers),
                        )
                      : new Set(members)
            }
            // the two loops are `every` and `everyEntry` written out: a walk of a document calls them
            // at each node, and the call through a closure cost half of the read
            case 'L': {
                if (enclosing >= MAX_DOCUMENT_NESTING) {
                    return storedTooDeep(enclosing)
                }
                const list = carried as readonly AttributeValue[]
                const out = new Array<unknown>(list.length)
                for (let index = 0; index < list.length; index++) {
                    const one = walk(list[index] as AttributeValue, deeper)
                    if (failed(one)) return one.under(index)
                    out[index] = one
                }
                return out
            }
            case 'M': {
                if (enclosing >= MAX_DOCUMENT_NESTING) {
                    return storedTooDeep(enclosing)
                }
                const map = carried as Record<string, AttributeValue>
                const out: Record<string, unknown> = {}
                for (const key in map) {
                    const one = walk(map[key] as AttributeValue, deeper)
                    if (failed(one)) return one.under(key)
                    setOwn(out, key, one)
                }
                return out
            }
            default:
                return carried
        }
    }
    return (attribute, enclosing = 0) => walk(attribute, enclosing)
}

/** `N` and `NS` read exactly, so a read-modify-write keeps the stored type. */
const decodeUnknown = decodeWith(storedNumber)

/** A `Set` goes to `set`, because a policy decides what a numeric set does. */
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
 * A numeric policy of `opaque`: a walk that changes the number leaves and nothing else. `f` walks
 * the caller value to the canonical value, and `g` walks the read value back. Both keep the path labels.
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
             * Writing an `N` means writing a numeral. `Number.isFinite` is not that test: `5e-324` is
             * finite and outside the numerals. The digits are the normal form that the store returns, so `1e21` is stored `1000000000000000000000`.
             */
            return DynamoNumber.fromNumber(value)
        }
        if (typeof value === 'bigint') {
            return unrecoverable(
                'a bigint',
                'It shares `N` with `number` and decodes as one, so `1n` would come back as `1`. Use `decimal` and pass `value.toString()`.',
            )
        }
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
                // the second gate is not redundant: `Number('9.9…E+125')` rounds up past the maximum
                const number = Number(stored.digits)
                return isNumeral(String(number))
                    ? number
                    : new CodecError(
                          `'${stored.digits}' reads back as ${number}, which is outside what DynamoDB stores, so it cannot be written again`,
                      )
            },
            // a numeric set is refused on the way in, so an `NS` has no write path, and reading one would re-encode it as `SS`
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
 * The held side of `opaque('refuse')`: every slot but `number`. The term serves only as the `outer`
 * side of the held adapter, for writes. `f` checks the held side itself.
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

/** One object per term, so the codec cache and the identity of `def` hold across calls. */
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
 * The value alphabet of a term's slots. A value carries no base, and an empty `Set` belongs to no
 * set family, so this one-way map is total.
 *
 * For `opaque`, `occV` gives every constructor at `lossy` and every one but the numeric at `refuse`.
 * A lone `opaque` that refuses numbers is then filtered out on a number, not attempted and failed.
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
 * A run whose refusals the caller discards. Each refusal builds its stack on construction, and that
 * stack is most of the cost of a refused option of a union, so the run builds none. Caller code that
 * the run reaches sees no stack on an error that it builds.
 */
export const quiet = <T>(run: () => T): T => {
    const limit = Error.stackTraceLimit
    Error.stackTraceLimit = 0
    try {
        return run()
    } finally {
        Error.stackTraceLimit = limit
    }
}

/** The answer is a boolean, so no refusal that the run builds is observed. */
const quietly = (run: () => Result<unknown>): boolean => !failed(quiet(run))

/**
 * Admission is "encode succeeds". A value outside the type of the codec gives a refusal, never a throw.
 *
 * `encodeAny` holds the one cast from `unknown` to the codec input type. Each caller shares it.
 *
 * An `encode` must not consult admission, or asking would not terminate.
 */
export const accepts = (codec: AnyCodec, value: unknown): boolean =>
    quietly(() => encodeAny(codec, value))

const writesAt = (pair: Pair, value: unknown, enclosing: number): boolean =>
    quietly(() => writeAny(pair, value, enclosing))

export const readsBack = (
    codec: AnyCodec,
    attribute: AttributeValue,
): boolean => quietly(() => codec.decode(attribute))

/**
 * A term's kind, as the constructor the caller wrote. A numeric policy of `opaque` takes the name `opaque`.
 * `native` names a marshaller family, not one pair of functions.
 *
 * An adapter names the value it takes, because the held side is the slot that the caller value lands in.
 * A literal option names its literals, so two options at one form stay apart.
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

const namedLiterals = (form: string, alts: Alternatives): string =>
    `${form}(${alts.ls.map(namedLiteral).join(', ')})`

/**
 * The held side holds the caller's literals where it pins them: `decimal('1', '2.5')` stores numerals
 * and holds the texts. An adapter over no ground base names the kinds of its held side.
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

const heldBase = (t: Term): LiteralBase | undefined =>
    t.kind === 'prim'
        ? t.base === 'null'
            ? undefined
            : t.base
        : t.kind === 'refine' || t.kind === 'legacy'
          ? heldBase(t.inner)
          : undefined

/**
 * An option from the term. The attribute pair reads `codec`, `member` and `carries`, and never `item`,
 * so the resolution is a function of the term. The names come from the term fields, and select no option.
 */
export const optionOfTerm = (def: Term): Option<never> => {
    // a term that no constructor built has an option that no constructor judged, so the judgment runs here
    judged(def)
    return optionFrom(def, codecAtLevel(def, 0), pairOf(def))
}

const isObjectUnion = (def: Term): def is TermNode<'union'> =>
    def.kind === 'union' &&
    def.options.length > 0 &&
    def.options.every((o) => o.kind === 'object')

const describeOf = (def: Term): string => {
    if (isObjectUnion(def)) {
        const bodies = def.options.map(
            // `every` carries no guard, so `o` stays a `Term` (TS2339 on `body`). A predicate that narrows `def.options` fails the same way.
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
    return `{ ${[
        ...Object.entries(def.body.fields).map(([name, field]) =>
            alwaysWritten(field) ? name : `${name}?`,
        ),
        ...(def.body.rest === undefined ? [] : ['...']),
    ].join(', ')} }`
}

/** A constructor passes the codec it was given and the pair that the codec carries, so no `denote` runs. */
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
        member: objectLike ? 'M' : termMember(def),
        carries: objectLike ? ['map'] : valueKinds(def),
        item: undefined,
        describe: describeOf(def),
    }
}
