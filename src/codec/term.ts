import { type AttributeName, DynamoNumber } from './attribute'
import { CodecError, failed } from './result'
import type { SetSlot } from './value'
import { asRecord, own, sameLiteral } from './value'

/** A seeded source of randomness. A counterexample reproduces from its printed seed. */
export type Rng = () => number

/**
 * The two halves take and give values of types that the term does not carry, so the parameters read
 * `never` and the results read `unknown`. An adapter of any input type assigns here.
 */
export type ErasedAdapter = {
    readonly encode: (value: never) => unknown
    readonly decode: (held: never) => unknown
    readonly arbitrary?: ((rng: Rng, size: number) => unknown) | undefined
    readonly shrink?: ((value: never) => readonly unknown[]) | undefined
}

/**
 * What {@link refine} narrowed with. `arbitrary` must satisfy `is`. `onThinSearch` runs when `is`
 * keeps under half of the generated values.
 */
export type Refinement = {
    readonly is: (value: never) => boolean
    readonly what: string
    readonly arbitrary?: ((rng: Rng, size: number) => unknown) | undefined
    readonly onThinSearch?: ((what: string, rate: number) => void) | undefined
}

/** The ground bases that a literal can sit at. */
export type LiteralBase = 'string' | 'number' | 'boolean' | 'binary'

export type LiteralValue = string | DynamoNumber | boolean | Uint8Array

/**
 * A nonempty list of the options of a union. The tuple head states that a call names one option.
 * TypeScript cannot state pairwise distinctness, so the constructor refuses duplicates.
 */
export type NonEmpty<T> = readonly [T, ...T[]]

/**
 * A primitive that holds one value at its base. The base indexes the value: one variant per base.
 * A single variant with a `base` field beside `v` would admit `{ base: 'string', v: 1 }`.
 *
 * Several values build a `union` of literals. The builder stays on the union form because the type
 * checker cost of a union grows linearly in its alternatives.
 */
export type Literal = LiteralAt<LiteralBase>

type Carrier = {
    string: string
    number: DynamoNumber
    boolean: boolean
    binary: Uint8Array
}

type LiteralAt<B extends LiteralBase> = {
    [K in B]: {
        readonly kind: 'prim'
        readonly base: K
        readonly v: Carrier[K]
    }
}[B]

/**
 * The primitive of a ground kind. An absent `v` is the base alone, and a present `v` is a literal.
 * `null` takes no `v`. The build refuses `v: undefined` under `exactOptionalPropertyTypes`.
 */
type Prim = {
    [K in GroundKind]: {
        readonly kind: 'prim'
        readonly base: K
        readonly v?: K extends LiteralBase ? Carrier[K] : never
    }
}[GroundKind]

/** A base and a nonempty set of its values. The answer of {@link literalAlternatives} for a declared name. */
export type Alternatives = AlternativesAt<LiteralBase>

type AlternativesAt<B extends LiteralBase> = {
    [K in B]: {
        readonly kind: 'alternatives'
        readonly base: K
        readonly ls: NonEmpty<Carrier[K]>
    }
}[B]

/** The two numeric policies of `opaque`, as the `via` of the `held` that builds each one. */
type OpaqueSugar = 'opaqueLossy' | 'opaqueRefuse'

export const isOpaqueSugar = (via: string | undefined): via is OpaqueSugar =>
    via === 'opaqueLossy' || via === 'opaqueRefuse'

/**
 * Whether a `via` names one pair of functions. A `native` names a family, not one pair: each
 * marshaller configuration holds its own closures.
 */
export const namesOnePair = (
    via: string | undefined,
): via is 'decimalText' | 'float' | OpaqueSugar =>
    via === 'decimalText' || via === 'float' || isOpaqueSugar(via)

export type Term =
    /** The base `number` is the one numeric term. `number` and `decimal` are adapters over it. */
    | Prim
    /** A set of elements. {@link set} refuses an element that is not `S`, `N` or `B`. */
    | { readonly kind: 'set'; readonly elem: Term }
    /**
     * A list: a prefix, at most one spread, and a suffix. A value of length `n` is admitted when
     * `n >= pre.length + suf.length`. With no spread the length is exact.
     *
     * The constructor refuses two spreads, because a variadic parameter list can carry two markers.
     */
    | {
          readonly kind: 'list'
          readonly pre: readonly Term[]
          readonly spread?: Term
          readonly suf: readonly Term[]
      }
    /** A conversion between two restrictions. `inner` restricts the stored side, `outer` the held side. */
    | {
          readonly kind: 'held'
          readonly inner: Term
          /**
           * The write occupancy of `held` is the occupancy of this term. A held side with no
           * codec records `opaque`, because the library cannot read which kinds of value the pair admits.
           */
          readonly outer: Term
          /** Parameter `never`: an adapter of any input type assigns here. */
          readonly f: (value: never) => unknown
          readonly g: (held: never) => unknown
          /**
           * The emitter prints `held` only for a recognised pair. A caller's closure has no name, so it
           * is refused. Separate from `outer`: the certificate reads `outer`, the emitter reads `via`.
           */
          readonly via?: 'decimalText' | 'float' | OpaqueSugar | 'native'
          /**
           * The caller's adapter object. Two calls of `held` over one object make two terms, because each
           * call wraps the checks of its own held side. A library adapter has no object.
           */
          readonly adapt?: ErasedAdapter | undefined
          /**
           * Set when `decode` refuses part of the inner range. A derived arbitrary would produce values
           * that the pair never makes.
           */
          readonly arbitrary?: ((rng: Rng, size: number) => unknown) | undefined
          readonly shrink?: ((value: never) => readonly unknown[]) | undefined
      }
    /**
     * A refinement accepts part of what `inner` accepts. A declaration reads through it and reads no
     * predicate. A finite set at a ground kind is a union of literals.
     */
    | { readonly kind: 'refine'; readonly inner: Term; readonly q: Refinement }
    /**
     * An older reading of `inner`: `from` reads a value of `inner` at an older attribute. An older
     * form of another type is a `held` in `from`.
     */
    | {
          readonly kind: 'legacy'
          readonly inner: Term
          readonly from: Term
          /**
           * The judge rides on the node, so a bundle with no `legacy` carries neither the rule nor its
           * text. The field is required, and `sameTerm` ignores it.
           */
          readonly judged: LegacyJudge
      }
    /**
     * A reference to an entry of a scope, which spells a recursive schema. {@link targetOf} reads the
     * target from the slot. A name that no scope binds has no target.
     *
     * Every reader answers what the target answers. With a chart that keeps a `ref`, {@link member}
     * answers `undefined` for it.
     * An unknown occupancy is unsound: a union of a `ref` to `string` and `string` would pass.
     */
    | { readonly kind: 'ref'; readonly slot: RefSlot }
    /**
     * The universal sum, and total. A number is a {@link DynamoNumber}. The two numeric policies are
     * each a `held` over this term.
     */
    | { readonly kind: 'opaq' }
    | { readonly kind: 'object'; readonly body: Body }
    | {
          readonly kind: 'union'
          readonly options: readonly Term[]
          /** The keys that tell the options apart, for the host index. A copy of the term keeps them. */
          readonly keys?: readonly string[]
      }
    /** The bottom. Not a union of no options: an empty option list is an accident a caller can build. */
    | { readonly kind: 'never' }

type LegacyJudge = (inner: Term, from: Term) => CodecError | undefined

export type TermNode<K extends Term['kind']> = Extract<
    Term,
    { readonly kind: K }
>

/**
 * The declared names with the field at each, and the open block. A record from name to {@link Field}
 * has no repeats and no order, so no statement needs to ignore an order.
 */
export type Body = {
    readonly fields: Readonly<Record<string, Field>>
    /** The term that every undeclared name holds. Absent means the body is closed. */
    readonly rest?: Term
}

/**
 * A field is not a {@link Term}. No `Term` holds a presence mark, so `array(optional(c))` does not type.
 */
export type Field =
    | { readonly kind: 'field'; readonly mark: 'req'; readonly def: Term }
    | { readonly kind: 'field'; readonly mark: 'optional'; readonly def: Term }
    /** `fill` concludes `req`: the absence is in the row, never in the value. */
    | {
          readonly kind: 'field'
          readonly mark: 'fill'
          readonly def: Term
          readonly v: unknown
      }
    /** The absence is in the row *and* in the value, and the key is still there. */
    | {
          readonly kind: 'field'
          readonly mark: 'undefinable'
          readonly def: Term
      }

/** `optional` and `undefinable` are one presence. They differ only in the key that `decode` writes. */
export type Presence = Exclude<Field['mark'], 'undefinable'>

/** Built here, so the compiler checks the keys of a field once. */
export const markField = (
    mark: Exclude<Field['mark'], 'fill'>,
    def: Term,
): Field => ({ kind: 'field', mark, def })

export const fillField = (def: Term, v: unknown): Field => ({
    kind: 'field',
    mark: 'fill',
    def,
    v,
})

export const withDef = (f: Field, def: Term): Field => ({ ...f, def })

/**
 * Fill values compare as model values. A JS number is no model value, so it compares by `Object.is`.
 */
export const fillEquals = (a: unknown, b: unknown): boolean => {
    if (Object.is(a, b)) return true
    if (a === null || a === undefined) return b === null || b === undefined
    if (a instanceof DynamoNumber || a instanceof Uint8Array)
        return sameLiteral(a, b)
    if (a instanceof Set) {
        if (!(b instanceof Set) || a.size !== b.size) return false
        const rest = [...b]
        return [...a].every((x) => {
            const at = rest.findIndex((y) => fillEquals(x, y))
            if (at < 0) return false
            rest.splice(at, 1)
            return true
        })
    }
    if (Array.isArray(a)) {
        return (
            Array.isArray(b) &&
            a.length === b.length &&
            a.every((x, i) => fillEquals(x, b[i]))
        )
    }
    const mine = asRecord(a)
    if (mine) {
        const theirs = asRecord(b)
        if (!theirs) return false
        const names = (o: Record<string, unknown>) =>
            Object.keys(o).filter((name) => o[name] !== undefined)
        const kept = names(mine)
        return (
            kept.length === names(theirs).length &&
            kept.every((name) => fillEquals(mine[name], theirs[name]))
        )
    }
    return false
}

/**
 * `relation` compares stored rows with decoded values, so a `fill` slot pairs the absent row with its
 * fill value. `value` compares decoded values alone. A pattern has no decode, so a `fill` slot reads
 * as required. `pairs` is the order of the meet: it is `relation`, and a term lies below a declared
 * `opaque` only where the term reads each row as its raw value.
 */
export type Order = 'relation' | 'value' | 'pairs'

/**
 * The open block of an object that is read open. The block states nothing, so the block is the unit of
 * a meet. A declared `opaque` is a codec: the identity, which reads each row as its raw value. The two
 * have one kind, because each fit admits every value at both. Only the meet tells them apart, and the
 * meet reads the object identity of this term. A walk that copied the term would lose the fact.
 */
export const openBlock: Term = { kind: 'opaq' }

/**
 * Whether a term reads each row as its raw value, so that the identity codec holds each pair of the
 * term. An open block is not such a term, because the block can hold a pair with an adapter.
 */
export const readsRaw = (root: Term): boolean => {
    const seen = new Set<Term>()
    const walk = (t: Term): boolean => {
        if (seen.has(t)) return true
        seen.add(t)
        if (t === openBlock || t.kind === 'held') return false
        if (t.kind === 'ref' && targetOf(t) === undefined) return false
        if (
            t.kind === 'object' &&
            Object.values(t.body.fields).some(
                (field) =>
                    field.mark === 'fill' || field.mark === 'undefinable',
            )
        )
            return false
        return childrenOf(t, 'wire').every(walk)
    }
    return walk(root)
}

/**
 * `undefinable` pairs the absent row with `{ k: undefined }`, which `optional` reads as `{}`.
 * `optional`, and a name that a closed object does not declare, pair it with a value without the key,
 * which `undefinable` refuses.
 */
export const absentBelow = (
    mine: Field,
    wanted: Field,
    order: Order,
): boolean => {
    const read = (f: Field): Field =>
        order === 'value' && f.mark === 'fill' ? markField('req', f.def) : f
    const [m, w] = [read(mine), read(wanted)]
    switch (w.mark) {
        case 'req':
            return m.mark === 'req'
        case 'fill':
            return (
                m.mark === 'req' || (m.mark === 'fill' && fillEquals(m.v, w.v))
            )
        case 'undefinable':
            return m.mark === 'req' || m.mark === 'undefinable'
        case 'optional':
            return m.mark !== 'fill'
    }
}

export const alwaysWritten = (field: Field): boolean =>
    field.mark === 'req' || field.mark === 'fill'

export type GroundKind = LiteralBase | 'null'

/**
 * The facts of a ground kind. `member` is injective: no two kinds share a member. `number` prints as
 * `dynamoNumber`, because `number` builds a float adapter over it.
 */
export const ground = {
    string: { member: 'S', ctor: 'string' },
    number: { member: 'N', ctor: 'dynamoNumber' },
    boolean: { member: 'BOOL', ctor: 'boolean' },
    binary: { member: 'B', ctor: 'binary' },
    null: { member: 'NULL', ctor: 'nullValue' },
} as const satisfies {
    readonly [K in GroundKind]: {
        readonly member: AttributeName
        readonly ctor: string
    }
}

export const baseOf = (base: GroundKind): Prim => ({ kind: 'prim', base })

export const kindName = (t: Term): string =>
    t.kind === 'prim' ? (t.v === undefined ? t.base : 'literal') : t.kind

export const isBase = (t: Term, base: GroundKind): boolean =>
    t.kind === 'prim' && t.base === base && t.v === undefined

const setMemberOf = (
    element: AttributeName | undefined,
): AttributeName | undefined =>
    element === 'S' || element === 'N' || element === 'B'
        ? setMember[element]
        : undefined

/** The wire set of each scalar member. The path type reads this table by `typeof`. */
export const setMember = { S: 'SS', N: 'NS', B: 'BS' } as const

/**
 * An empty list answers `undefined`. A list of `undefined` answers `undefined` by agreement, not by
 * default.
 */
export const unanimous = (
    members: readonly (AttributeName | undefined)[],
): AttributeName | undefined => {
    const [first, ...rest] = members
    return first !== undefined && rest.every((one) => one === first)
        ? first
        : undefined
}

/**
 * The member a term stores, read off the node that `chart` gives for each term. `undefined` means the
 * term does not determine the member: `opaq` writes any member, and a union answers it where its
 * options disagree. A set stores the wire set of its element's member.
 *
 * The chart sets the level of the read. Every read of a node goes through the chart. The read ends,
 * because `scope` refuses each cycle with no list or object on it.
 *
 * The reader runs at construction. A scope binds its names after its fragments are built, so a `ref`
 * has no target until then, and the reader answers `undefined` there.
 */
export const member = (
    t: Term,
    chart: (t: Term) => Term = nodeOf,
): AttributeName | undefined => {
    const at = chart(t)
    switch (at.kind) {
        case 'prim':
            return ground[at.base].member
        case 'set':
            return setMemberOf(member(at.elem, chart))
        case 'list':
            return 'L'
        case 'object':
            return 'M'
        // a wrapper preserves the member, which is what keeps a key's attribute type stable
        case 'held':
        case 'refine':
            return member(at.inner, chart)
        // a `legacy` reads the stored term too, so its member is the one both terms agree on
        case 'legacy':
            return unanimous([member(at.inner, chart), member(at.from, chart)])
        // a `ref` here is free, because the chart ends a chain at a free name or at an entry
        case 'ref':
        case 'opaq':
        case 'never':
            return undefined
        case 'union':
            return unanimous(at.options.map((one) => member(one, chart)))
        // an arm left out would answer `undefined` with no error. This arm makes that a build error
        default:
            return at satisfies never
    }
}

const setSlotOf = (slot: SetSlot): SetSlot | undefined =>
    slot === 'string'
        ? 'strSet'
        : slot === 'number'
          ? 'numSet'
          : slot === 'binary'
            ? 'binSet'
            : undefined

const everySetFamily: readonly SetSlot[] = ['strSet', 'numSet', 'binSet']

const everySlot: readonly SetSlot[] = [
    'string',
    'number',
    'boolean',
    'binary',
    'null',
    'strSet',
    'numSet',
    'binSet',
    'array',
    'map',
]

/**
 * Which value constructors a term may write. An over-approximation: a coarse answer costs a
 * certificate, and never a wrong one.
 *
 * A held side with no codec records `opaque`, so its answer is every slot.
 *
 * This reader runs at construction, before a scope binds its names. A `ref` has no target then.
 */
export const occV = (term: Term): readonly SetSlot[] => {
    const t = nodeOf(term)
    switch (t.kind) {
        case 'prim':
            return [t.base]
        // An element slot with no family answers every family, not none, so the answer stays an
        // over-approximation. `set` refuses an element whose occupancy is not one of `string`,
        // `number` or `binary`, so no set that a former builds reaches this answer.
        case 'set':
            return [
                ...new Set(
                    occV(t.elem).flatMap(
                        (slot) => setSlotOf(slot) ?? everySetFamily,
                    ),
                ),
            ]
        case 'list':
            return ['array']
        case 'object':
            return ['map']
        case 'held':
            return occV(t.outer)
        // the node of a term is a `ref` where no scope binds the name: a free variable
        case 'ref':
            return everySlot
        case 'refine':
            return occV(t.inner)
        // a `legacy` occupies both terms. The older term's slots are known
        case 'legacy':
            return [...new Set([...occV(t.inner), ...occV(t.from)])]
        case 'union':
            return [...new Set(t.options.flatMap(occV))]
        // Every slot, not `undefined`: `opaque` accepts every kind, so its occupancy is known.
        case 'opaq':
            return everySlot
        // Empty, not `undefined`: the occupancy of `never` is known, and it is nothing.
        case 'never':
            return []
    }
}

/**
 * Whether a term reaches the null point. `undefined` means the term does not determine the answer,
 * and {@link nullable} refuses it at construction. `legacy` answers `undefined`: its older reader is a
 * caller's function.
 *
 * `refine` answers `false` when its subterm does not reach the point, because a predicate only
 * narrows. A union's options are separated by construction, so at most one admits null.
 *
 * This reader runs at construction, before a scope binds its names.
 */
export const ownsNullOf = (term: Term): boolean | undefined => {
    const t = nodeOf(term)
    switch (t.kind) {
        case 'opaq':
            return true
        case 'prim':
            return t.base === 'null'
        case 'set':
        case 'list':
        case 'object':
        case 'never':
            return false
        case 'refine':
            return ownsNullOf(t.inner) === false ? false : undefined
        // Two questions, one per side. A held side with no codec records `opaque`, so its answer is
        // unknown.
        case 'held':
            return ownsNullOf(t.outer) === false &&
                ownsNullOf(t.inner) === false
                ? false
                : undefined
        case 'union': {
            const answers = t.options.map(ownsNullOf)
            return answers.some((one) => one === undefined)
                ? undefined
                : answers.some((one) => one === true)
        }
        case 'legacy':
            return undefined
        case 'ref':
            return undefined
        // an arm left out would answer `undefined` with no error. This arm makes that a build error
        default:
            return t satisfies never
    }
}

/**
 * The form a clause is written at. The base alone does not name it: `decimal('1')` and `number(1)`
 * share a base. The held side of the adapter tells them apart, so the form is the base everywhere
 * but `number`.
 */
type LiteralForm = LiteralBase | 'decimal' | 'dynamoNumber'

export const literalForm = (
    base: LiteralBase,
    adapter: TermNode<'held'> | undefined,
): LiteralForm =>
    base !== 'number'
        ? base
        : adapter === undefined
          ? 'dynamoNumber'
          : occV(adapter.outer).includes('string')
            ? 'decimal'
            : 'number'

/** One declared name as a clause reads it: the literal under any adapter, and the form. */
export type NameForm = {
    readonly required: boolean
    readonly alts: Alternatives
    readonly form: LiteralForm
    /**
     * The outermost adapter over the literal. The form names the kind of the held side, not the
     * conversion, so a clause also compares the adapter.
     */
    readonly adapter?: TermNode<'held'>
}

/**
 * Reads through a declared adapter, and not through a refinement. A clause states what the caller
 * means, so a refinement is no part of it.
 */
export const clauseForm = (
    t: Term,
    adapter?: TermNode<'held'>,
): Omit<NameForm, 'required'> | undefined => {
    const held = nodeAs(t, 'held')
    if (held !== undefined) {
        // an `opaque` held side admits every kind, so it names no form
        if (held.outer.kind === 'opaq') return undefined
        const pinned = clauseForm(held.inner, held)
        return pinned && { ...pinned, adapter: held }
    }
    const alts = literalAlternatives(t)
    return alts && { alts, form: literalForm(alts.base, adapter) }
}

/**
 * The alternatives a term pins, without reading through a refinement. A reader that must produce the
 * value the codec writes cannot look through a refinement, because a predicate narrows the literal.
 */
export const literalAlternatives = (t: Term): Alternatives | undefined => {
    const at = nodeOf(t)
    return at.kind === 'prim' && at.v !== undefined
        ? oneAlternative(at)
        : at.kind === 'union'
          ? unionAlternatives(at.options)
          : undefined
}

/**
 * The node of a term: the term itself, or the end of its chain of `ref`s. A `ref` that no scope binds
 * is its own node. The guard of `scope` refuses a cycle of `ref`s alone, so each chain ends.
 */
export const nodeOf = (t: Term): Term => {
    let at: Term = t
    while (at.kind === 'ref') {
        const target = targetOf(at)
        if (target === undefined) return at
        at = target
    }
    return at
}

export const nodeAs = <K extends Term['kind']>(
    t: Term,
    kind: K,
): TermNode<K> | undefined => {
    const node = nodeOf(t)
    return isKind(node, kind) ? node : undefined
}

const isKind = <K extends Term['kind']>(
    node: Term,
    kind: K,
): node is TermNode<K> => node.kind === kind

/**
 * The union that a join splices in place of an option, or `undefined`. A bound `ref` that closes no
 * cycle is transparent, because the emitter prints it as its target. A union on a cycle stays whole,
 * because it prints as an entry.
 */
const flattenedUnion = (t: Term): TermNode<'union'> | undefined => {
    const node = nodeOf(t)
    if (node.kind !== 'union') return undefined
    return onCycle(node) ? undefined : node
}

/** The union of one or more options. A union of one union is that union. Each union option is spliced. */
export const unionNodeOf = (
    options: readonly [Term, ...Term[]],
): TermNode<'union'> => {
    const [only] = options
    return (
        (options.length === 1 ? flattenedUnion(only) : undefined) ?? {
            kind: 'union',
            options: options.flatMap(
                (one) => flattenedUnion(one)?.options ?? [one],
            ),
        }
    )
}

export const joinOf = (options: readonly Term[]): Term => {
    const [first, ...rest] = options
    return first === undefined
        ? { kind: 'never' }
        : unionNodeOf([first, ...rest])
}

export const optionsOf = (t: Term): readonly Term[] => {
    const node = nodeOf(t)
    return node.kind === 'union' ? node.options : [node]
}

const valued = new WeakMap<Term, boolean>()

/**
 * Whether a term holds no value: the negation of the least fixed point of the rules in `rule`. The
 * host reads the current term of a `legacy`, because the typed reader gives values of the current
 * type. A `refine` writes a value when its inner term does, since no function decides a predicate.
 *
 * A run fills the cache for each node that it reaches. A graph with an unbound `ref` is not cached,
 * because the answer for that `ref` can change.
 */
export const holdsNoValue = (t: Term): boolean => {
    const root = nodeOf(t)
    const known = valued.get(root)
    if (known !== undefined) return !known
    const nodes: Term[] = []
    const seen = new Set<Term>()
    const holds = new Set<Term>()
    const pending: Term[] = [root]
    for (let next = pending.pop(); next !== undefined; next = pending.pop()) {
        const node = nodeOf(next)
        if (seen.has(node)) continue
        seen.add(node)
        const cached = valued.get(node)
        if (cached === undefined) {
            nodes.push(node)
            pending.push(...childrenOf(node))
        } else if (cached) holds.add(node)
    }
    const has = (one: Term): boolean => holds.has(nodeOf(one))
    const rule = (node: Term): boolean => {
        switch (node.kind) {
            case 'prim':
            case 'opaq':
            case 'set':
                return true
            case 'never':
                return false
            case 'refine':
            case 'held':
            case 'legacy':
                return has(node.inner)
            case 'union':
                return node.options.some(has)
            case 'list':
                return [...node.pre, ...node.suf].every(has)
            case 'object':
                return Object.values(node.body.fields).every(
                    (field) => !alwaysWritten(field) || has(field.def),
                )
            // `nodeOf` ends each bound chain at its node, so a node of kind `ref` is a free name
            case 'ref':
                return true
            default:
                return node satisfies never
        }
    }
    for (let grew = true; grew; ) {
        grew = false
        for (const node of nodes)
            if (!holds.has(node) && rule(node)) {
                holds.add(node)
                grew = true
            }
    }
    if ([...seen].every((node) => node.kind !== 'ref'))
        for (const node of nodes) valued.set(node, holds.has(node))
    return !holds.has(root)
}

/**
 * The pin of a term: through each `refine`, then through one `held`. A second adapter, or a
 * refinement under the first adapter, pins nothing.
 */
export const storedPin = (t: Term): StoredPin => {
    const at = nodeOf(t)
    if (at.kind === 'refine') return storedPin(at.inner)
    if (at.kind !== 'held') return { held: undefined, under: at }
    return { held: at, under: nodeOf(at.inner) }
}

/** The `held` that {@link storedPin} passed, and the term below it. A caller's `held` has no `via`. */
export type StoredPin = {
    readonly held: TermNode<'held'> | undefined
    readonly under: Term
}

/**
 * The alternatives under an adapter, which a stored attribute matches. {@link literalAlternatives}
 * reads at the caller's level instead: `decimal('1')` admits the string `'1'`, so reading through the
 * adapter there would answer a numeral that no caller hands in.
 */
export const storedAlternatives = (t: Term): Alternatives | undefined => {
    return literalAlternatives(storedPin(t).under)
}

/**
 * A stored literal, put back through the adapter of the pin. A refusal of the adapter is the answer.
 * A throw of `g` is not caught, and each caller decides what the throw means.
 */
export const throughAdapter = (pin: StoredPin, literal: unknown): unknown => {
    if (pin.held === undefined) return literal
    // `g` takes `never` in the erased term, so the cast names the parameter that the pin supplies
    return (pin.held.g as (held: unknown) => unknown)(literal)
}

/** The constant that a pin decodes to. A union of literals decides no constant, as `ConstantOf` states. */
export const pinnedValue = (pin: StoredPin): unknown => {
    if (pin.under.kind !== 'prim' || pin.under.v === undefined) return undefined
    const value = throughAdapter(pin, pin.under.v)
    // a refused adapter gives no constant, so the refusal folds into `undefined`
    return failed(value) ? undefined : value
}

export const isCallerPin = (pin: StoredPin): boolean =>
    pin.held !== undefined && pin.held.via === undefined

export const oneAlternative = <B extends LiteralBase>(
    t: LiteralAt<B>,
): AlternativesAt<B> => ({ kind: 'alternatives', base: t.base, ls: [t.v] })

const isAt = <B extends LiteralBase>(
    t: Literal | LiteralAt<B>,
    base: B,
): t is LiteralAt<B> => t.base === base

/**
 * A union of literals at one base, as the alternatives it pins. A reader that stopped at one literal
 * would pin nothing, and every gate over the name would answer as if the name were free. Without
 * this the declaration gate refuses every dissection the builder makes, measured.
 *
 * Options at two bases pin nothing: no single base describes them.
 */
export const unionAlternatives = (
    options: readonly Term[],
): Alternatives | undefined => {
    const [first, ...rest] = options.map(nodeOf)
    if (first?.kind !== 'prim' || first.v === undefined) return undefined
    return alternativesOf(first.base, first, rest)
}

const alternativesOf = <B extends LiteralBase>(
    base: B,
    first: LiteralAt<B>,
    rest: readonly Term[],
): AlternativesAt<B> | undefined => {
    const ls: [Carrier[B], ...Carrier[B][]] = [first.v]
    for (const option of rest) {
        if (
            option.kind !== 'prim' ||
            option.v === undefined ||
            !isAt<B>(option, base)
        )
            return undefined
        ls.push(option.v)
    }
    return { kind: 'alternatives', base, ls }
}

/**
 * Whether a term reaches a subterm of the given kinds, or a `ref` that the walk cannot read. A `ref`
 * that the walk meets again is recursive. A `ref` with no target names a codec not yet declared. Both
 * answer "reaches".
 */
export const reaches = (
    t: Term,
    kinds: readonly Term['kind'][],
    seen: Set<Term> = new Set(),
): boolean => {
    if (kinds.includes(t.kind)) return true
    const on = (one: Term) => reaches(one, kinds, seen)
    if (t.kind === 'ref') {
        if (seen.has(t)) return true
        seen.add(t)
        const target = targetOf(t)
        return target === undefined || on(target)
    }
    return childrenOf(t, 'wire').some(on)
}

/** One lookup in the scope that binds the name. `undefined` while no scope binds the name. */
export const targetOf = (t: TermNode<'ref'>): Term | undefined =>
    t.slot.bound?.[t.slot.name]

/** A name that no scope binds throws a `ReferenceError`. Each reader that needs a term propagates the throw. */
export const usedTargetOf = (t: TermNode<'ref'>): Term => {
    const target = targetOf(t)
    if (target === undefined)
        throw new ReferenceError(
            `ref('${t.slot.name}') is bound by no scope yet`,
        )
    return target
}

/** A scope binds a closed copy of each `ref`, and changes no slot of a caller. */
export type RefSlot = {
    readonly name: string
    bound?: Readonly<Record<string, Term>>
}

/**
 * The slots of the `ref`s that the terms reach and that no scope binds yet. A bound `ref` belongs
 * to its closed scope, so the walk stops there. A term is open where this reader finds a slot.
 */
export const unboundRefs = (roots: readonly Term[]): ReadonlySet<RefSlot> => {
    const slots = new Set<RefSlot>()
    const seen = new Set<Term>()
    const walk = (t: Term): void => {
        if (seen.has(t)) return
        seen.add(t)
        if (t.kind === 'ref') {
            if (t.slot.bound === undefined) slots.add(t.slot)
            return
        }
        for (const child of childrenOf(t)) walk(child)
    }
    for (const root of roots) walk(root)
    return slots
}

/** No slot changes, so a closed term stays closed. */
const closedTerms = new WeakSet<Term>()

/** The run-time side of the free names that a codec's type carries. */
export const freeNamesOf = (t: Term): readonly string[] => {
    if (closedTerms.has(t)) return []
    const names = [...new Set([...unboundRefs([t])].map((slot) => slot.name))]
    if (names.length === 0) closedTerms.add(t)
    return names
}

/** A closed term stays closed, so its read is kept. An open term is read each time. */
export const memoClosed = <V>(read: (root: Term) => V): ((root: Term) => V) => {
    const known = new WeakMap<Term, { readonly value: V }>()
    return (root) => {
        if (freeNamesOf(root).length > 0) return read(root)
        const hit = known.get(root)
        if (hit !== undefined) return hit.value
        const value = read(root)
        known.set(root, { value })
        return value
    }
}

/**
 * Whether a term is on a cycle: a child path leads back to the term. An open term is read each time.
 * A scope that binds a name later can close a cycle through the term.
 */
export const onCycle: (t: Term) => boolean = memoClosed((t) =>
    componentsOf([t]).some(({ members }) => members.has(t)),
)

/**
 * A use needs a closed codec. A term that reads a name through a `ref` that no scope binds has no
 * meaning until a scope binds the name.
 */
export const openRefusal = (t: Term): CodecError | undefined => {
    const names = freeNamesOf(t)
    return names.length === 0
        ? undefined
        : new CodecError(
              `this codec reads ${names.map((name) => `'${name}'`).join(', ')} through a \`ref\` that no scope binds. Place the codec in a \`scope\` that binds each name, and use the entry of that scope`,
          )
}

/**
 * Why the guard refuses a recursion of the term, from the order of the entries of each cycle
 * ({@link entryOrder}), or `undefined` where each cycle has an order. A `wall` wins over an
 * `unguarded` cycle, so the reason names the adapter whatever the order of the cycles.
 *
 * A `ref` that no scope binds closes no cycle. An open fragment holds no recursion yet.
 */
export const recursionRefusal = (root: Term): RecursionRefusal | undefined => {
    let cause: RecursionRefusal | undefined
    for (const component of componentsOf([root])) {
        const order = entryOrder(component)
        if (order.kind !== 'refused') continue
        if (order.cause === 'wall') return 'wall'
        cause = order.cause
    }
    return cause
}

/** Carries the refused term and the refusal of {@link recursionRefusal}. */
export class RecursionRefused extends CodecError {
    readonly term: Term
    readonly refusal: RecursionRefusal

    constructor(term: Term, refusal: RecursionRefusal, reason: string) {
        super(reason)
        this.term = term
        this.refusal = refusal
    }
}

/**
 * A `ref` has no child here: its view is the caller's choice. `wire` leaves `held.outer` as it is.
 */
export const mapChildren = (
    t: Term,
    view: (t: Term) => Term,
    side: 'all' | 'wire' = 'all',
): Term => {
    switch (t.kind) {
        case 'list':
            return {
                kind: 'list',
                pre: t.pre.map(view),
                ...(t.spread === undefined ? {} : { spread: view(t.spread) }),
                suf: t.suf.map(view),
            }
        case 'object': {
            const { rest } = t.body
            return {
                kind: 'object',
                body: {
                    fields: Object.fromEntries(
                        Object.entries(t.body.fields).map(([name, f]) => [
                            name,
                            withDef(f, view(f.def)),
                        ]),
                    ),
                    ...(rest === undefined ? {} : { rest: view(rest) }),
                },
            }
        }
        case 'union':
            return { ...t, options: t.options.map(view) }
        case 'set':
            return { kind: 'set', elem: view(t.elem) }
        case 'held':
            return {
                ...t,
                inner: view(t.inner),
                ...(side === 'wire' ? {} : { outer: view(t.outer) }),
            }
        case 'refine':
            return { ...t, inner: view(t.inner) }
        case 'legacy':
            return { ...t, inner: view(t.inner), from: view(t.from) }
        case 'prim':
        case 'opaq':
        case 'never':
        case 'ref':
            return t
        // the arm for a kind that has no row is the build error, so a new container is not a leaf
        default:
            return t satisfies never
    }
}

/**
 * The closed copy of a scope's terms. The copy shares each closed subterm, and copies each node on a
 * path to a free `ref`. `record` is the recursive binding of the scope, so a cycle stays a `ref`.
 * No slot of an input term changes.
 */
export const closedCopy = (
    record: Readonly<Record<string, Term>>,
): readonly [(t: Term) => Term, ReadonlyMap<Term, Term>] => {
    const copies = new Map<Term, Term>()
    const close = (t: Term): Term => {
        const known = copies.get(t)
        if (known !== undefined) return known
        if (unboundRefs([t]).size === 0) return t
        const made: Term =
            t.kind === 'ref'
                ? { kind: 'ref', slot: { name: t.slot.name, bound: record } }
                : mapChildren(t, close)
        copies.set(t, made)
        return made
    }
    return [close, copies]
}

/**
 * A view that reads through each `ref`: the view of a `ref` binds its name to the view of the target.
 * Each term has one view, so a cycle of the term is a cycle of the view. The view of a `ref` with no
 * target has no target. The table holds each view before its target is built, so the build ends on a
 * cycle.
 */
export const throughRefs =
    (row: (t: Term, view: (t: Term) => Term) => Term) =>
    (root: Term): Term => {
        const views = new Map<Term, Term>()
        const view = (t: Term): Term => {
            const known = views.get(t)
            if (known !== undefined) return known
            if (t.kind !== 'ref') {
                const made = row(t, view)
                views.set(t, made)
                return made
            }
            const slot: RefSlot = { name: t.slot.name }
            const made: TermNode<'ref'> = { kind: 'ref', slot }
            views.set(t, made)
            const target = targetOf(t)
            if (target !== undefined) slot.bound = { [slot.name]: view(target) }
            return made
        }
        return view(root)
    }

/**
 * Whether a `legacy` occurs in the term. The pair of a `legacy` is not a partial bijection, so the
 * rule gives no answer at it. `set` refuses an element that reaches a `legacy` and is not one
 * ({@link isLegacyElement}).
 */
export const widensRead = (t: Term): boolean => reaches(t, ['legacy'])

/**
 * Whether the node of a term, read through each `refine`, is a `legacy`. A set accepts this element,
 * because a merge of an older value with a current value is the migration. A `held` over a `legacy`
 * is no such element.
 */
export const isLegacyElement = (t: Term): boolean => {
    const node = nodeOf(t)
    return node.kind === 'refine'
        ? isLegacyElement(node.inner)
        : node.kind === 'legacy'
}

/**
 * Whether two `held` terms are one adapter. A library adapter that names one pair is equal by its
 * `via` name. Any other adapter is equal by its pair of functions, which `held` and `native` build
 * once for each call.
 */
export const sameAdapter = (
    x: TermNode<'held'>,
    y: TermNode<'held'>,
    code: SameCode = sameObject,
): boolean =>
    (namesOnePair(x.via) && x.via === y.via) ||
    (code(x.f, y.f) && code(x.g, y.g))

/**
 * Whether two values of caller code are one function. The run time reads a function as its object.
 * The round trip of the type printer reads a printed function as the function that it rebuilds.
 */
export type SameCode = (x: unknown, y: unknown) => boolean

const sameObject: SameCode = (x, y) => x === y

/**
 * Whether two `held` terms were built over one adapter object of a caller. Only `meet` reads this
 * test. It rebuilds the held side from the meet of the two outer parts. `below`, `fits` and `agree`
 * use {@link sameAdapter}, because their premise is one outer part for each call.
 */
export const sameOrigin = (x: TermNode<'held'>, y: TermNode<'held'>): boolean =>
    x.adapt !== undefined && x.adapt === y.adapt

/**
 * Whether two terms are one term: one structure, with each `ref` read as its target, and each
 * function one function by `code`, by default the same object. Two codecs built by two calls of one
 * constructor are one term.
 *
 * The walk assumes a pair equal when it meets the pair again. Each test is a conjunction, so a
 * difference anywhere gives `false`.
 */
export const sameTerm = (
    x: Term,
    y: Term,
    code: SameCode = sameObject,
): boolean => {
    const assumed: [Term, Term][] = []
    const same = (a: Term, b: Term): boolean => {
        const l = nodeOf(a)
        const r = nodeOf(b)
        if (l === r) return true
        if (assumed.some(([one, other]) => one === l && other === r))
            return true
        assumed.push([l, r])
        const all = (ls: readonly Term[], rs: readonly Term[]) =>
            ls.length === rs.length &&
            ls.every((one, i) => {
                const other = rs[i]
                return other !== undefined && same(one, other)
            })
        const maybe = (one: Term | undefined, other: Term | undefined) =>
            one === undefined || other === undefined
                ? one === other
                : same(one, other)
        switch (l.kind) {
            case 'prim':
                return (
                    r.kind === 'prim' &&
                    l.base === r.base &&
                    (l.v === undefined || r.v === undefined
                        ? l.v === r.v
                        : sameLiteral(l.v, r.v))
                )
            case 'set':
                return r.kind === 'set' && same(l.elem, r.elem)
            case 'list':
                return (
                    r.kind === 'list' &&
                    all(l.pre, r.pre) &&
                    maybe(l.spread, r.spread) &&
                    all(l.suf, r.suf)
                )
            case 'held':
                return (
                    r.kind === 'held' &&
                    sameAdapter(l, r, code) &&
                    code(l.arbitrary, r.arbitrary) &&
                    code(l.shrink, r.shrink) &&
                    same(l.inner, r.inner) &&
                    same(l.outer, r.outer)
                )
            case 'refine':
                return (
                    r.kind === 'refine' &&
                    samePredicate(l.q, r.q, code) &&
                    same(l.inner, r.inner)
                )
            case 'legacy':
                return (
                    r.kind === 'legacy' &&
                    same(l.inner, r.inner) &&
                    same(l.from, r.from)
                )
            case 'object': {
                if (r.kind !== 'object') return false
                const names = Object.keys(l.body.fields)
                return (
                    names.length === Object.keys(r.body.fields).length &&
                    names.every((name) => {
                        const one = own(l.body.fields, name)
                        const other = own(r.body.fields, name)
                        return (
                            one !== undefined &&
                            other !== undefined &&
                            one.mark === other.mark &&
                            (one.mark !== 'fill' ||
                                (other.mark === 'fill' &&
                                    fillEquals(one.v, other.v))) &&
                            same(one.def, other.def)
                        )
                    }) &&
                    maybe(l.body.rest, r.body.rest)
                )
            }
            case 'union':
                return r.kind === 'union' && all(l.options, r.options)
            // a `ref` with no target is equal to itself only, which the identity test above answers
            case 'ref':
                return false
            case 'opaq':
            case 'never':
                return l.kind === r.kind
            // the arm for a kind that has no row is the build error, so a new kind with a payload
            // is not equal by its kind alone
            default:
                return l satisfies never
        }
    }
    return same(x, y)
}

const samePredicate = (p: Refinement, q: Refinement, code: SameCode): boolean =>
    code(p.is, q.is) &&
    p.what === q.what &&
    code(p.arbitrary, q.arbitrary) &&
    code(p.onThinSearch, q.onThinSearch)

/**
 * A literal is not a leaf. The type vectors declare each literal as a constant, and a literal read as
 * a leaf prints in place, which moves declaration lines in the emitted vectors. A `ref` has a child,
 * its target, so it is not a leaf.
 */
const leafRow = {
    opaq: true,
    never: true,
    ref: false,
    list: false,
    object: false,
    union: false,
    set: false,
    held: false,
    refine: false,
    legacy: false,
} satisfies Record<Exclude<Term['kind'], 'prim'>, boolean>

export const isLeaf = (t: Term): boolean =>
    t.kind === 'prim' ? t.v === undefined : leafRow[t.kind]

/**
 * A `ref` with no target holds no cycle. A scope binds each `ref` of its closed copy, so the guard of
 * the scope reads each cycle.
 */
export const childrenOf = (
    t: Term,
    side: 'all' | 'wire' = 'all',
): readonly Term[] => {
    switch (t.kind) {
        case 'ref': {
            const target = targetOf(t)
            return target === undefined ? [] : [target]
        }
        case 'list':
            return [
                ...t.pre,
                ...t.suf,
                ...(t.spread === undefined ? [] : [t.spread]),
            ]
        case 'object':
            return [
                ...Object.values(t.body.fields).map((field) => field.def),
                ...(t.body.rest === undefined ? [] : [t.body.rest]),
            ]
        case 'union':
            return t.options
        case 'set':
            return [t.elem]
        // `wire` drops the held side: the run time calls only `outer.encode`, so no older reader
        // under `outer` runs
        case 'held':
            return side === 'wire' ? [t.inner] : [t.inner, t.outer]
        case 'refine':
            return [t.inner]
        case 'legacy':
            return [t.inner, t.from]
        case 'prim':
        case 'opaq':
        case 'never':
            return []
        // the arm for a kind that has no row is the build error, so a new container is not a leaf
        default:
            return t satisfies never
    }
}

/**
 * One cycle of a term graph. An entry is a member that a `ref` names, that a term outside the
 * component names, that a root names, or that has more than one parent. `keys` names each entry in
 * the print.
 */
export type Component = {
    readonly members: ReadonlySet<Term>
    readonly keys: ReadonlyMap<Term, string>
}

/**
 * The cycles of a term graph, as strongly connected components in Tarjan's close order. A component
 * comes after each component that it reaches. A term on no cycle is in no component.
 *
 * The guard of `scope` runs this reader before the flat scope exists, so the reader reads the term.
 */
export const componentsOf = (roots: readonly Term[]): readonly Component[] => {
    const index = new Map<Term, number>()
    const low = new Map<Term, number>()
    const stack: Term[] = []
    const on = new Set<Term>()
    const comps: Term[][] = []
    const parents = new Map<Term, Term[]>()
    const visit = (t: Term): void => {
        index.set(t, index.size)
        low.set(t, index.get(t) ?? 0)
        stack.push(t)
        on.add(t)
        for (const c of childrenOf(t)) {
            if (isLeaf(c)) continue
            parents.set(c, [...(parents.get(c) ?? []), t])
            if (!index.has(c)) {
                visit(c)
                low.set(t, Math.min(low.get(t) ?? 0, low.get(c) ?? 0))
            } else if (on.has(c))
                low.set(t, Math.min(low.get(t) ?? 0, index.get(c) ?? 0))
        }
        if (low.get(t) === index.get(t)) {
            const comp: Term[] = []
            for (let u = stack.pop(); u !== undefined; u = stack.pop()) {
                on.delete(u)
                comp.push(u)
                if (u === t) break
            }
            comps.push(comp)
        }
    }
    for (const r of roots) if (!isLeaf(r) && !index.has(r)) visit(r)
    const external = new Set(roots)
    const out: Component[] = []
    for (const comp of comps) {
        const members = new Set(comp)
        const [only] = comp
        if (
            comp.length === 1 &&
            only !== undefined &&
            !childrenOf(only).includes(only)
        )
            continue
        const keys = new Map<Term, string>()
        for (const m of comp) {
            if (m.kind === 'ref') continue
            const ps = parents.get(m) ?? []
            if (
                external.has(m) ||
                ps.length !== 1 ||
                ps.some((q) => q.kind === 'ref' || !members.has(q))
            )
                keys.set(m, `k${keys.size}`)
        }
        out.push({ members, keys })
    }
    return out
}

/** The name of a `ref` on a cycle that the terms reach, or `undefined` where they reach no cycle. */
export const cycleEntryOf = (roots: readonly Term[]): string | undefined =>
    componentsOf(roots)
        .flatMap(({ members }) => [...members])
        .find((m): m is TermNode<'ref'> => m.kind === 'ref')?.slot.name

/**
 * A cycle with no container on its path reads the input of its own entry: `unguarded`. A cycle with
 * an adapter on its path reads its terms at any depth: `wall`.
 */
export type RecursionRefusal = 'unguarded' | 'wall'

/**
 * The class of a term on the path of a recursion. A container is a guard: its children are inside a
 * constructor. An adapter is a wall: caller code reads its terms at any depth.
 */
export const recursionClass = (t: Term): 'guard' | 'wall' | undefined =>
    t.kind === 'list' || t.kind === 'set' || t.kind === 'object'
        ? 'guard'
        : t.kind === 'held' || t.kind === 'legacy'
          ? 'wall'
          : undefined

/** The reason of each cause, as a reader of a flat scope states it. */
export const cycleReason: Readonly<Record<RecursionRefusal, string>> = {
    unguarded:
        'an unguarded cycle: an entry reads its own input above every guard',
    wall: 'a cycle through a wall: a wall reads its term at any depth',
}

/**
 * The order of the entries of one component. An entry names an earlier entry above every guard. A
 * container is a guard. A wall reads its terms at any depth, so an entry below a wall names no entry
 * of its component.
 */
type EntryOrder =
    | { readonly kind: 'order'; readonly entries: readonly Term[] }
    | { readonly kind: 'refused'; readonly cause: RecursionRefusal }

/**
 * The order of the entries of a component, or the reason it has none. The guard of `scope` runs this
 * reader before the flat scope exists, so the reader reads the term.
 */
export const entryOrder = (component: Component): EntryOrder => {
    const { members, keys } = component
    // a cycle of `ref`s alone names no term, so it reads its own input with no guard
    if (keys.size === 0)
        return {
            kind: 'refused',
            cause: 'unguarded',
        }
    const above = new Map<Term, Term[]>()
    let throughWall = false
    for (const entry of keys.keys()) {
        const names: Term[] = []
        const walk = (
            t: Term,
            guarded: boolean,
            wall: boolean,
            top: boolean,
        ): void => {
            if (t.kind === 'ref') {
                const target = targetOf(t)
                if (target !== undefined) walk(target, guarded, wall, false)
                return
            }
            if (!members.has(t)) return
            if (!top && keys.has(t)) {
                if (wall) throughWall = true
                else if (!guarded) names.push(t)
                return
            }
            const cls = recursionClass(t)
            for (const c of childrenOf(t))
                walk(
                    c,
                    guarded || cls === 'guard',
                    wall || cls === 'wall',
                    false,
                )
        }
        walk(entry, false, false, true)
        above.set(entry, names)
    }
    if (throughWall) return { kind: 'refused', cause: 'wall' }
    const entries: Term[] = []
    const state = new Map<Term, 'progress' | 'done'>()
    const place = (t: Term): boolean => {
        const now = state.get(t)
        if (now === 'done') return true
        if (now === 'progress') return false
        state.set(t, 'progress')
        for (const u of above.get(t) ?? []) if (!place(u)) return false
        state.set(t, 'done')
        entries.push(t)
        return true
    }
    for (const entry of keys.keys())
        if (!place(entry))
            return {
                kind: 'refused',
                cause: 'unguarded',
            }
    return { kind: 'order', entries }
}

export type Former = 'prim' | 'set' | 'list' | 'object'

/** Former classes are disjoint, so a former shares no value with a former of another class. */
export const formerOf = (t: Term): Former | undefined =>
    t.kind === 'prim' ||
    t.kind === 'set' ||
    t.kind === 'list' ||
    t.kind === 'object'
        ? t.kind
        : undefined

export const primsApart = (x: Prim, y: Prim): boolean =>
    x.base !== y.base ||
    (x.v !== undefined && y.v !== undefined && !sameLiteral(x.v, y.v))

/**
 * Type-level only. The codec sits on the term at run time, so no wrapper drops it.
 * A string literal key, not a `unique symbol`: a consumer's declaration emitter cannot write a symbol key.
 */
export declare const markedCodec: ' markedCodec'

/** The `mark` is the one statement of the key's presence, for the type and the value alike. */
export type MarkedField<M extends Field['mark'], C> = Extract<
    Field,
    { readonly mark: M }
> & { readonly [markedCodec]: C }

/*
 * Optional, so no value carries it and no constructor body changes. A codec with no term marker reads
 * as one free name. Each marker is a unique symbol, and the emitter never prints its key.
 */
export declare const termMarker: unique symbol
/** The options of a union, in declared order. A reader reads the property, not the alias. */
export declare const optionsMarker: unique symbol
export type OptionsMark<Os> = { readonly [optionsMarker]?: Os }
/** The index of a union: no index, or the key set that tells its members apart. */
export declare const indexMarker: unique symbol
export type IndexMark<Ix> = { readonly [indexMarker]?: Ix }
/** The codec of each position of a list, in declared order. A slice at a position rebuilds the codec there. */
export declare const positionsMarker: unique symbol
export type PositionsMark<Cs> = { readonly [positionsMarker]?: Cs }
/**
 * The element codec of an `array` or a `spread`. The term keeps the element term, and the type drops
 * the codec. A scope that closes a `ref` below the element rebuilds the node from this mark.
 */
export declare const elementMarker: unique symbol
export type ElementMark<C> = { readonly [elementMarker]?: C }
export type TermMark<T> = { readonly [termMarker]?: T }
export type FreeTerm = ['ref', '#free']
/**
 * The default term and decoded type of {@link ObjectCodec}, {@link ItemCodec} and {@link UnionCodec}.
 * A string literal, not a `unique symbol`: a consumer's declaration emitter cannot name a symbol that
 * no entry publishes.
 */
declare const ofParts: ' ofParts'
export type OfParts = typeof ofParts
export type TermOf<C> = C extends { readonly [termMarker]?: infer T }
    ? unknown extends T
        ? FreeTerm
        : T
    : FreeTerm
export type TermsOf<Cs> = { -readonly [I in keyof Cs]: TermOf<Cs[I]> }
/*
 * What `item` returns for a union. A union reading sits at a slot at run time, so the type names it
 * here. Required, so a codec with no reading does not match. Wrapped in a tuple, so a reading that is
 * a message stays a message.
 */
export declare const itemMarker: unique symbol
export type Itemable<X> = { readonly [itemMarker]: [X] }
/*
 * The union that a reading reads. A reading holds the options as specs and no term, so `at` cannot
 * walk it. The marker alone does not tell an item from a codec. A string literal key, not a
 * `unique symbol`: a consumer's declaration emitter cannot write a symbol key.
 */
export declare const itemOfMarker: ' itemOfMarker'
export type ReadingOf<C> = C extends Itemable<infer X>
    ? X & { readonly [itemOfMarker]?: [C] }
    : never
export type BaseT<K extends string> = ['prim', ['base', K]]
export type LitT<K extends string, V> = ['prim', ['literal', K, V]]
/**
 * The term of a `held`, as a tuple: the tag, a `false` flag, the inner `I`, the outer `O`, the caller
 * term `G` with a `false` flag, and the held type `H`. A held side with no codec is the top at run time,
 * so only this marker carries the held type.
 */
export type HeldT<I, O, G, H extends unknown[] = []> = [
    'held',
    false,
    I,
    O,
    [G, false],
    H,
]
export type NumText<N> = N extends DynamoNumber<infer S> ? S : string
export type NumTexts<L extends readonly unknown[]> = {
    -readonly [I in keyof L]: NumText<L[I]>
}
/** A print with an exponent is `string`, which the type reads as inexact. */
export type FloatText<N extends number> = NumText<
    Extract<ReturnType<typeof DynamoNumber.from<`${N}`>>, DynamoNumber>
>
export type FloatTexts<L extends readonly unknown[]> = {
    -readonly [I in keyof L]: FloatText<L[I] & number>
}
/** A field carries its slot as its term; a codec is a required slot. */
export type SlotOf<F> = F extends { readonly kind: 'field' }
    ? TermOf<F>
    : ['req', TermOf<F>]
export type ObjectTermOf<Spec, Rest> = [
    'object',
    [
        'mk',
        { -readonly [K in keyof Spec]: SlotOf<Spec[K]> },
        [Rest] extends [undefined] ? ['none'] : ['some', TermOf<Rest>],
    ],
]

export type ScopeTerms<Defs> = { -readonly [K in keyof Defs]: TermOf<Defs[K]> }
/**
 * The definition at the end of a chain of `ref`s. A chain that returns to a name it passed keeps the
 * codec, and the scope guard refuses it.
 */
export type DefOf<Defs, C, Seen = never> = TermOf<C> extends [
    'ref',
    infer N extends keyof Defs,
]
    ? [N] extends [Seen]
        ? C
        : DefOf<Defs, Defs[N], Seen | N>
    : C

/** Type-level only. Wrapped in a tuple, because a reader infers an optional `never` as `string`. */
export declare const itemTermMarker: unique symbol

/** A string literal key, not a `unique symbol`: a consumer's declaration emitter cannot write a symbol key. */
export declare const locatedFrom: ' locatedFrom'

/**
 * The key of the slice in the scope that its term holds. A declaration cannot print a symbol key, so
 * the key is a string with a leading space. `scope` refuses an entry at this name, because a caller can
 * give that name.
 */
export declare const sliceKey: ' sliceKey'

/**
 * Type-level only. A property typed by one covariant type accepts a subset of the pinned shape. A
 * function pair in a parameter and a return makes the check mutual. `in out` does not apply: it
 * constrains one generic, and `satisfies` compares two different types.
 */
export declare const writesMarker: unique symbol

/**
 * The location of a located codec, at run time only. No type names the slot, so no codec type carries
 * the root. A property, so a spread keeps it.
 */
export const locatedSlot = Symbol('located')

/**
 * The readers of a path that an item codec carries, at run time only. The codec layer fills the slot,
 * so `tableEntry` imports no reader. A bundle with `tableEntry` and no codec holds no interpreter.
 */
export const readSlot = Symbol('read')

/**
 * The slot where a codec carries its pair. A container reads the pair of a child here, so its
 * constructor holds no reference to the term switch. A symbol, so a spread copies it.
 */
export const pairSlot = Symbol('pair')
