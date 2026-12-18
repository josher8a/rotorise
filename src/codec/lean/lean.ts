/**
 * Test vectors for the Lean model, emitted as Lean source.
 *
 * Each vector states the attribute that `Closed.meaning` gives a term. TypeScript proposes the
 * attribute, and Lean checks it. No code checks that `formal/` and `src/codec/` agree, so the
 * vectors are the only test of that obligation.
 *
 * `rfl` runs after the `vector` tactic splits a list. On a list that holds a map, `rfl` first loops
 * in `isDefEq` until the heartbeat budget ends.
 */

import { fillRefusal, heldTerm } from '../adapters'
import type { AttributeValue, StoredItem } from '../attribute'
import {
    carrying,
    DynamoNumber,
    isNumeral,
    isStoredNumeral,
} from '../attribute'
import { codecOfTerm } from '../capabilities'
import { clauseOf } from '../clause'
import type { AnyCodec, ObjectSlot, Precondition, Refinement } from '../codec'
import {
    drop,
    encodeAny,
    exclude,
    extract,
    item as itemOf,
    object,
    optional,
    preconditions as preconditionsOf,
    type Segment,
} from '../codec'
import { accepts, assignmentOf, defOf, judge, readsBack } from '../denote'
import { admitsNothing } from '../frontier'
import { andThen, CodecError, failed, orThrow, type Result } from '../result'
import {
    agrees,
    agreesApart,
    callerApart,
    disjoint,
    type FlatScope,
    flatOf,
    type PreconditionAtom,
    sharedFlatOf,
    viewsDisjoint,
} from '../scoped'
import { atResult, frontierOf, narrow, narrowResult } from '../scopePath'
import type {
    Alternatives,
    Body,
    Itemable,
    Literal,
    Term,
    Field as TermField,
    TermNode,
} from '../term'
import {
    childrenOf,
    clauseForm,
    componentsOf,
    cycleReason,
    mapChildren,
    namesOnePair,
    nodeOf,
    occV,
    openRefusal,
    optionsOf,
    recursionClass,
    recursionRefusal,
    storedAlternatives,
    storedPin,
    targetOf,
    throughRefs,
    unionNodeOf,
} from '../term'
import { caught, own, shapeOf } from '../value'

/**
 * A term, value or attribute the Lean model has no closed expression for.
 *
 * Thrown, not returned as a `Result`. A silent approximation emits a file that proves the wrong theorem.
 */
export class LeanUnemittable extends Error {
    readonly at: string
    readonly reason: string
    constructor(at: string, reason: string) {
        super(`cannot emit Lean for ${at}: ${reason}`)
        this.name = 'LeanUnemittable'
        this.at = at
        this.reason = reason
    }
}

const refuse = (at: string, reason: string): never => {
    throw new LeanUnemittable(at, reason)
}

/**
 * A Lean string literal.
 *
 * Not `JSON.stringify`: Lean takes exactly four hex digits after `\u`. A code point above `U+FFFF`
 * has no correct escape, and Lean lexes the wrong string in silence. So a printable character is
 * emitted raw, and `\uHHHH` covers only the control range and DEL.
 */
const leanString = (value: string): string => {
    let out = '"'
    for (const ch of value) {
        // a string iteration yields a code point, so `codePointAt` returns a number
        const code = ch.codePointAt(0) as number
        out +=
            ch === '"'
                ? '\\"'
                : ch === '\\'
                  ? '\\\\'
                  : ch === '\n'
                    ? '\\n'
                    : ch === '\t'
                      ? '\\t'
                      : code < 0x20 || code === 0x7f
                        ? `\\u${code.toString(16).padStart(4, '0')}`
                        : ch
    }
    return `${out}"`
}

/** A `Finset Name` literal. `∅` when empty, because the emitter writes no `{}`. */
const leanFinset = (names: readonly string[]): string =>
    names.length === 0 ? '∅' : `{${names.map(leanString).join(', ')}}`

/** A `℘⁺fin` literal. Lean discharges the non-emptiness proof by `insert`, so the text is pure. */
const leanNonEmptySet = (elements: readonly string[], at: string): string => {
    const [first, ...rest] = elements
    if (first === undefined) {
        return refuse(
            at,
            'an empty wire set — the attribute domain types SS/NS/BS as ℘⁺fin, so `NEFinset` has no empty inhabitant',
        )
    }
    return `NEFinset.of ${first} ${rest.length === 0 ? '∅' : `{${rest.join(', ')}}`}`
}

/**
 * The `{k // k ∈ keys} → α` half of a map, as a chain of key tests. The caller renders each key.
 *
 * The last entry is the `else`. The subtype holds only the declared keys, so `fin_cases` reaches it
 * only for the final key.
 */
const leanKeyFunction = (
    entries: readonly (readonly [string, string])[],
): string => {
    const last = entries.at(-1)
    if (last === undefined) {
        return 'fun k => absurd k.2 (Finset.notMem_empty k.1)'
    }
    const tests = entries
        .slice(0, -1)
        .map(([name, body]) => `if k.1 = ${name} then ${body} else `)
        .join('')
    return `fun k => ${tests}${last[1]}`
}

const leanBytes = (bytes: Uint8Array): string =>
    `[${Array.from(bytes).join(', ')}]`

const isRecord = (value: unknown): value is Record<string, unknown> =>
    typeof value === 'object' && value !== null && !Array.isArray(value)

/**
 * A `Value`, as the `e` of `Closed.meaning` consumes it.
 *
 * The value directs the emitter, not the codec. A value and its attribute have one kind. `held`
 * changes that kind, and `held` is unemittable anyway.
 */
export const leanValueOf = (value: unknown, at = 'value'): string => {
    if (typeof value === 'string') return `Value.str ${leanString(value)}`
    if (typeof value === 'boolean') return `Value.bool ${value}`
    if (value === null || value === undefined) return 'Value.null'
    if (typeof value === 'number' || typeof value === 'bigint') {
        return refuse(
            at,
            '`Value.num` carries a `WFNumeral`, which is exact, and a JS number is a binary64 float — so writing one down is the rounding this development refused to axiomatize; hand a `DynamoNumber`, which `dynamoNumber` and `decimal` both carry',
        )
    }
    // the record row below would read the `digits` field and emit a `Value.map`, so this row comes first
    if (value instanceof DynamoNumber) {
        return `Value.num (${leanNumeral(value.toString())})`
    }
    if (value instanceof Uint8Array) return `Value.bin ${leanBytes(value)}`
    if (value instanceof Set) {
        const members = [...value]
        const first = members[0]
        if (typeof first === 'string') {
            return `Value.strSet (${leanNonEmptySet(
                members.map((m) => leanString(m)),
                at,
            )})`
        }
        if (first instanceof Uint8Array) {
            return `Value.binSet (${leanNonEmptySet(
                members.map((m) => leanBytes(m)),
                at,
            )})`
        }
        if (first instanceof DynamoNumber) {
            return `Value.numSet (${leanNonEmptySet(
                members.map((m) => `(${leanNumeral(m.toString())})`),
                at,
            )})`
        }
        if (typeof first === 'number') {
            return refuse(
                at,
                '`Value.numSet` is a set of `WFNumeral`, and a JS number is a binary64 float — hand a set of `DynamoNumber`',
            )
        }
        return refuse(
            at,
            'an empty set, or one whose element kind is not S, N or B',
        )
    }
    if (Array.isArray(value)) {
        return `Value.arr [${value
            .map((element, index) => leanValueOf(element, `${at}[${index}]`))
            .join(', ')}]`
    }
    if (isRecord(value)) {
        // an absent optional field is a missing name, not `null`: `null` would test another vector
        const names = Object.keys(value).filter(
            (name) => value[name] !== undefined,
        )
        return `Value.map ${leanFinset(names)} (${leanKeyFunction(
            names.map(
                (name) =>
                    [
                        leanString(name),
                        leanValueOf(value[name], `${at}.${name}`),
                    ] as const,
            ),
        )})`
    }
    return refuse(at, `no Value for a ${typeof value}`)
}

/** A numeral. Lean discharges its well-formedness by `decide` at the written text. */
const leanNumeral = (numeral: string): string =>
    `WFNumeral.of ${leanString(numeral)}`

const numeralText = /WFNumeral\.of "[^"\\]*"/g

/**
 * A module decides each numeral once. Each distinct numeral is one `def` after `namespace Calculus`,
 * and each occurrence names that `def`.
 */
const leanNumeralsOnce = (module: string): string => {
    const names = new Map<string, string>()
    const named = module.replace(numeralText, (text) => {
        const known = names.get(text)
        if (known !== undefined) return known
        const made = `numeral${names.size}`
        names.set(text, made)
        return made
    })
    if (names.size === 0) return module
    const head = 'namespace Calculus\n'
    const at = named.indexOf(head)
    if (at < 0) {
        return refuse(
            'module',
            'a module that writes a numeral opens `namespace Calculus`, where the numerals are stated',
        )
    }
    const cut = at + head.length
    const defs = [...names].map(
        ([text, name]) => `def ${name} : WFNumeral := ${text}`,
    )
    return `${named.slice(0, cut)}
/-! Each numeral of this module, decided once. -/
${defs.join('\n')}
${named.slice(cut)}`
}

/** Each module checks its theorems in its last command. No module imports a generated file. */
const leanModule = (module: string): string =>
    `${leanNumeralsOnce(module)}\n#assert_axioms_module\n`

/** A numeral that the grammar refuses makes a file that will not elaborate, not a false theorem. */
export const leanAttrOf = (
    attribute: AttributeValue,
    at = 'attribute',
): string => {
    switch (true) {
        case attribute.S !== undefined:
            return `Attr.s ${leanString(attribute.S)}`
        case attribute.N !== undefined:
            return `Attr.n (${leanNumeral(attribute.N)})`
        case attribute.B !== undefined:
            return `Attr.b ${leanBytes(attribute.B)}`
        case attribute.BOOL !== undefined:
            return `Attr.bool ${attribute.BOOL}`
        case attribute.NULL !== undefined:
            return 'Attr.null'
        case attribute.SS !== undefined:
            return `Attr.ss (${leanNonEmptySet(attribute.SS.map(leanString), at)})`
        case attribute.NS !== undefined:
            return `Attr.ns (${leanNonEmptySet(
                attribute.NS.map((n) => `(${leanNumeral(n)})`),
                at,
            )})`
        case attribute.BS !== undefined:
            return `Attr.bs (${leanNonEmptySet(attribute.BS.map(leanBytes), at)})`
        case attribute.L !== undefined:
            return `Attr.l [${attribute.L.map((element, index) =>
                leanAttrOf(element, `${at}[${index}]`),
            ).join(', ')}]`
        case attribute.M !== undefined: {
            return `Attr.m ${leanFinset(Object.keys(attribute.M))} (${leanKeyFunction(
                Object.entries(attribute.M).map(
                    ([name, one]) =>
                        [
                            leanString(name),
                            leanAttrOf(one, `${at}.${name}`),
                        ] as const,
                ),
            )})`
        }
        default:
            return refuse(at, 'an attribute carrying no member')
    }
}

/**
 * A `refine` predicate the model can name, and the Lean expression that names it.
 *
 * Recognition is by reference, not by `Function.prototype.toString`: a minifier or a refactor changes
 * the text and keeps the meaning. The registry holds two predicates, because `isNumeral` and
 * `isStoredNumeral` are the only exported functions that stand in a predicate position.
 *
 * The correspondence holds on string values only. `isStoredNumeral(['1'])` is `true` through
 * `RegExp.test`, and the printed predicate at `Value.arr` is `false`. `writesOnlyStrings`
 * confines the emission to terms that write strings.
 */
type ShippedPredicate = {
    readonly lean: string
    readonly what: string
}

const shippedPredicates: ReadonlyMap<unknown, ShippedPredicate> = new Map<
    unknown,
    ShippedPredicate
>([
    [
        isStoredNumeral,
        {
            lean: '(fun v => match v with | .str s => Numeral.Stored s | _ => false)',
            what: '`isStoredNumeral`, which is `Numeral.Stored` at the text carrier',
        },
    ],
    [
        isNumeral,
        {
            lean: '(fun v => match v with | .str s => Numeral.WF s | _ => false)',
            what: '`isNumeral`, which is `Numeral.WF` at the text carrier',
        },
    ],
])

/**
 * Whether every value this term writes is a `Value.str`.
 *
 * The test reads `occV`, not `member`: a written attribute `S` is not a string value, and `held`
 * is the counterexample.
 */
const writesOnlyStrings = (t: Term): boolean => {
    const slots = occV(t)
    return slots.length > 0 && slots.every((slot) => slot === 'string')
}

type Bound = {
    readonly closures: Map<unknown, string>
    readonly adapters: Map<unknown, string>
    /** A fixed function stands in for each closure, so the term keeps the shape of its twin. */
    readonly standIn?: boolean
}

type Cursor = {
    readonly bound?: Bound | undefined
    readonly placed: Placed
}

/**
 * `form`: a closed codec is one ordered scope. A graph is one flat system, with no order on its entries.
 * `entries`: the entries that a position above every guard names.
 * `children`: the entry of each child of a container, in a closed codec.
 * `down`: the position is a child of a container.
 * `guarded`: set below a guard. `wall`: set below a wall.
 */
type Placed = {
    readonly form: 'closed' | 'graph'
    readonly entries: ReadonlyMap<Term, number>
    readonly children: ReadonlyMap<Term, number>
    readonly index: number
    readonly top: boolean
    readonly down: boolean
    readonly guarded: boolean
    readonly wall: boolean
}

/** The namespace of the builders: the scoped builders where the printer prints a closed codec, and the flat builders where it prints a graph or a closed term below a wall. */
const pre = (scope: Cursor): string =>
    scope.placed.form === 'graph' || scope.placed.wall
        ? 'Scoped.Graph.'
        : 'Scoped.'

/** The cursor below the children of `t`, by the class of `t` on the path of a recursion. */
const below = (scope: Cursor, t: Term): Cursor => {
    const kind = recursionClass(t)
    return {
        ...scope,
        placed: {
            ...scope.placed,
            down: kind === 'guard',
            guarded: scope.placed.guarded || kind === 'guard',
            wall: scope.placed.wall || kind === 'wall',
        },
    }
}

/** The empty prefix names an adapter's generator, as `caller 0`. */
const boundName = (
    names: Map<unknown, string>,
    fn: unknown,
    prefix: string,
): string => {
    const known = names.get(fn)
    if (known !== undefined) return known
    const made = `${prefix}${names.size}`
    names.set(fn, made)
    return made
}

/** `decimalText` for the pair the model names, and `caller n` for every other pair. The index `n` is the name of the pair in `adapters`. */
const leanGenerator = (
    t: TermNode<'held'>,
    adapters: Map<unknown, string>,
): string =>
    t.via === 'decimalText'
        ? '.decimalText'
        : `.caller ${boundName(adapters, namesOnePair(t.via) ? t.via : t.f, '')}`

/**
 * The kernel decides the goal through `kernel_rfl%` of `Calculus.Bridge.Vectors`. `decide` refuses
 * a goal with a free variable, so a quantified goal closes by `kernel_rfl%` on the equation.
 */
const closing = (binders: string): string =>
    binders === '' ? 'of_decide_eq_true kernel_rfl%' : 'kernel_rfl%'

/** The binders of a quantified theorem, or nothing where the vector binds no function. */
const leanBinders = (bound: Bound): string => {
    const group = (names: Map<unknown, string>, type: string): string[] =>
        names.size === 0 ? [] : [`(${[...names.values()].join(' ')} : ${type})`]
    return [...group(bound.closures, 'Value → Bool')].join(' ')
}

/**
 * A closed codec, printed as one flat scope.
 *
 * A cycle comes after each cycle it reaches, so an entry reads an earlier cycle above every guard,
 * and the scope needs no constant. The top of each entry states its indices, because the elaborator
 * needs them before it reads a list of options.
 */
export const leanClosedOf = (
    declared: ObjectSlot,
    at = 'codec',
    bound?: Bound,
): string => {
    const def = defOf(declared)
    if (def.kind === 'field') {
        return refuse(
            at,
            'a *field*, not a term — `optional`/`fill` denote `Field`, and no `Term` position accepts one',
        )
    }
    return leanClosedOfTerm(def, at, bound)
}

/** The closed codec of a term, as `leanClosedOf` prints it. */
export const leanClosedOfTerm = (
    def: Term,
    at: string,
    bound?: Bound,
): string => closedPrint(def, at, bound).text

type ClosedPrint = {
    readonly text: string
    readonly entries: ReadonlyMap<Term, number>
    readonly children: ReadonlyMap<Term, number>
    readonly root: number
}

const closedPrint = (def: Term, at: string, bound?: Bound): ClosedPrint => {
    const flat = flatOf(def)
    if (flat.kind === 'refused') return refuse(at, flat.reason)
    const { scope, entries, children } = scopePrint(flat, at, bound)
    return {
        text: `(⟨${scope}, ${flat.root}⟩ : Closed)`,
        entries,
        children,
        root: flat.root,
    }
}

/** A node that both options hold prints once. */
const leanSharedOf = (
    left: AnyCodec,
    right: AnyCodec,
    at: string,
    bound?: Bound,
): string => {
    const flat = sharedFlatOf(left.def, right.def)
    if (flat.kind === 'refused') return refuse(at, flat.reason)
    return `(⟨${scopePrint(flat, at, bound).scope}, ${flat.root}, ${flat.other}⟩ : Closed.Shared)`
}

/**
 * The last arm refutes each index past the entries. The elaborator does not find a match on `Fin n`
 * exhaustive from sixteen literal arms up.
 */
const scopePrint = (flat: FlatScope, at: string, bound?: Bound) => {
    const entries = flat.cycles
    const children = flat.index
    const arms = flat.bodies
        .map((t, index) => {
            const body = leanTermOfTerm(t, at, {
                bound,
                placed: {
                    form: 'closed',
                    entries,
                    children,
                    index,
                    top: true,
                    down: false,
                    guarded: false,
                    wall: false,
                },
            })
            return `| ⟨${index}, _⟩ => (${body} : Scoped.Term ${flat.bodies.length} ${index})`
        })
        .join(' ')
    return {
        scope: `${flat.bodies.length}, (fun i => match i with ${arms} | ⟨_ + ${flat.bodies.length}, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left _ _)))`,
        entries,
        children,
    }
}

/**
 * One flat system over the term container, for the guard rows. Each cycle point of the term graph is
 * an entry: each entry of each cycle, a `ref` of a cycle of `ref`s, and the root. The graph has no
 * order on its entries, so the graph guard decides a codec with no scoped form.
 */
export const leanGraphOf = (
    declared: ObjectSlot,
    at = 'codec',
    bound?: Bound,
): string => {
    const def = defOf(declared)
    if (def.kind === 'field') {
        return refuse(
            at,
            'a *field*, not a term — `optional`/`fill` denote `Field`, and no `Term` position accepts one',
        )
    }
    return leanGraphOfTerm(def, at, bound)
}

const leanGraphOfTerm = (def: Term, at: string, bound?: Bound): string => {
    const points: Term[] = []
    for (const { members, keys } of componentsOf([def])) {
        const [first] = members
        if (keys.size > 0) points.push(...keys.keys())
        else if (first !== undefined) points.push(first)
    }
    if (!points.includes(def)) points.push(def)
    const entries = new Map<Term, number>(points.map((t, index) => [t, index]))
    const arms = points
        .map((t, index) => {
            const body = leanTermOfTerm(t, at, {
                bound,
                placed: {
                    form: 'graph',
                    entries,
                    children: entries,
                    index,
                    top: true,
                    down: false,
                    guarded: false,
                    wall: false,
                },
            })
            return `| ⟨${index}, _⟩ => (${body} : Scoped.Graph.Term ${points.length})`
        })
        .join(' ')
    return `(⟨${points.length}, fun i => match i with ${arms}⟩ : Graph)`
}

const leanMeaningOf = (
    declared: ObjectSlot,
    at: string,
    bound?: Bound,
): string =>
    `(Closed.meaning (libTable noCallers) ${leanClosedOf(declared, at, bound)})`

/** Factored out because `inL k ls` takes the same two arguments as `Term.literal`. */
const leanAlternative = (base: Literal['base'], one: unknown): string => {
    if (base === 'number') {
        return `(WFNumeral.of ${leanString(String(one))})`
    }
    return base === 'boolean'
        ? String(one)
        : base === 'binary'
          ? leanBytes(one as Uint8Array)
          : leanString(one as string)
}

const leanLiteral = (literal: Literal): string =>
    `GroundKind.${literal.base} ${leanAlternative(literal.base, literal.v)}`

/** The predicate is parenthesised, because `Term.refine` takes its second argument juxtaposed. */
const leanPredicate = (q: Refinement, at: string, bound?: Bound): string => {
    // recognition is by reference, so a reimplemented predicate is refused, not emitted
    const known = shippedPredicates.get(q.is)
    // a caller's closure in a quantified vector is a variable of the theorem
    if (!known && bound)
        return bound.standIn
            ? '(Pred.closure (fun _ => true))'
            : `(Pred.closure ${boundName(bound.closures, q.is, 'q')})`
    if (!known) {
        return refuse(
            at,
            `\`Pred.closure\` carries \`q : Value → Bool\`, and this predicate is not one this library ships: it is the caller's closure for ${JSON.stringify(q.what)}, a JS closure. A quantified verdict binds it as a variable, and no evaluation vector prints one. The model names two predicates that this library ships, \`isNumeral\` and \`isStoredNumeral\` from \`src/codec/attribute.ts\`, passed by reference`,
        )
    }
    return `(Pred.closure ${known.lean})`
}

const leanBodyOf = (body: Body, at: string, scope: Cursor): string => {
    const declared = Object.entries(body.fields)
    const names = declared.map(([name]) => name)
    const fields = leanKeyFunction(
        declared.map(
            ([name, field]) =>
                [
                    leanString(name),
                    leanSlotOf(field, `${at}.${name}`, scope),
                ] as const,
        ),
    )
    // the open block is the term that every undeclared name holds
    const rest = body.rest
    const restTerm =
        rest === undefined
            ? 'none'
            : `(some (${leanTermOfTerm(rest, `${at}.rest`, scope)}))`
    return `(${pre(scope)}Body.mk ${leanFinset(names)} (${fields}) ${restTerm})`
}

const leanTermOfTerm = (t: Term, at: string, scope: Cursor): string =>
    leanPlaced(t, at, scope, scope.placed)

const leanPlaced = (
    t: Term,
    at: string,
    scope: Cursor,
    placed: Placed,
): string => {
    if (placed.form === 'closed' && placed.down && !placed.wall) {
        const child = placed.children.get(t)
        if (child !== undefined) return `${child}`
        if (t.kind !== 'ref')
            throw new Error(
                'the flat scope holds no entry for a child of a container: flatOf missed the child',
            )
        const target = targetOf(t)
        if (target === undefined)
            return refuse(
                at,
                'an open fragment: a thunk names a codec not yet declared, so the term has no scoped form',
            )
        return leanPlaced(target, at, scope, placed)
    }
    const entry = placed.entries.get(t)
    if (entry !== undefined && !placed.top && placed.form === 'graph')
        return `Scoped.Graph.Term.ref ${entry}`
    if (entry !== undefined && !placed.top) {
        if (placed.wall)
            return refuse(
                at,
                `${cycleReason.wall}, so the term has no scoped form`,
            )
        if (!placed.guarded && entry >= placed.index)
            return refuse(
                at,
                `${cycleReason.unguarded}, so the term has no scoped form`,
            )
        return `Scoped.Term.ref ${entry}`
    }
    return leanTermCore(t, at, {
        ...scope,
        placed: { ...placed, top: false, down: false },
    })
}

/**
 * A term that has no Lean expression throws `LeanUnemittable`. A term that is fine, and that no
 * value can fill, is a refusal vector, not a throw.
 */
const leanTermCore = (t: Term, at: string, scope: Cursor): string => {
    switch (t.kind) {
        case 'prim':
            return t.v === undefined
                ? `${pre(scope)}Term.${t.base}`
                : `${pre(scope)}Term.literal ${leanLiteral(t)}`
        case 'set':
            return `${pre(scope)}Term.set (${leanTermOfTerm(t.elem, `${at}.elem`, below(scope, t))})`
        // a shape that `Term.array` or `Term.tuple` spells keeps that spelling, so committed vectors do not change
        case 'list': {
            const inner = below(scope, t)
            const positions = (
                ts: readonly Term[],
                part: (index: number) => string,
            ) =>
                ts
                    .map((element, index) =>
                        leanTermOfTerm(element, part(index), inner),
                    )
                    .join(', ')
            const spread = t.spread
            if (t.suf.length === 0) {
                if (t.pre.length === 0 && spread)
                    return `${pre(scope)}Term.array (${leanTermOfTerm(spread, `${at}.element`, inner)})`
                const tail = spread
                    ? `(some (${leanTermOfTerm(spread, `${at}.tail`, inner)}))`
                    : 'none'
                return `${pre(scope)}Term.tuple [${positions(t.pre, (index) => `${at}[${index}]`)}] ${tail}`
            }
            const middle = spread
                ? `(some (${leanTermOfTerm(spread, `${at}.spread`, inner)}))`
                : 'none'
            return `${pre(scope)}Term.list [${positions(t.pre, (index) => `${at}[${index}]`)}] ${middle} [${positions(t.suf, (index) => `${at}.suffix[${index}]`)}]`
        }
        case 'object': {
            return `${pre(scope)}Term.object ${leanBodyOf(t.body, at, below(scope, t))}`
        }
        case 'never':
            return `${pre(scope)}Term.never`
        case 'union':
            return `${pre(scope)}Term.union [${t.options
                .map((variant, index) =>
                    leanTermOfTerm(variant, `${at}[${index}]`, scope),
                )
                .join(', ')}]`
        // The model's `opaq` is the exact codec: its number option is `numberCodec`, so it is this total term.
        case 'opaq':
            return `${pre(scope)}Term.opaq`
        case 'ref': {
            const target = targetOf(t)
            if (target === undefined)
                return refuse(
                    at,
                    'an open fragment: a thunk names a codec not yet declared, so the term has no scoped form',
                )
            return leanTermOfTerm(target, `${at}.inner`, scope)
        }
        // the side condition covers a shipped predicate only: a caller's closure is a variable, and the
        // shipped predicates take a `string` where JavaScript coerces other values
        case 'refine': {
            const q = leanPredicate(t.q, at, scope.bound)
            if (shippedPredicates.has(t.q.is) && !writesOnlyStrings(t.inner)) {
                return refuse(
                    at,
                    `${shippedPredicates.get(t.q.is)?.what ?? 'this predicate'} decides a *string*, and this refinement's inner term writes values that are not strings — where JavaScript would coerce and the model would not, so the two predicates would part company`,
                )
            }
            // the stored predicate is the top of the store universe: the truth, which is `()`
            return `${pre(scope)}Term.refine (${leanTermOfTerm(t.inner, `${at}.inner`, scope)}) ${q} ()`
        }
        // `decimal` prints by name: refusing every `held` would refuse every decimal vector.
        // The store names no generator, so `held` prints at the caller side `false`, with no stored outer and no stored word.
        case 'held':
            return t.via === 'decimalText' || scope.bound
                ? `(${pre(scope)}Term.held false (${leanTermOfTerm(t.inner, at, below(scope, t))}) (${leanTermOfTerm(t.outer, at, below(scope, t))}) (${leanGenerator(t, scope.bound?.adapters ?? new Map())}, false) [])`
                : refuse(
                      at,
                      "`Term.held` carries a word of adapter generators, and a table gives each generator two `Value → Value` functions: a quantified verdict binds an adapter that the model does not name as a generator `caller n`, and no evaluation vector prints one. An evaluation vector would have to run the adapter: a caller's closure has no name in the model, and a float adapter's content is binary64 rounding, the host axiom this development deleted. The model names one generator that this library ships, `decimalText`, whose pair is `numeralOfStoredText`/`textOfNumeral`",
                  )
        case 'legacy':
            // the older term holds the current type, which the model writes as the reader `none`
            return `(${pre(scope)}Term.legacyFrom (${leanTermOfTerm(t.inner, at, below(scope, t))}) (${leanTermOfTerm(t.from, at, below(scope, t))}))`
    }
}

const leanSlotOf = (field: TermField, at: string, scope: Cursor): string => {
    switch (field.mark) {
        case 'optional':
            return `${pre(scope)}ObjectSlot.optional (${leanTermOfTerm(field.def, at, scope)})`
        case 'fill':
            return `${pre(scope)}ObjectSlot.fill (${leanTermOfTerm(field.def, at, scope)}) (${leanValueOf(field.v, at)})`
        case 'req':
            return `${pre(scope)}ObjectSlot.req (${leanTermOfTerm(field.def, at, scope)})`
        // `Value` has no `undefined`, so `{ k: undefined }` and `{}` are one `Value`: `optional` is exact
        case 'undefinable':
            return `${pre(scope)}ObjectSlot.optional (${leanTermOfTerm(field.def, at, scope)})`
    }
}

/**
 * `'check'` is the default. Its fuel `n` reduces in the kernel, and `Calculus.Bridge.Vectors` gives
 * the `check_same` and `check_differ` lemmas. A negative vector needs `check`.
 *
 * `'equation'` diverges on maps: `Attr.m` holds a function, so `isDefEq` runs to the heartbeat limit.
 */
type Protocol = 'equation' | 'check'

export type Vector = {
    readonly name: string
    readonly codec: AnyCodec
    readonly value: unknown
}

/** A name that Lean rejects loses the whole file, so the name keeps the safe characters. */
const leanIdent = (name: string): string => {
    const cleaned = name.replace(/[^A-Za-z0-9_]/g, '_')
    return /^[A-Za-z_]/.test(cleaned) ? cleaned : `v_${cleaned}`
}

/**
 * One vector, as a Lean `theorem`. The attribute comes from running `encodeAny`, not from the caller,
 * so a constructor change that alters the attribute stops the Lean file from compiling.
 *
 * A value that `encodeAny` refuses throws here. A refusal vector is `leanRefusal`.
 */
export const leanVector = (
    { name, codec, value }: Vector,
    protocol: Protocol = 'check',
): string => {
    const meaning = leanMeaningOf(codec, name)
    const attribute = orThrow(encodeAny(codec, value))
    const head = [`/-- \`${name}\` -/`, `theorem ${leanIdent(name)} :`]
    const guard = recursive(codec)
        ? `\n\n${leanGuard({ name: `${name}__guarded`, codec, guarded: true })}`
        : ''
    const vector =
        protocol === 'equation'
            ? [
                  ...head,
                  `    ${meaning}.e`,
                  `      (${leanValueOf(value, name)})`,
                  `    = some (${leanAttrOf(attribute, name)}) := by`,
                  '  vector',
              ].join('\n')
            : [
                  ...head,
                  `    check ${fuelFor(attribute)}`,
                  `      (${meaning}.e`,
                  `        (${leanValueOf(value, name)}))`,
                  `      (some (${leanAttrOf(attribute, name)})) = .same := kernel_rfl%`,
              ].join('\n')
    return `${vector}${guard}`
}

const recursive = (codec: AnyCodec): boolean => {
    const def = defOf(codec)
    return def.kind !== 'field' && componentsOf([def]).length > 0
}

/** A `ref` that names its own term reads its own input, so the guard refuses it. */
export type Guard = {
    readonly name: string
    readonly codec: AnyCodec
    readonly guarded: boolean
}

export const leanGuard = ({ name, codec, guarded }: Guard): string =>
    [
        `/-- \`${name}\` — the model's guard ${guarded ? 'accepts' : 'refuses'} this term -/`,
        `theorem ${leanIdent(name)} :`,
        `    (${leanGraphOf(codec, name)}).guarded = ${guarded} := kernel_rfl%`,
    ].join('\n')

/** A refusal's answer is `none`, which carries no payload, so the kernel reduces it at map-shaped codecs. */
export type Refusal = {
    readonly name: string
    readonly codec: AnyCodec
    readonly value: unknown
}

/**
 * The `src/` side of a refusal is checked here, not emitted. A refusal for an admitted value would be
 * a green theorem over a real divergence, so this throws.
 */
const leanRefusal = ({ name, codec, value }: Refusal): string => {
    refusedBoth(name, codec, value)
    return [
        `/-- \`${name}\` — refused on both sides -/`,
        `theorem ${leanIdent(name)} :`,
        `    ${leanMeaningOf(codec, name)}.e`,
        `      (${leanValueOf(value, name)}) = none := kernel_rfl%`,
    ].join('\n')
}

const refusedBoth = (name: string, codec: AnyCodec, value: unknown): void => {
    if (accepts(codec, value)) {
        throw new LeanUnemittable(
            name,
            'this codec admits this value, so a refusal vector about it would assert the model refuses what `src/` writes — pass it as a `Vector` instead',
        )
    }
}

/**
 * The model's decision of a pair is `Closed.compatPair`, and `Closed.compatPair_sound` gives the
 * agreement at the host and at the dual. The model has no theorem of incompatibility, except the
 * witnesses `Closed.not_agree_flip` and `Closed.not_agree_shout`.
 */
export type Separation = {
    readonly name: string
    readonly left: AnyCodec
    readonly right: AnyCodec
}

/**
 * The emitter refuses a pair that the host accepts on no warrant that the model proves. Where the
 * union decision disagrees with the guard or with `agrees`, no form states the host, so the emitter
 * refuses the pair.
 */
type SeparationForm = 'accepted' | 'acceptedShared' | 'refused' | 'guardRefused'

export const separationForm = ({
    name,
    left,
    right,
}: Separation): SeparationForm => {
    const guarded = [left, right].every(
        (option) => recursionRefusal(option.def) === undefined,
    )
    // `union` throws the judgment of its node, so the judgment of the node is the refusal of the pair
    const joined = unionNodeOf([left.def, right.def])
    const declared = judge(joined, true) === undefined ? joined : undefined
    // an open fragment decides at the scope that binds each name, so the pair holds no host decision
    if (declared !== undefined && openRefusal(declared) !== undefined) {
        return refuse(
            name,
            'the union reads a `ref` that no scope binds, so the host decides the pair at the scope',
        )
    }
    if (declared === undefined) {
        if (!guarded) return 'guardRefused'
        return agrees(left.def, right.def)
            ? refuse(
                  name,
                  '`src/` refuses this pair at compatibility, and `agrees` accepts it: no form states the host',
              )
            : 'refused'
    }
    if (!guarded) {
        return refuse(
            name,
            '`src/` accepts this pair, and its guard refuses an option: no form states the host',
        )
    }
    if (agreesApart(left.def, right.def)) return 'accepted'
    // two options that share a node are one scope, so the shared decision accepts where two scopes refuse
    return agrees(left.def, right.def)
        ? 'acceptedShared'
        : refuse(
              name,
              '`src/` accepts this pair on no warrant that the model proves: the decision refuses it',
          )
}

/** No union reads a refused term, so no `Separation` states the guard on it. This vector states that guard alone. */
export type FormerGuard = {
    readonly name: string
    readonly term: Term
}

export const leanFormerGuard = ({ name, term }: FormerGuard): string => {
    // a `ref` can name a codec declared later, so the host may accept the term now: then the vector is false
    if (recursionRefusal(term) === undefined) {
        return refuse(
            name,
            "the host's guard accepts this term now, so a vector that the model's guard refuses it states no host refusal",
        )
    }
    const bound: Bound = {
        closures: new Map(),
        adapters: new Map(),
    }
    const printed = leanGraphOfTerm(term, name, bound)
    const binders = leanBinders(bound)
    return [
        `/-- \`${name}\` — a former refuses this term; the graph guard refuses its graph too -/`,
        `theorem ${leanIdent(name)}${binders === '' ? '' : ` ${binders}`} :`,
        `    ${printed}.guarded = false :=`,
        `  ${closing(binders)}`,
    ].join('\n')
}

/** Generated at gate time and never committed. */
export const leanFormerGuardModule = (guards: readonly FormerGuard[]): string =>
    leanModule(`import Calculus.Bridge.Vectors
import Calculus.Dynamo.Lang.Store

/-!
# Guard verdicts on refused terms

**Generated — do not edit.** One theorem per term that a former of \`src/\` refused at its guard.
The model's guard refuses the term too. See \`src/codec/lean/lean.ts\`'s \`FormerGuard\`.
-/

set_option linter.unusedVariables false

namespace Calculus

${guards.map(leanFormerGuard).join('\n\n')}

end Calculus
`)

/**
 * `decode` validates, where `encode` trusts the type of its argument. This verdict guards the model
 * of `decode`: a port of `Closed.AdmA` would describe the same thing twice. The kernel unfolds
 * `Closed.AdmA`, so elaboration is the test.
 */
export type ReadVerdict = {
    readonly name: string
    readonly codec: AnyCodec
    readonly attribute: AttributeValue
}

/**
 * `Calculus.Closed.disjoint` and `disjoint` are one function stated twice, so each pair checks both.
 * The raw terms and the views are asserted apart, because a raw `held` is disjoint from the bottom
 * alone.
 */
export type DisjointPair = {
    readonly name: string
    readonly left: AnyCodec
    readonly right: AnyCodec
}

const disjointAnswers = ({
    name,
    left,
    right,
}: DisjointPair): readonly [boolean, boolean] => {
    const one = defOf(left)
    const other = defOf(right)
    if (one.kind === 'field' || other.kind === 'field') {
        throw new LeanUnemittable(
            name,
            'a *field*, not a term — no `Term` position accepts one, so the test has no pair to state',
        )
    }
    return [disjoint(one, other), viewsDisjoint(one, other)]
}

type RowTerms = {
    readonly l: string
    readonly r: string
}

/**
 * One `def` per distinct term. Two pairs that print one shape share one `def`. One caller function
 * is one argument in both terms of a pair.
 */
export const leanShapes = (
    argument: () => string,
): {
    readonly pair: (
        left: AnyCodec,
        right: AnyCodec,
        at: string,
        printer: Printer,
    ) => RowTerms
    readonly shared: (left: AnyCodec, right: AnyCodec, at: string) => string
    readonly row: (
        pin: Pin | undefined,
        printer: Printer,
    ) => (codec: AnyCodec, at: string) => string
    readonly closed: (printed: string, printer: Printer) => string
    /** A closed codec and a closed term in one session, so one closure is one argument of both. */
    readonly closedPair: (left: AnyCodec, right: Term, at: string) => RowTerms
    readonly defs: () => string
    /** Expands each shared term, so the row text holds no index of the file. */
    readonly canonical: (row: string) => string
} => {
    const names = new Map<string, string>()
    const defs: string[] = []
    const nameOf = (printed: string, binders: string, type: string): string => {
        const known = names.get(printed)
        if (known !== undefined) return known
        const name = `t${names.size}`
        names.set(printed, name)
        defs.push(
            `def ${name}${binders === '' ? '' : ` ${binders}`} : ${type} := ${printed}`,
        )
        return name
    }
    const session = (pin: Pin = (_, made) => made) => {
        const adapters = new Map<unknown, string>()
        const given = new Map<unknown, string>()
        const argumentOf = (fn: unknown) => {
            const known = given.get(fn)
            if (known !== undefined) return known
            const made = pin(fn, argument())
            given.set(fn, made)
            return made
        }
        return (print: (bound: Bound) => string, type: string): string => {
            const bound: Bound = {
                closures: new Map(),
                adapters,
            }
            const printed = print(bound)
            const name = nameOf(printed, leanBinders(bound), type)
            // the same order as `leanBinders`
            const applied = [...bound.closures.keys()].map(argumentOf)
            return applied.length === 0
                ? name
                : `(${name} ${applied.join(' ')})`
        }
    }
    const row = (pin: Pin | undefined, printer: Printer) => {
        const apply = session(pin)
        return (codec: AnyCodec, at: string): string =>
            apply(
                (bound) => printers[printer].print(codec, at, bound),
                printers[printer].type,
            )
    }
    const pair = (
        left: AnyCodec,
        right: AnyCodec,
        at: string,
        printer: Printer,
    ): RowTerms => {
        const one = row(undefined, printer)
        const l = one(left, at)
        const r = one(right, at)
        return { l, r }
    }
    const shared = (left: AnyCodec, right: AnyCodec, at: string): string =>
        session()(
            (bound) => leanSharedOf(left, right, at, bound),
            'Closed.Shared',
        )
    return {
        pair,
        shared,
        row,
        closed: (printed, printer) =>
            nameOf(printed, '', printers[printer].type),
        closedPair: (left, right, at) => {
            const apply = session()
            return {
                l: apply((bound) => leanClosedOf(left, at, bound), 'Closed'),
                r: apply(
                    (bound) => leanClosedOfTerm(right, at, bound),
                    'Closed',
                ),
            }
        },
        defs: () => defs.join('\n'),
        canonical: (row) => {
            const printed = new Map(
                [...names].map(([text, name]) => [name, text]),
            )
            const expand = (text: string): string =>
                text.replace(/\bt\d+\b/g, (name) =>
                    digest(expand(printed.get(name) ?? name)),
                )
            return expand(row)
        },
    }
}

const printers = {
    closed: { type: 'Closed', print: leanClosedOf },
    graph: { type: 'Graph', print: leanGraphOf },
} as const

type Printer = keyof typeof printers

/** A pin wraps the argument, so the `def` stays the shape and the row carries the pin. */
type Pin = (fn: unknown, made: string) => string

type Shapes = ReturnType<typeof leanShapes>

/** One list of a whole file exceeds `maxRecDepth`. */
const rowsPerList = 100
const leanMaxRecDepth = 20000
const pathsMaxRecDepth = 8192
const leanMaxHeartbeats = 1000000

const listsOf = <T>(rows: readonly T[]): readonly (readonly T[])[] =>
    Array.from({ length: Math.ceil(rows.length / rowsPerList) }, (_, i) =>
        rows.slice(i * rowsPerList, (i + 1) * rowsPerList),
    )

const rowBinders = '(κ : Callers) (π : Nat → Value → Bool)'

/** Two closures never share an index, so the row theorem quantifies each closure once. */
const kernelShapes = () => {
    let closures = 0
    return leanShapes(() => `(π ${closures++})`)
}

const leanRowList = (
    name: string,
    type: string,
    rows: readonly Row<string>[],
    ok: string,
): string =>
    [
        `def ${name} ${rowBinders} : List (String × ${type}) := [`,
        `  ${rows.map((one) => `(${leanString(one.name)}, ${one.row})`).join(',\n  ')}]`,
        '',
        `theorem ${name}_check ${rowBinders} :`,
        `    failing ${ok} (${name} κ π) = [] := kernel_rfl%`,
    ].join('\n')

/**
 * One `#eval` prints each failing row, at one instance: each caller pair is the identity, each
 * predicate answers `true`. The kernel theorem of each list reads the same `failing`.
 */
const leanDiagnostic = (
    lists: readonly { readonly name: string; readonly ok: string }[],
): string =>
    lists.length === 0
        ? ''
        : `#eval ([${lists
              .map(
                  ({ name, ok }) =>
                      `failing ${ok} (${name} noCallers (fun _ _ => true))`,
              )
              .join(',\n  ')}].flatten).forM IO.println`

type Subject = 'pool' | 'corpus'

const unitOf = { pool: 'pair', corpus: 'vector' } as const satisfies Record<
    Subject,
    string
>

const rowForm = (
    subject: Subject,
) => `Each distinct term is one \`def\`, and a caller's function of the term is a parameter of the \`def\`.
A row applies the \`def\` to \`π n\`, and each closure of each ${unitOf[subject]} has an index of its own. A row reads a
caller's adapter \`caller n\` through the table \`libTable κ\`, and \`κ\` is a variable of each list.
A row is the name of its ${unitOf[subject]}, then the data. A row with the text of an earlier row of its form
states no new proposition, so the file drops the row. A list holds ${rowsPerList} rows, and the kernel decides
\`failing ok rows = []\` for the comparator \`ok\` of each list by \`kernel_rfl%\`. The last \`#eval\` prints
\`failing ok rows\` of each list at one instance of the caller functions, so the file names each failing
${unitOf[subject]}, and prints nothing when each row passes.`

type RowForm = { readonly type: string; readonly ok: string }

/** A hash of a text, as 14 hex digits: the name of a row by its proposition. */
const digest = (text: string): string => {
    let h1 = 0xdeadbeef
    let h2 = 0x41c6ce57
    for (let i = 0; i < text.length; i++) {
        const c = text.charCodeAt(i)
        h1 = Math.imul(h1 ^ c, 2654435761)
        h2 = Math.imul(h2 ^ c, 1597334677)
    }
    h1 =
        Math.imul(h1 ^ (h1 >>> 16), 2246822507) ^
        Math.imul(h2 ^ (h2 >>> 13), 3266489909)
    h2 =
        Math.imul(h2 ^ (h2 >>> 16), 2246822507) ^
        Math.imul(h1 ^ (h1 >>> 13), 3266489909)
    return (
        (h2 >>> 0).toString(16).padStart(8, '0') +
        (h1 >>> 0).toString(16).padStart(8, '0').slice(2)
    )
}

type Row<F extends string> = {
    readonly name: string
    readonly form: F
    readonly row: string
}

type RowFile<F extends string = string> = {
    readonly forms: Readonly<Record<F, RowForm>>
    readonly rows: (shapes: Shapes) => readonly Row<F>[]
}

const rowLists = <F extends string>(
    file: RowFile<F>,
    shapes: Shapes,
): readonly {
    readonly form: F
    readonly index: number
    readonly rows: readonly Row<F>[]
}[] => {
    // Two rows of one form with one text state one proposition. A row without a caller function is
    // named by its digest, so the name survives a dropped pair. A row with a caller function is never a duplicate.
    const seen = new Set<string>()
    const rows = file
        .rows(shapes)
        .map((one) =>
            /[πκ]/.test(one.row)
                ? one
                : {
                      ...one,
                      name: `${one.form}_${digest(shapes.canonical(one.row))}`,
                  },
        )
        .filter((one) => {
            const key = `${one.form} ${one.row}`
            if (seen.has(key)) return false
            seen.add(key)
            return true
        })
    return (Object.keys(file.forms) as F[]).flatMap((form) =>
        listsOf(rows.filter((one) => one.form === form)).map((list, index) => ({
            form,
            index,
            rows: list,
        })),
    )
}

const kernelLists = <F extends string>(
    file: RowFile<F>,
    shapes: Shapes,
): readonly {
    readonly form: F
    readonly name: string
    readonly ok: string
    readonly text: string
}[] =>
    rowLists(file, shapes).map(({ form, index, rows }) => {
        const name = `${form}${index}`
        const { type, ok } = file.forms[form]
        return { form, name, ok, text: leanRowList(name, type, rows, ok) }
    })

/** Generated at gate time, never committed. */
const leanRowModule = <F extends string>({
    title,
    states,
    checks,
    subject,
    file,
    lift,
}: {
    readonly title: string
    readonly states: string
    readonly checks?: string
    readonly subject: Subject
    readonly file: RowFile<F>
    readonly lift?: (list: {
        readonly form: F
        readonly name: string
    }) => readonly string[]
}): string => {
    const shapes = kernelShapes()
    const lists = kernelLists(file, shapes)
    const printed = lists.map((one) =>
        lift === undefined ? one.text : [one.text, '', ...lift(one)].join('\n'),
    )
    return leanModule(`import Calculus.Bridge.Rows

/-!
# ${title}

**Generated — do not edit.** ${states}

${checks === undefined ? '' : `${checks}\n\n`}${rowForm(subject)}
-/

/-! The emitted key function is total on a membership subtype, so a single-name object binds a
\`k\` it never reads; the binder cannot be \`_\` because a multi-name object reads \`k.1\`. -/
set_option linter.unusedVariables false

namespace Calculus

${shapes.defs()}

${printed.join('\n\n')}

${leanDiagnostic(lists)}

end Calculus
`)
}

export const disjointRows = (
    pairs: readonly DisjointPair[],
): RowFile<'rows'> => ({
    forms: {
        rows: {
            type: '(Closed × Closed × Bool × Bool)',
            ok: 'disjointOk',
        },
    },
    rows: (shapes) =>
        pairs.map((pair) => {
            const [disjointly, views] = disjointAnswers(pair)
            const { l, r } = shapes.pair(
                pair.left,
                pair.right,
                pair.name,
                'closed',
            )
            return {
                name: leanIdent(pair.name),
                form: 'rows',
                row: `(${l}, ${r}, ${disjointly}, ${views})`,
            }
        }),
})

/** Generated at gate time, never committed. */
export const leanDisjointRowModule = (
    pairs: readonly DisjointPair[],
    subject: Subject = 'pool',
): string =>
    leanRowModule({
        title: `Disjointness of the ${subject}, proposed to the model`,
        states: `One row per pair of ${subject} terms: the two closed codecs, the answer
of \`src/\`'s \`disjoint\` on the two terms, and the answer of \`src/\`'s \`viewsDisjoint\` on the two
pairs of views. The checker of a list states that \`Calculus.Closed.disjoint\` and
\`Calculus.Closed.viewsDisjoint\` give the same answers at each row: \`disjointOk_iff\` makes
\`disjointOk\` the two equations.`,
        subject,
        file: disjointRows(pairs),
    })

/** The lemma of `Calculus.Bridge.Rows` lifts each checker to its verdict. */
const separationLists = {
    accepted: {
        type: '(Closed × Closed)',
        ok: 'acceptedOk',
        caller: '',
        verdict: `Alg.Agree .host (p.2.1.meaning (libTable κ)) (p.2.2.meaning (libTable κ)) ∧
      Alg.Agree .dual (p.2.1.meaning (libTable κ)) (p.2.2.meaning (libTable κ))`,
        lift: (list: string) => `accepted_of_rows (${list}_check κ π) κ`,
    },
    acceptedShared: {
        type: 'Closed.Shared',
        ok: 'acceptedSharedOk',
        caller: '',
        verdict: `Alg.Agree .host (p.2.meaning (libTable κ) p.2.left) (p.2.meaning (libTable κ) p.2.right) ∧
      Alg.Agree .dual (p.2.meaning (libTable κ) p.2.left) (p.2.meaning (libTable κ) p.2.right)`,
        lift: (list: string) => `acceptedShared_of_rows (${list}_check κ π) κ`,
    },
    refused: {
        type: '(Closed × Closed)',
        ok: 'refusedOk',
        caller: '',
        verdict: 'p.2.1.compatPair p.2.2 = false',
        lift: (list: string) => `refused_of_rows (${list}_check κ π)`,
    },
    guardRefused: {
        type: '(Graph × Graph)',
        ok: 'guardRefusedOk',
        caller: '',
        verdict: '(p.2.1.guarded && p.2.2.guarded) = false',
        lift: (list: string) => `guardRefused_of_rows (${list}_check κ π)`,
    },
} as const satisfies Record<SeparationForm, unknown>

/**
 * A closed codec exists only for a guarded codec, so a row of closed codecs states the guard by its
 * type. A pair refused at the guard has no closed codec, so its row is two graphs.
 */
export const separationRows = (
    separations: readonly Separation[],
): RowFile<SeparationForm> => ({
    forms: separationLists,
    rows: (shapes) =>
        separations.map((one) => {
            const form = separationForm(one)
            if (form === 'acceptedShared')
                return {
                    name: leanIdent(one.name),
                    form,
                    row: shapes.shared(one.left, one.right, one.name),
                }
            const { l, r } = shapes.pair(
                one.left,
                one.right,
                one.name,
                form === 'guardRefused' ? 'graph' : 'closed',
            )
            return {
                name: leanIdent(one.name),
                form,
                row: `(${l}, ${r})`,
            }
        }),
})

/** Generated at gate time, never committed. */
export const leanSeparationRowModule = (
    separations: readonly Separation[],
    subject: Subject = 'pool',
): string =>
    leanRowModule({
        title: `Declaration verdicts of the ${subject}, both ways`,
        states: `One row per option pair of the ${subject}, in one list per form. A pair
that \`src/\`'s \`union\` accepts holds two closed codecs, which exist only for guarded codecs, and
carries the model's proof that the pair is compatible. A pair that \`src/\` refuses at
compatibility holds two closed codecs and carries \`Closed.compatPair x y = false\`. A pair that
\`src/\` refuses at the guard holds two graphs and carries the guard's refusal. The lemmas of \`Calculus.Bridge.Rows\` lift each checker to the verdict
of each row.`,
        subject,
        file: separationRows(separations),
        lift: ({ form, name }) => {
            const { caller, verdict, lift } = separationLists[form]
            return [
                `theorem ${name}_verdicts ${rowBinders}${caller} :`,
                `    ∀ p ∈ ${name} κ π,`,
                `    ${verdict} :=`,
                `  ${lift(name)}`,
            ]
        },
    })

export type MeetCover = {
    readonly name: string
    /** The leg of the row: the write from the value, or the read of the attribute. */
    readonly leg: 'write' | 'read'
    readonly left: AnyCodec
    readonly right: AnyCodec
    readonly meet: AnyCodec
    readonly value: unknown
    readonly attribute: AttributeValue
}

const meetCoverRows = (
    covers: readonly MeetCover[],
): RowFile<'meetCovers' | 'meetReads'> => ({
    forms: {
        meetCovers: {
            type: '(Nat × Closed × Closed × Closed × Value × Attr)',
            ok: 'meetCoversOk',
        },
        meetReads: {
            type: '(Nat × Closed × Closed × Closed × Value × Attr)',
            ok: 'meetReadsOk',
        },
    },
    rows: (shapes) =>
        covers.map((one) => {
            const [l, r, m] = [one.left, one.right, one.meet].map((codec) =>
                shapes.closed(leanClosedOf(codec, one.name), 'closed'),
            )
            return {
                name: leanIdent(one.name),
                form: one.leg === 'write' ? 'meetCovers' : 'meetReads',
                row: `(${fuelFor(one.attribute)}, ${l}, ${r}, ${m}, ${leanValueOf(one.value, one.name)}, ${leanAttrOf(one.attribute, one.name)})`,
            }
        }),
})

/** Generated at gate time, never committed. */
export const leanMeetCoverModule = (
    covers: readonly MeetCover[],
    subject: Subject = 'pool',
): string =>
    leanRowModule({
        title: `The meets of the ${subject}, covered in the model`,
        states: `One row per sampled pair of a meet of two ${subject} terms, at each leg: the
fuel, the two closed factors, the closed codec of \`src/\`'s \`meet\` of the two, a value, and an
attribute. A write row holds an attribute that one factor writes from the value. A read row holds
an attribute that a current or an older form of one factor writes, and the value that both factors
read from it. The checker of a list states that the model's meaning of the meet writes the attribute
from the value, or reads the value from the attribute, wherever the meanings of both factors do, and
each check settles. \`meetCovers_of_rows\` and \`meetReads_of_rows\` lift the checker to the cover of
\`Codec.meet\` of the two meanings at each row. A row reads each factor as written, and \`src/\` reads
each factor open, so the row states the cover and not the equation.`,
        subject,
        file: meetCoverRows(covers),
        lift: ({ form, name }) => {
            const write = form === 'meetCovers'
            return [
                `theorem ${name}_${write ? 'covers' : 'reads'} [DecidableEq Attr] ${rowBinders} :`,
                `    ∀ x n A B M v s, (x, n, A, B, M, v, s) ∈ ${name} κ π →`,
                `      (Alg.Codec.meet (A.meaning (libTable noCallers)) (B.meaning (libTable noCallers))).${write ? 'e v' : 'p s'} =`,
                `        some ${write ? 's' : 'v'} → (M.meaning (libTable noCallers)).${write ? 'e v = some s' : 'p s = some v'} :=`,
                `  ${write ? 'meetCovers_of_rows' : 'meetReads_of_rows'} (${name}_check κ π)`,
            ]
        },
    })

export type FitRow = {
    readonly name: string
    readonly option: AnyCodec
    readonly pattern: Term
    readonly value: unknown
    readonly attribute: AttributeValue
    readonly holds: boolean
}

/** A pair whose evaluation runs an adapter of a caller, where `fits` says that the option fits. */
export type WalkRow = {
    readonly name: string
    readonly option: AnyCodec
    readonly pattern: Term
}

const fitRows = (
    fits: readonly FitRow[],
    walks: readonly WalkRow[],
): RowFile<'fits' | 'walks'> => ({
    forms: {
        fits: {
            type: '(Nat × Closed × Closed × Value × Attr × Bool)',
            ok: 'fitsOk',
        },
        walks: { type: '(Closed × Closed)', ok: 'walkOk' },
    },
    rows: (shapes) => [
        ...fits.map((one) => {
            const { l: o, r: p } = shapes.closedPair(
                one.option,
                one.pattern,
                one.name,
            )
            return {
                name: leanIdent(one.name),
                form: 'fits' as const,
                row: `(${fuelFor(one.attribute)}, ${o}, ${p}, ${leanValueOf(one.value, one.name)}, ${leanAttrOf(one.attribute, one.name)}, ${one.holds})`,
            }
        }),
        ...walks.map((one) => {
            const { l: o, r: p } = shapes.closedPair(
                one.option,
                one.pattern,
                one.name,
            )
            return {
                name: leanIdent(one.name),
                form: 'walks' as const,
                row: `(${o}, ${p})`,
            }
        }),
    ],
})

/** Generated at gate time, never committed. */
export const leanFitModule = (
    fits: readonly FitRow[],
    walks: readonly WalkRow[],
    subject: Subject = 'pool',
): string =>
    leanRowModule({
        title: `The fits of the ${subject}, checked in the model`,
        states: `One row per sampled value of an option of a ${subject} pair: the fuel,
the closed codec of the option, the closed codec of the pattern as \`src/\` opens it, the value, the
attribute that the option writes from the value, and the flag. The flag is \`true\` where
\`src/\`'s \`fits\` says that the option fits the pattern, and \`false\` where \`src/\` refuses the
value through the opened pattern. The checker of a list states that the model's meaning of the
option writes the attribute from the value, and that the model's meaning of the opened pattern
writes from the value exactly where the flag is \`true\`. Where the flag is \`true\`, the checker
also states that the containment walk of the model decides that the option is below the opened
pattern at the host. \`fits_of_rows\` lifts the checker to that statement at each row: the sampled
value is a witness, and the walk gives the containment of the meanings at each value. A pair whose
evaluation runs the adapter of a caller states a walk row: the closed codec of the option and the
closed codec of the opened pattern, where \`fits\` says that the option fits. The checker states
that the walk decides that the option is below the opened pattern at the host, and
\`walks_of_rows\` lifts the checker to the containment of the meanings at each table.`,
        subject,
        file: fitRows(fits, walks),
        lift: ({ form, name }) =>
            form === 'walks'
                ? [
                      `theorem ${name}_walks ${rowBinders} :`,
                      `    ∀ x A P, (x, A, P) ∈ ${name} κ π →`,
                      '      ∀ (α : Table) w, ((A.meaning α).e w).isSome = true →',
                      '        ((P.meaning α).e w).isSome = true :=',
                      `  walks_of_rows (${name}_check κ π)`,
                  ]
                : [
                      `theorem ${name}_fits ${rowBinders} :`,
                      `    ∀ x n A P v s holds, (x, n, A, P, v, s, holds) ∈ ${name} κ π →`,
                      '      (A.meaning (libTable noCallers)).e v = some s ∧',
                      '        ((P.meaning (libTable noCallers)).e v).isSome = holds ∧',
                      '        (holds = true → ∀ w, ((A.meaning (libTable noCallers)).e w).isSome = true →',
                      '          ((P.meaning (libTable noCallers)).e w).isSome = true) :=',
                      `  fits_of_rows (${name}_check κ π)`,
                  ],
    })

/** The pair of a caller's adapter: the generator `.caller n` reads `κ n` through `libTable κ`. */
const callerKey = (t: TermNode<'held'>): unknown =>
    namesOnePair(t.via) ? t.via : t.f

/** What a caller was asked and what it answered, for each half of its pair. */
type CallerLog = {
    readonly encode: [unknown, unknown][]
    readonly decode: [unknown, unknown][]
}

/**
 * A `ref` copies to one `ref`, so a cycle stays a cycle. Each `encode` and each `decode` of a caller
 * logs what it was asked and what it answered, before the held side checks the answer, as the
 * model's pair does.
 */
const recording = (t: Term, log: Map<unknown, CallerLog>): Term =>
    throughRefs((t, copy): Term => {
        if (t.kind !== 'held' || t.via === 'decimalText')
            return mapChildren(t, copy)
        const answers = log.get(callerKey(t)) ?? { encode: [], decode: [] }
        log.set(callerKey(t), answers)
        const logged =
            (half: keyof CallerLog, run: (x: never) => unknown) =>
            (x: never): unknown => {
                const out = caught(
                    () => run(x),
                    `the ${half} of the caller threw`,
                )
                answers[half].push([x, out])
                return out
            }
        const { adapt } = t
        // a library adapter carries no caller pair, and its `g` is the pair
        if (adapt === undefined)
            return {
                ...t,
                inner: copy(t.inner),
                outer: copy(t.outer),
                g: logged('decode', t.g),
            }
        return heldTerm(
            copy(t.inner),
            t.outer.kind === 'opaq' ? undefined : codecOfTerm(copy(t.outer)),
            {
                ...adapt,
                encode: logged('encode', adapt.encode),
                decode: logged('decode', adapt.decode),
            },
        )
    })(t)

export type LegacyRead = {
    readonly name: string
    readonly codec: AnyCodec
    readonly attribute: AttributeValue
}

/** One construction of a `set` over an element, as the host answered it: the element, and whether the declaration built. The model reads the member of the element, `SetElem`. */
export type SetConstruction = {
    readonly name: string
    readonly element: AnyCodec
    readonly built: boolean
}

/**
 * One object with a fill, as the host answers it. The public `fill` throws at a constant that the
 * codec of its slot refuses, so only the term layer holds a refused fill.
 */
export type FillConstruction = {
    readonly name: string
    readonly codec: AnyCodec
}

/**
 * Whether the codec of each fill slot of a codec writes the constant of the slot, as `fillRefusal`
 * answers. A wall closes its children, and the walk of the model does not read them, so a row
 * refuses a codec with a wall.
 */
export const fillsTyped = (codec: AnyCodec, at: string): boolean => {
    const seen = new Set<Term>()
    const typed = (t: Term): boolean => {
        if (seen.has(t)) return true
        seen.add(t)
        if (t.kind === 'held' || t.kind === 'legacy')
            return refuse(at, 'a fill row reads no wall')
        if (t.kind === 'object')
            for (const f of Object.values(t.body.fields))
                if (
                    f.mark === 'fill' &&
                    fillRefusal(codecOfTerm(f.def), f.v) !== undefined
                )
                    return false
        return childrenOf(t).every(typed)
    }
    const def = defOf(codec)
    return def.kind === 'field'
        ? refuse(at, 'a fill row reads a term, not a field')
        : typed(def)
}

/** One construction of a `legacy`, as the host answered it: the current term, the older term, and whether the declaration built. The model reads the decision `Closed.legacyOk` at the two terms. */
export type LegacyConstruction = {
    readonly name: string
    readonly current: AnyCodec
    readonly from: AnyCodec
    readonly built: boolean
}

/**
 * The refusals of a legacy read are made here. `table` is the caller table of the row: `κ`, with
 * the `decode` of each caller pinned at each value that the host asked it.
 */
export const legacyReadOf = (
    one: LegacyRead,
): {
    readonly read: unknown
    readonly written: AttributeValue | CodecError | undefined
    readonly again: AttributeValue | CodecError | undefined
    readonly table: string
    readonly term: string
} => {
    const { name, codec, attribute } = one
    const def = defOf(codec)
    if (def.kind === 'field') {
        return refuse(
            name,
            'a *field*, not a term — `optional`/`fill` denote `Field`, and no `Term` position accepts one',
        )
    }
    const log = new Map<unknown, CallerLog>()
    const recorded = codecOfTerm(recording(def, log))
    let read: unknown
    try {
        read = recorded.decode(attribute)
    } catch (thrown) {
        read = new CodecError(String(thrown))
    }
    // the migration: the host writes again the value that it read
    let written: AttributeValue | CodecError | undefined
    if (!failed(read)) {
        try {
            written = recorded.encode(read)
        } catch (thrown) {
            written = new CodecError(String(thrown))
        }
    }
    // the second migration: the host reads its own write, and writes the value again
    let again: AttributeValue | CodecError | undefined
    if (written !== undefined && !failed(written)) {
        try {
            const reread = recorded.decode(written)
            again = failed(reread) ? reread : recorded.encode(reread)
        } catch (thrown) {
            again = new CodecError(String(thrown))
        }
    }
    const bound: Bound = { closures: new Map(), adapters: new Map() }
    const term = leanClosedOf(codec, name, bound)
    if (bound.closures.size > 0) {
        return refuse(
            name,
            "a caller's predicate: the read binds the caller tables alone",
        )
    }
    const pin = ([value, answer]: [unknown, unknown]) =>
        `if veq ${fuelForValue(value)} x (${leanValueOf(value, name)}) = .same then (${leanValueOf(answer, name)}) else `
    // a caller pair of the model is a total `Value → Value`: a refused `decode` refuses the row, and
    // a refused `encode` leaves the migration of the row unstated
    let unstated = false
    const pins = [...bound.adapters].flatMap(([key, index]) => {
        const log_ = log.get(key) ?? { encode: [], decode: [] }
        if (log_.encode.length + log_.decode.length === 0) return []
        if (log_.decode.some(([, answer]) => failed(answer)))
            return refuse(
                name,
                "the `decode` of a caller refuses a value, and a caller pair of the model is a total `Value → Value`, so the model's read cannot refuse there",
            )
        if (log_.encode.some(([, answer]) => failed(answer))) unstated = true
        const encode = unstated ? [] : log_.encode.map(pin)
        return [
            `if n = ${index} then (fun x => ${encode.join('')}(κ ${index}).1 x, fun x => ${log_.decode.map(pin).join('')}(κ ${index}).2 x) else `,
        ]
    })
    // a term with no caller reads under `noCallers`, and a caller that the host never asked is `κ` itself
    const table =
        bound.adapters.size === 0
            ? 'noCallers'
            : pins.length === 0
              ? 'κ'
              : `(fun n => ${pins.join('')}κ n)`
    return {
        read,
        written: unstated ? undefined : written,
        again: unstated ? undefined : again,
        table,
        term,
    }
}

export type Sliceable = AnyCodec & {
    readonly extract: (pattern: AnyCodec) => AnyCodec
    readonly exclude: (pattern: AnyCodec) => AnyCodec
    readonly narrow: (pattern: AnyCodec) => AnyCodec
    readonly drop: (pattern: AnyCodec) => AnyCodec
}

export const sliceableOf = (codec: AnyCodec): Sliceable => ({
    ...codec,
    extract: (pattern) => extract(codec, pattern),
    exclude: (pattern) => exclude(codec, pattern),
    narrow: (pattern) => narrow(codec, pattern),
    drop: (pattern) => drop(codec, pattern),
})

/** The clauses of `src/`'s `extract`, against `AltClause.admitsC`. */
export type SliceCase = {
    /** A Lean identifier; anything else is sanitized, because a bad name loses the whole file. */
    readonly name: string
    readonly codec: Sliceable
    readonly clauses: readonly Readonly<Record<string, AnyCodec>>[]
    /** Each key adds one row per option, at the tag that `assignmentOf` reads. */
    readonly keys?: readonly string[]
    /** Patterns that only the type square puts: the model's clause rows do not read them. */
    readonly shapes?: readonly Readonly<Record<string, AnyCodec>>[]
}

const numberForm =
    'the clause is a `number` literal: the host reads the literal under the float adapter of `number`, and the model names no float adapter'

type SliceRow = {
    readonly clause: string
    readonly keeps: readonly boolean[]
}

type ClauseEntry = readonly [string, string, Alternatives]

/** The adapter word that `Calculus.pinOfG` reads: `[]` for a literal, else the generator of `held`. A `ref` reads through `storedPin`. */
const leanWord = (t: Term, bound: Bound): string => {
    const { held } = storedPin(t)
    return held === undefined
        ? '[]'
        : `[(${leanGenerator(held, bound.adapters)}, false)]`
}

const leanClause = (entries: readonly ClauseEntry[], at: string): string =>
    `(AltClause.mk ${leanFinset(entries.map(([name]) => name))} (${leanKeyFunction(
        entries.map(([name, word, alts]) => [
            leanString(name),
            `((${word}, ⟨.${alts.base}, ${leanNonEmptySet(
                alts.ls.map((one) => leanAlternative(alts.base, one)),
                at,
            )}⟩) : Pin)`,
        ]),
    )}))`

const keptBy = (
    codec: Sliceable,
    options: readonly Term[],
    clause: Readonly<Record<string, AnyCodec>>,
    at: string,
): Omit<SliceRow, 'clause'> => {
    const def = defOf(codec.extract(object(clause)))
    if (def.kind === 'field') throw new Error(`${at}: a slice returned a field`)
    const kept = def.kind === 'never' ? [] : optionsOf(def)
    if (kept.some((t) => !options.includes(t))) {
        return refuse(
            at,
            'the slice narrows an option itself, as an optional field that the clause pins becomes required, and the row states only whole options',
        )
    }
    return { keeps: options.map((t) => kept.includes(t)) }
}

const sliceRow = (
    codec: Sliceable,
    options: readonly Term[],
    clause: Readonly<Record<string, AnyCodec>>,
    bound: Bound,
    at: string,
): SliceRow => {
    const entries = Object.entries(clause).map(([key, value]): ClauseEntry => {
        const def = defOf(value)
        const form = def.kind === 'field' ? undefined : clauseForm(def)
        if (def.kind === 'field' || form === undefined) {
            return refuse(
                at,
                `the clause at '${key}' is no literal codec: \`src/\` refuses the clause, and \`AltClause\` has no clause to state`,
            )
        }
        if (form.form === 'number') refuse(at, numberForm)
        return [key, leanWord(def, bound), form.alts]
    })
    return {
        clause: leanClause(entries, at),
        ...keptBy(codec, options, clause, at),
    }
}

/** The verdict comes from `assignmentOf` alone. A wrong tag makes the kernel refuse the row. */
const assignmentRows = (
    options: readonly Term[],
    keys: readonly string[],
    bound: Bound,
    at: string,
): readonly SliceRow[] => {
    const assigned = options.map((t, i) => {
        if (t.kind !== 'object') {
            return refuse(
                `${at}.option${i}`,
                'no object: `assignmentOf` reads a tag off an object body',
            )
        }
        const tags = assignmentOf(keys, t.body)
        if (failed(tags)) {
            return refuse(
                `${at}.option${i}`,
                `\`src/\` assigns no tag: ${tags.message}`,
            )
        }
        // After `assignmentOf`, each tag is a `req` field that stores one alternative.
        const entryAt = (key: string): ClauseEntry => {
            const field = own(t.body.fields, key)
            const alts = field && storedAlternatives(field.def)
            if (field === undefined || alts === undefined) {
                throw new Error(
                    `${at}.option${i}: the tag at '${key}' stores no literal`,
                )
            }
            if (clauseForm(field.def)?.form === 'number') {
                refuse(`${at}.option${i}`, numberForm)
            }
            return [key, leanWord(field.def, bound), alts]
        }
        return keys.map((key) => [entryAt(key), tags[key]] as const)
    })
    return assigned.flatMap((mine, i) =>
        mine.map(([entry, tag], k) => ({
            clause: leanClause([entry], `${at}.option${i}`),
            keeps: assigned.map((other) => {
                // Each side maps over `keys`, so `other[k]` exists. The checker types an index read as `undefined` (TS2488).
                const [[, , alts], t] = other[k] as (typeof other)[number]
                return alts.base === entry[2].base && t === tag
            }),
        })),
    )
}

/** One Lean `theorem` per union, so the file prints each option one time. A caller's function is a variable of the theorem. */
export const leanSlice = (
    { name, codec, clauses, keys = [] }: SliceCase,
    /** The name of a `def` that holds the clause list, where the module shares the list. */
    named?: (list: string) => string,
): string => {
    const def = defOf(codec)
    if (def.kind === 'field' || def.kind !== 'union') {
        return refuse(
            name,
            'no union: a slice selects among the options of a union',
        )
    }
    if (openRefusal(def) !== undefined) {
        return refuse(
            name,
            'the union reads a `ref` that no scope binds, so the host keeps no option under a clause',
        )
    }
    const options = def.options
    // One bound for the clauses and the options. One adapter then has one generator in both.
    const bound: Bound = {
        closures: new Map(),
        adapters: new Map(),
    }
    const rows = [
        ...clauses.map((clause, i) =>
            sliceRow(codec, options, clause, bound, `${name}.clause${i}`),
        ),
        ...assignmentRows(options, keys, bound, name),
    ]
    const printed = options.map(
        (t, i) => closedPrint(t, `${name}.option${i}`, bound).text,
    )
    const binders = leanBinders(bound)
    const list = `[${rows.map((row) => row.clause).join(',\n      ')}]`
    return [
        `/-- \`${name}\` — the options \`src/\` keeps under each clause -/`,
        `theorem ${leanIdent(name)}${binders === '' ? '' : ` ${binders}`} :`,
        `    ${named === undefined ? list : named(list)}.map`,
        `      (fun c => let os := [${printed.map((t) => `(${t})`).join(',\n        ')}]`,
        '        os.map c.admitsC) =',
        `    [${rows.map((row) => `[${row.keeps.join(', ')}]`).join(',\n      ')}] := ${closing(binders)}`,
    ].join('\n')
}

export type PathStep =
    | string
    | number
    | { readonly narrow: AnyCodec }
    | { readonly drop: AnyCodec }

/** The reason that no Lean row states a path with a `drop` step. */
const dropUnstated =
    'a drop step: the model states drop as the complement of narrowC, and the pool law "at a place that a path reaches, drop keeps each option that narrow does not keep" checks the host drop against the host narrow at each place'

/** `drop` as a value. The host gives a selection no form that returns its refusal, so the catch reads it here. */
const dropResult = (codec: AnyCodec, pattern: AnyCodec): Result<AnyCodec> => {
    try {
        return drop(codec, pattern)
    } catch (thrown) {
        if (thrown instanceof CodecError) return thrown
        throw thrown
    }
}

/**
 * **What `at` decides at one path**, read from outside the host.
 *
 * The walk refuses (`refused`), or no codec stands at the path (`vacant`), or some options admit
 * no value at the path (`someVariants`), or the options declare the path differently
 * (`ambiguous`), or one codec stands at the path (`resolved`). The first and the second each
 * happen at the call or on use. The model's frontier carries no such moment, so the vector reads
 * neither moment.
 */
export type HostAt = {
    readonly preconditions?: Result<readonly Precondition[]>
} & (
    | { readonly kind: 'refused' | 'vacant' | 'someVariants' | 'ambiguous' }
    | { readonly kind: 'resolved'; readonly codec: AnyCodec }
)

const wrapped = 'r'

/**
 * **A path enters a codec through an item.** The codec sits at an optional name of an item, which
 * takes every codec and `never` too, so a path of the model reads the codec one level down.
 */
const wrapperOf = (codec: AnyCodec) =>
    itemOf(object({ [wrapped]: optional(codec) }))

export const reachable = (root: Term): ReadonlySet<Term> => {
    const seen = new Set<Term>()
    const walk = (t: Term): void => {
        if (seen.has(t)) return
        seen.add(t)
        for (const child of childrenOf(t)) walk(child)
    }
    walk(root)
    return seen
}

/** A loop walks the steps, so the type cannot check the path. Each run of segments is one `at`. */
const reach = (
    item: ReturnType<typeof wrapperOf>,
    steps: readonly PathStep[],
): Result<AnyCodec> => {
    let run: Segment[] = [wrapped]
    let reached: Result<AnyCodec> = atResult(item, run)
    run = []
    for (const step of steps) {
        if (typeof step !== 'object') {
            run.push(step)
            continue
        }
        const segments = run
        reached = andThen(
            andThen(reached, (codec) => atResult(codec, segments)),
            (codec) =>
                'narrow' in step
                    ? narrowResult(codec, step.narrow)
                    : dropResult(codec, step.drop),
        )
        run = []
    }
    const segments = run
    return andThen(reached, (codec) => atResult(codec, segments))
}

/** The kinds `key`, `separator`, `decided`, `rewrite` and `slice` are no decision of `at`, so they map to `refused`. */
const decision = (
    kind: CodecError['kind'],
): 'refused' | 'vacant' | 'someVariants' | 'ambiguous' =>
    kind === 'key' ||
    kind === 'separator' ||
    kind === 'decided' ||
    kind === 'rewrite' ||
    kind === 'slice'
        ? 'refused'
        : kind

export const hostAt = (codec: AnyCodec, steps: readonly PathStep[]): HostAt => {
    const item = wrapperOf(codec)
    const reached = reach(item, steps)
    if (failed(reached))
        return { kind: reached.kind === 'vacant' ? 'vacant' : 'refused' }
    // A frontier of the bottom alone is no codec, as a frontier of `never` frames is in the model. A
    // narrow that keeps no option reaches it. A refusal on use has the term `never` and no frontier
    if (frontierOf(reached)?.every(admitsNothing)) return { kind: 'vacant' }
    // A node that the root reaches is resolved, and so is a union of such nodes, which a narrow keeps
    // at its place. Any other node takes its refusal kind.
    const nodes = reachable(item.def)
    const head = underRefs(reached.def)
    if (
        nodes.has(reached.def) ||
        (head?.kind === 'union' && head.options.every((o) => nodes.has(o)))
    )
        return {
            kind: 'resolved',
            codec: reached,
            preconditions: preconditionsOf(reached),
        }
    // A null attribute probes which refusal the codec gives at the path.
    const refusal = reached.decode({ NULL: true })
    const preconditions = preconditionsOf(reached)
    return {
        kind:
            refusal instanceof CodecError ? decision(refusal.kind) : 'refused',
        preconditions,
    }
}

/** The model orders names by code point, as `compare` on `String` does. */
const nameOrder = (a: string, b: string): number => {
    const points = (name: string) =>
        Array.from(name, (one) => one.codePointAt(0) ?? 0)
    const [x, y] = [points(a), points(b)]
    for (let i = 0; i < Math.min(x.length, y.length); i++) {
        const d = (x[i] ?? 0) - (y[i] ?? 0)
        if (d !== 0) return d
    }
    return x.length - y.length
}

/** One stored literal, as the base and the inhabitant that `Test.in` takes. */
const leanStoredLiteral = (
    stored: Extract<PreconditionAtom, { readonly in: unknown }>['in'][number],
): readonly [string, string] => {
    if (stored.S !== undefined) return ['string', leanString(stored.S)]
    if (stored.N !== undefined)
        return ['number', `(WFNumeral.of ${leanString(stored.N)})`]
    if (stored.BOOL !== undefined) return ['boolean', String(stored.BOOL)]
    if (stored.B !== undefined) return ['binary', leanBytes(stored.B)]
    throw new Error('a stored literal holds no member')
}

const leanCond = (p: PreconditionAtom): string => {
    const path = `[${p.segments.map(leanSeg).join(', ')}]`
    if ('exists' in p) return `⟨${path}, .exists⟩`
    if ('type' in p) return `⟨${path}, .type .${p.type}⟩`
    const [first, ...rest] = p.in
    const [base, x] = leanStoredLiteral(first)
    return `⟨${path}, .in GroundKind.${base} ${x} [${rest
        .map(leanStoredLiteral)
        .map(([, y]) => y)
        .join(', ')}]⟩`
}

/**
 * A precondition as the model's `Pre`. A list folds to the right: `or` of nothing is `.bot`, `and` of
 * nothing is `.not .bot`, and a list of one is its member.
 */
const leanPre = (p: Precondition): string => {
    const fold = (ps: readonly Precondition[], op: 'or' | 'and'): string => {
        const [first, ...rest] = ps
        if (first === undefined) return op === 'or' ? '.bot' : '(.not .bot)'
        return rest.length === 0
            ? leanPre(first)
            : `(.${op} ${leanPre(first)} ${fold(rest, op)})`
    }
    if ('not' in p) return `(.not ${leanPre(p.not)})`
    if ('or' in p) return fold(p.or, 'or')
    if ('and' in p) return fold(p.and, 'and')
    return `(.cond ${leanCond(p)})`
}

/** The path of the first atom of a precondition, which orders the conjuncts. */
const leadingSegments = (p: Precondition): readonly (string | number)[] => {
    if ('not' in p) return leadingSegments(p.not)
    const [first] = 'or' in p ? p.or : 'and' in p ? p.and : [p]
    if (first === undefined) return []
    return first === p && 'segments' in p ? p.segments : leadingSegments(first)
}

/** Sorts the conditions in the model's pre-order, where a prefix comes before its extensions. */
const leanPreconditionClaim = (
    claim: Result<readonly Precondition[]>,
): string => {
    // A refused claim is the model's `none`.
    if (failed(claim)) return 'none'
    const preOrder = (a: Precondition, b: Precondition): number => {
        const [x, y] = [leadingSegments(a), leadingSegments(b)]
        for (let i = 0; i < Math.min(x.length, y.length); i++) {
            const d = nameOrder(String(x[i]), String(y[i]))
            if (d !== 0) return d
        }
        return x.length - y.length
    }
    return `(some [${[...claim].sort(preOrder).map(leanPre).join(', ')}])`
}

export type PathVectors = {
    /** A Lean identifier; anything else is sanitized, because a bad name loses the whole file. */
    readonly name: string
    readonly codec: AnyCodec
    readonly paths: readonly (readonly PathStep[])[]
    /** The paths with a `drop` step. The type vectors state them, and no Lean row states them. */
    readonly drops?: readonly (readonly PathStep[])[]
}

const leanSeg = (step: string | number): string =>
    typeof step === 'number' ? `.pos ${step}` : `.name ${leanString(step)}`

/** The resolved codec is a union, read through `nodeOf`. A `ref` left after `nodeOf` is not a union. */
export const unionAt = (host: HostAt): boolean => {
    if (host.kind !== 'resolved' || defOf(host.codec).kind === 'field')
        return false
    return underRefs(host.codec.def)?.kind === 'union'
}

const nothingAt: Term = { kind: 'never' }

const narrowedBy = (phi: Term, options: readonly Term[]): Term[] =>
    options.filter((o) => !callerApart(phi, o))

/**
 * **A frame of the graph walk of a narrowing row**: the option whose closed codec holds the frame,
 * the term at the frame, and whether the frame is a child of a container. A frame at a position of
 * the print is the body of the entry `j` and the steps `path`, as `Closed.frameAt` reads them. The
 * frame of a root is the root entry.
 */
type GraphWalked = {
    readonly option: number
    readonly t: Term
    readonly down: boolean
    readonly at:
        | { readonly kind: 'root' }
        | {
              readonly kind: 'position'
              readonly j: number
              readonly path: readonly string[]
          }
}

const underRefs = (t: Term): Term | undefined => {
    const node = nodeOf(t)
    return node.kind === 'ref' ? undefined : node
}

/** The model's `childG` at one segment. The kernel checks each frame against `Rooted.at`, so a step that reads otherwise fails the row. */
const graphChildOf = (
    w: GraphWalked,
    s: string | number,
    print: Pick<ClosedPrint, 'entries' | 'children'>,
): GraphWalked[] | undefined => {
    const u = underRefs(w.t)
    if (u === undefined) return []
    const entry = (w.down ? print.children : print.entries).get(u)
    // The top guard stops a walk from re-entering the entry that it is at.
    const top = w.at.kind === 'position' && w.at.path.length === 0
    if (
        entry !== undefined &&
        !(top && w.at.kind === 'position' && w.at.j === entry)
    )
        return graphChildOf(
            {
                option: w.option,
                t: u,
                down: false,
                at: { kind: 'position', j: entry, path: [] },
            },
            s,
            print,
        )
    if (w.at.kind !== 'position') return []
    const { j, path } = w.at
    const step = (t: Term, sel: string, down: boolean): GraphWalked => ({
        option: w.option,
        t,
        down,
        at: { kind: 'position', j, path: [...path, sel] },
    })
    switch (u.kind) {
        case 'never':
            return []
        // An opaque term keeps its own frame.
        case 'opaq':
            return [w]
        case 'union': {
            const all: GraphWalked[] = []
            for (const [p, option] of u.options.entries()) {
                const some = graphChildOf(
                    step(option, `.opt ${p}`, false),
                    s,
                    print,
                )
                if (some === undefined) return undefined
                all.push(...some)
            }
            return all
        }
        case 'object': {
            if (typeof s !== 'string') return []
            const field = own(u.body.fields, s)
            return [
                step(
                    field ? field.def : (u.body.rest ?? nothingAt),
                    `.name ${leanString(s)}`,
                    true,
                ),
            ]
        }
        case 'list': {
            if (typeof s !== 'number') return []
            const one = u.pre[s]
            if (one !== undefined) return [step(one, `.pos ${s}`, true)]
            // `undefined`: the walk cannot follow a list suffix. `[]`: no child.
            if (u.suf.length > 0) return undefined
            return [step(u.spread ?? nothingAt, `.pos ${s}`, true)]
        }
        // A primitive and a set store a member that no segment enters, so they have no child in
        // the graph walk. An adapter arrives here only where the printed member of the adapter is
        // apart from the container of the segment. The host resolves the path through `childrenOf`
        // first, and `childrenOf` refuses an adapter whose printed member is not apart, with the
        // chart `printedNode`. Where the member is apart, the model's `childG` answers no child,
        // so `[]` is the answer of the model.
        case 'ref':
        case 'prim':
        case 'set':
        case 'held':
        case 'refine':
        case 'legacy':
            return []
        // A new container kind fails here, at `satisfies never`, until it has children in the walk.
        default:
            return u satisfies never
    }
}

const graphWalkOf = (
    start: readonly GraphWalked[],
    segs: readonly (string | number)[],
    printOf: (
        option: number,
    ) => Pick<ClosedPrint, 'entries' | 'children'> | undefined,
): GraphWalked[] | undefined => {
    let ws: GraphWalked[] = [...start]
    for (const s of segs) {
        const next: GraphWalked[] = []
        for (const w of ws) {
            // A missing print has no entries and no children.
            const some = graphChildOf(
                w,
                s,
                printOf(w.option) ?? {
                    entries: new Map(),
                    children: new Map(),
                },
            )
            if (some === undefined) return undefined
            next.push(...some)
        }
        ws = next
    }
    return ws
}

/**
 * One Lean `theorem` per codec. A path row states `Rooted.at` against the host decision.
 * A frame of the graph is the body of an entry and the steps from it (`Closed.frameAt`).
 * A frame holds a function, so the kernel closes each conjunct with `kernel_rfl%`, not by `decide`.
 * A caller's function is a variable of the theorem, so a frame matches only where both hold it.
 * `decide` is `hostAt`, except in a test that injects a wrong decision.
 * One bound for every term of the theorem, so one adapter is one generator in each.
 */
export const leanPath = (
    { name, codec, paths }: PathVectors,
    decide: typeof hostAt = hostAt,
    shared?: Map<string, string>,
): string => {
    const bound: Bound = {
        closures: new Map(),
        adapters: new Map(),
    }
    const item = wrapperOf(codec)
    const def = item.def
    // A closed codec prints once per theorem, as a `let`, unless the file holds it as a `def`.
    const closedLets = new Map<string, string>()
    const mentionsBound = (printed: string): boolean =>
        [...bound.closures.values()].some((n) =>
            new RegExp(`(?<![\\w.])${n}(?![\\w])`).test(printed),
        )
    const closedNamed = (printed: string): string => {
        if (shared !== undefined && !mentionsBound(printed)) {
            const kept = shared.get(printed)
            if (kept !== undefined) return kept
            const made = `t${shared.size}`
            shared.set(printed, made)
            return made
        }
        const known = closedLets.get(printed)
        if (known !== undefined) return known
        const made = `c${closedLets.size}`
        closedLets.set(printed, made)
        return made
    }
    const rootPrint = closedPrint(def, `${name}.root`, bound)
    const root = closedNamed(rootPrint.text)
    const frameText =
        (c: string | undefined) =>
        (w: GraphWalked): string =>
            w.at.kind === 'root'
                ? `(Alg.Scoped.Rooted.frame (Closed.rooted ${c}))`
                : `(Closed.frameAt ${c} ${w.at.j} [${w.at.path.join(', ')}])`
    const hostC = (
        decided: HostAt,
        at: string,
        frontier: () => GraphWalked[] | undefined,
        frameText: (w: GraphWalked) => string,
    ): string => {
        if (decided.kind !== 'resolved') return `.${decided.kind}`
        const node = underRefs(decided.codec.def)
        const walked = frontier() ?? []
        // A frame matches the resolved node by identity, or by equal print of distinct terms.
        const same = (t: Term): boolean => {
            const u = underRefs(t)
            if (u === undefined || node === undefined) return false
            return (
                u === node ||
                closedPrint(u, at, bound).text ===
                    closedPrint(node, at, bound).text
            )
        }
        // The root reaches no union that a narrow keeps. Its frames are its options, in order.
        const options =
            node?.kind === 'union' && !reachable(def).has(node)
                ? node.options
                : undefined
        // An option of the union may be a `ref`, as the one option that a narrow keeps may be, and the
        // frame of the model is its target
        const sameAt = (t: Term, i: number): boolean => {
            const o = options?.[i]
            if (o === undefined) return same(t)
            const u = underRefs(t)
            const v = underRefs(o)
            return (
                u === v ||
                (u !== undefined &&
                    v !== undefined &&
                    closedPrint(u, at, bound).text ===
                        closedPrint(v, at, bound).text)
            )
        }
        if (
            walked.length === 0 ||
            (options !== undefined && walked.length !== options.length) ||
            walked.some((w, i) => !sameAt(w.t, i))
        )
            return refuse(
                at,
                'the model reaches a frame that is no position of the resolved node',
            )
        const [first, ...others] = walked.map(frameText)
        return `.resolved ${first} [${others.join(', ')}]`
    }
    const plain: string[] = []
    const unions = new Map<string, Map<string, string[]>>()
    const preconditions = new Map<string, Set<string>>()
    const splitRows = new Map<string, Set<string>>()
    paths.forEach((steps, i) => {
        const at = `${name}.path${i}`
        if (steps.some((step) => typeof step === 'object' && 'drop' in step))
            return refuse(at, dropUnstated)
        const clauses = steps.flatMap((step, k) =>
            typeof step === 'object' ? [k] : [],
        )
        if (clauses.length === 0) {
            const segs = [wrapped, ...(steps as readonly (string | number)[])]
            const frontier = () =>
                graphWalkOf(
                    [{ option: 0, t: def, down: false, at: { kind: 'root' } }],
                    segs,
                    () => rootPrint,
                )
            plain.push(
                `([${segs.map(leanSeg).join(', ')}], ${hostC(decide(codec, steps), at, frontier, frameText(root))})`,
            )
            return
        }
        const [k] = clauses
        if (clauses.length > 1 || k === undefined) {
            return refuse(at, 'a path of two clauses: a row narrows once')
        }
        const before = decide(codec, steps.slice(0, k))
        if (before.kind !== 'resolved' || !unionAt(before)) {
            return refuse(
                at,
                'no union stands before the clause: a row narrows the options of one union',
            )
        }
        // `k` is the only step with a clause, and the refusal above leaves no `drop` step. The checker
        // relates the index to neither (TS2532, TS2345).
        const clause = (steps[k] as { readonly narrow: AnyCodec }).narrow
        const rest = steps.slice(k + 1) as readonly (string | number)[]
        const options = underRefs(before.codec.def)
        if (options?.kind !== 'union')
            return refuse(
                at,
                'no union stands before the clause: a row narrows the options of one union',
            )
        // Each option prints as a closed codec, which `narrowC` roots.
        const printed = options.options.map((o, i) =>
            closedPrint(o, `${at}.option${i}`, bound),
        )
        const names = printed.map((one) => closedNamed(one.text))
        const os = `[${names.join(', ')}]`
        const phiTerm = clauseOf(clause)
        const phi = closedNamed(
            closedPrint(phiTerm, `${at}.clause`, bound).text,
        )
        const frontier = () => {
            const kept = new Set(narrowedBy(phiTerm, options.options))
            return graphWalkOf(
                options.options.flatMap((t, option) =>
                    kept.has(t)
                        ? [
                              {
                                  option,
                                  t,
                                  down: false,
                                  at: { kind: 'root' } as const,
                              },
                          ]
                        : [],
                ),
                rest,
                (option) => printed[option],
            )
        }
        const decidedAll = decide(codec, steps)
        const claim = decidedAll.preconditions
        const prefix = [
            wrapped,
            ...(steps.slice(0, k) as readonly (string | number)[]),
        ]
        // The certificate reads the options of the union and the options that the selection keeps, so
        // the rows group by the union and the decision that keeps. `narrow` keeps by `∃_π`, and `drop`
        // keeps the rest. `extract` keeps by `∀_π`, and `exclude` keeps the rest.
        const keeps = {
            narrow: `${phi}.narrowKeepsC`,
            drop: `(fun x => !${phi}.narrowKeepsC x)`,
            extract: `(fun x => x.belowAt .host ${phi})`,
            exclude: `(fun x => !x.belowAt .host ${phi})`,
        }
        const add = (pick: keyof typeof keeps, row: string): void => {
            const key = `${os} ${keeps[pick]}`
            preconditions.set(
                key,
                (preconditions.get(key) ?? new Set<string>()).add(row),
            )
        }
        if (claim)
            add(
                'narrow',
                `([${prefix.map(leanSeg).join(', ')}], ${leanPreconditionClaim(claim)})`,
            )
        // A selection that refuses at construction states no guard.
        const place = sliceableOf(before.codec)
        const selectionRow = (
            pick: 'extract' | 'exclude' | 'drop',
        ): string | undefined => {
            let chosen: AnyCodec
            try {
                chosen = place[pick](clause)
            } catch {
                return undefined
            }
            return `([${prefix.map(leanSeg).join(', ')}], ${leanPreconditionClaim(preconditionsOf(chosen))})`
        }
        // An option splits where the pattern holds a part of the option and leaves another part. The
        // guard of a split holds the pattern, or its negation, so the row reads its own certificate.
        const splits = options.options.some((o) => {
            const one = codecOfTerm(o)
            try {
                return (
                    !admitsNothing(extract(one, clause)) &&
                    !admitsNothing(exclude(one, clause))
                )
            } catch {
                return false
            }
        })
        const splitKeeps = {
            extract: `${keeps.narrow} ${phi} false`,
            exclude: `${keeps.exclude} ${phi} true`,
        }
        for (const pick of ['extract', 'exclude', 'drop'] as const) {
            const row = selectionRow(pick)
            if (row === undefined) continue
            if (!splits || pick === 'drop') {
                add(pick, row)
                continue
            }
            const key = `${os} ${splitKeeps[pick]}`
            splitRows.set(
                key,
                (splitRows.get(key) ?? new Set<string>()).add(row),
            )
        }
        const byClause = unions.get(os) ?? new Map<string, string[]>()
        const rows = byClause.get(phi) ?? []
        rows.push(
            `([${rest.map(leanSeg).join(', ')}], ${hostC(decidedAll, at, frontier, (w) => frameText(names[w.option])(w))})`,
        )
        byClause.set(phi, rows)
        unions.set(os, byClause)
    })
    const conjuncts = [
        `PathRowsC ${root}\n      [${plain.join(',\n       ')}]`,
        ...[...unions].map(
            ([u, byClause]) =>
                `NarrowRowsC ${u}\n      [${[...byClause]
                    .map(
                        ([phi, rows]) =>
                            `(${phi},\n        [${rows.join(',\n         ')}])`,
                    )
                    .join(',\n       ')}]`,
        ),
        ...[...preconditions].map(
            ([key, rows]) =>
                `PreRowsC ${key}\n      [${[...rows].join(',\n       ')}]`,
        ),
        ...[...splitRows].map(
            ([key, rows]) =>
                `SplitRowsC ${key}\n      [${[...rows].join(',\n       ')}]`,
        ),
    ]
    const proof =
        conjuncts.length === 1
            ? 'kernel_rfl%'
            : `⟨${conjuncts.map(() => 'kernel_rfl%').join(', ')}⟩`
    const binders = leanBinders(bound)
    // One theorem per codec. A declaration costs more than the parallel check of small ones.
    return [
        `/-- \`${name}\` — the decision of \`at\` at each path, and under each \`narrow\` -/`,
        `theorem ${leanIdent(name)}${binders === '' ? '' : ` ${binders}`} :`,
        ...[...closedLets].map(
            ([printed, ident]) => `    let ${ident} : Closed := ${printed}`,
        ),
        `    ${conjuncts.join(' ∧\n    ')} := ${proof}`,
    ].join('\n')
}

/** The imports of a slice module. A path module imports `Calculus.Bridge.ScopePaths` too. */
const sliceImports = `import Calculus.Bridge.Vectors
import Calculus.Dynamo.Analysis.ScopeSlice
import Calculus.Dynamo.Lang.Store`

/** Generated at gate time and elaborated, never committed. */
export const leanSliceModule = (slices: readonly SliceCase[]): string => {
    // One clause list is one `def`, so the file prints each list once.
    const lists = new Map<string, string>()
    const named = (list: string): string => {
        const known = lists.get(list)
        if (known !== undefined) return known
        const made = `clauses${lists.size}`
        lists.set(list, made)
        return made
    }
    const theorems = slices.map((slice) => leanSlice(slice, named))
    const defs = [...lists].map(
        ([list, name]) => `def ${name} : List AltClause := ${list}`,
    )
    return leanModule(`${sliceImports}

/-!
# Slices, proposed to the model

**Generated — do not edit.** One theorem per union. Each row is a clause: the options that \`src/\`
keeps under it. \`extract\` gives the verdict of a clause of the caller, and \`assignmentOf\` gives
the verdict of a clause at the tag of a dissection's option. Each option is a closed codec of its
own. The theorem states that \`Calculus.AltClause.admitsC\` gives the same verdict at each option.
Each distinct clause list is one \`def\`, which each theorem with that list reads.
-/

/-! The emitted key function is total on a membership subtype, so a one-name clause binds a \`k\`
it never reads; the binder cannot be \`_\` because a clause of several names reads \`k.1\`. -/
set_option linter.unusedVariables false

namespace Calculus

${[...defs, ...theorems].join('\n\n')}

end Calculus
`)
}

/**
 * The path theorems, split over `files` modules of near one size, for a parallel kernel check.
 * The readings that the rows read are `Calculus/Bridge/ScopePaths.lean`, which states the frontier that each decision of the host names.
 *
 * Generated at gate time and elaborated, never committed.
 */
export const leanPathModules = (
    paths: readonly PathVectors[],
    files: number,
): string[] => {
    const printed = paths.map((one) => leanPath(one))
    const size = Array.from({ length: files }, () => 0)
    const owner = new Map<number, number>()
    const longestFirst = printed
        .map((text, i) => [text.length, i] as const)
        .sort(([a, i], [b, j]) => b - a || i - j)
    for (const [length, i] of longestFirst) {
        const least = size.indexOf(Math.min(...size))
        owner.set(i, least)
        size[least] = (size[least] ?? 0) + length
    }
    return size.map((_, file) => {
        // A closed term that no caller's function enters is one `def` of the file, read by each theorem.
        const shared = new Map<string, string>()
        const theorems = paths
            .filter((_, i) => owner.get(i) === file)
            .map((one) => leanPath(one, undefined, shared))
        const defs = [...shared].map(
            ([printed, name]) => `def ${name} : Closed := ${printed}`,
        )
        return leanModule(`${sliceImports}
import Calculus.Bridge.ScopePaths

/-!
# Paths, proposed to the model

**Generated — do not edit.** File ${file} of ${files}. A path theorem states the decision of
\`at\` at each path into one codec, and under each \`narrow\` at a union on the path. The model
gives the frontier of a closed codec by \`Rooted.at\`, and after a clause by \`narrowC\` and the
frontier of the rest of the path.
-/

/-! The emitted key function is total on a membership subtype, so a one-name clause binds a \`k\`
it never reads; the binder cannot be \`_\` because a clause of several names reads \`k.1\`. -/
set_option linter.unusedVariables false

namespace Calculus

set_option maxRecDepth ${pathsMaxRecDepth}

${[...defs, ...theorems].join('\n\n')}

end Calculus
`)
    })
}

const readVerdictOf = (
    one: ReadVerdict,
): {
    readonly decodes: boolean
    readonly term: string
    readonly quantified: boolean
    readonly pin?: {
        readonly is: unknown
        readonly v: string
        readonly answer: boolean
        readonly fuel: number
    }
} => {
    const { name, codec, attribute } = one
    const decodes = readsBack(codec, attribute)
    const bound: Bound = {
        closures: new Map(),
        adapters: new Map(),
    }
    const term = leanClosedOf(codec, name, bound)
    if (bound.adapters.size > 0) {
        return refuse(
            name,
            "a caller's adapter: the read row reads under `libTable noCallers`, which names no caller",
        )
    }
    if (bound.closures.size === 0) return { decodes, term, quantified: false }
    const def = defOf(codec)
    const inner =
        def.kind !== 'field' && def.kind === 'refine'
            ? { term: def.inner, holds: def.q.is }
            : undefined
    // The inner term prints no closure, so the theorem binds the top predicate alone.
    const below: Bound = {
        closures: new Map(),
        adapters: new Map(),
    }
    if (inner !== undefined) {
        leanClosedOfTerm(inner.term, name, below)
    }
    if (inner === undefined || below.closures.size > 0) {
        return refuse(
            name,
            "a caller's predicate below the top: the emitter computes the value that the predicate reads at the top only",
        )
    }
    const read: unknown = codecOfTerm(inner.term).decode(attribute)
    if (failed(read)) return { decodes, term, quantified: true }
    return {
        decodes,
        term,
        quantified: true,
        pin: {
            is: inner.holds,
            v: leanValueOf(read, name),
            // The caller's predicate takes the held type of its codec. No type states that `read` came from it.
            answer: inner.holds(read as never),
            fuel: fuelForValue(read),
        },
    }
}

/**
 * `vcheck` decides the read of `Closed.meaning`'s `p`, because `rfl` on a `Value.map` closure runs to the heartbeat limit.
 * `veq` is `aeq`'s construction over `Value.map`, and `veq_sound` cashes a `.same` verdict to the equation.
 * The attribute and the value come from running the library.
 */
export const leanReadVector = ({ name, codec, value }: Vector): string => {
    const attribute = orThrow(encodeAny(codec, value))
    const out = codec.decode(attribute)
    if (failed(out)) {
        return refuse(
            name,
            'this codec cannot read back the attribute its own `encode` wrote, so there is no agreement to propose — `readVectorIsUnstatable` filters it, and reaching here means the filter and the emitter disagree',
        )
    }
    const read = out
    return [
        `/-- \`${name}\` — read back through the term that wrote it -/`,
        `theorem ${leanIdent(name)}__reads :`,
        `    vcheck ${fuelForValue(read)}`,
        `      (${leanMeaningOf(codec, name)}.p`,
        `        (${leanAttrOf(attribute, name)}))`,
        `      (some (${leanValueOf(read, name)})) = .same := kernel_rfl%`,
    ].join('\n')
}

/** A codec that does not round trip has no read vector. A value that `leanValueOf` cannot spell throws. */
export const readVectorIsUnstatable = (
    one: Vector,
): 'no round trip' | undefined => {
    const attribute = encodeAny(one.codec, one.value)
    if (failed(attribute)) return 'no round trip'
    return failed(one.codec.decode(attribute)) ? 'no round trip' : undefined
}

/** `Calculus.Dynamo.Lang.Store` is imported for `libTable` and `noCallers`. Without it, Lean auto-binds the name, and each vector fails by definitional equality. */
export const leanReadVectorModule = (vectors: readonly Vector[]): string => {
    const blocked = vectors
        .map((one) => [one, readVectorIsUnstatable(one)] as const)
        .filter(([, why]) => why !== undefined)
    const live = vectors.filter(
        (one) => readVectorIsUnstatable(one) === undefined,
    )
    return leanModule(`import Calculus.Bridge.Vectors
import Calculus.Dynamo.Lang.Store

/-!
# Read vectors, proposed to the model's \`p\`

**Generated — do not edit.** One theorem per corpus codec: the model's \`p\`, given the attribute
this library wrote, answers the value this library read back. ${live.length} of ${vectors.length}
codecs are asserted here.

Both halves are taken by running the library, never supplied: \`a\` is what \`encode\` wrote and
\`v\` is what \`decode\` read from it. So a change to either direction stops this file compiling,
which is the half the write vectors could not reach.
${
    blocked.length === 0
        ? '\nNothing is skipped: every corpus codec round trips to a value Lean can spell.\n'
        : `\nThe other ${blocked.length} cannot be stated:\n${blocked
              .map(([one, why]) => `  * \`${one.name}\` — ${why}`)
              .join('\n')}\n`
}-/

/-! The emitted key function is total on a membership subtype, so a single-name object binds a
\`k\` it never reads; the binder cannot be \`_\` because a multi-name object reads \`k.1\`. -/
set_option linter.unusedVariables false
/-! A vector's name spells the codec pair it came from, so it carries \`__\`. -/
set_option linter.style.nameCheck false

namespace Calculus

${live.map(leanReadVector).join('\n\n')}

end Calculus
`)
}

/**
 * Widens the two resolutions that `lean.sample*.lean` pins. The write side uses `check`, which crosses the binder of `Attr.m`.
 * The read side uses `vcheck`, the `Value` twin that `Vectors.lean` states as `veq`, because `Value.map` carries a function.
 */
export type Resolution = {
    /** A Lean identifier; anything else is sanitized, because a bad name loses the whole file. */
    readonly name: string
    readonly union: AnyCodec
    readonly value: unknown
}

const writeOf = (
    u: AnyCodec,
    value: unknown,
):
    | { readonly wrote: true; readonly written: AttributeValue }
    | { readonly wrote: false; readonly written?: undefined } => {
    const out = encodeAny(u, value)
    return failed(out) ? { wrote: false } : { wrote: true, written: out }
}

export type ReadResolution = {
    readonly name: string
    readonly union: AnyCodec
    readonly attribute: AttributeValue
}

/**
 * A dissection, with the read of a whole item that `src/` runs through the index of its tags.
 *
 * The index is the host's, and no term carries it. The model's `Term.union` of the members reads
 * `Attr.m` of the item, so the statement is the read resolution of that union.
 */
export type Dissection = AnyCodec &
    Itemable<{
        readonly decode: (item: StoredItem) => ReturnType<AnyCodec['decode']>
    }>

export type ItemRead = {
    readonly name: string
    readonly dissection: Dissection
    readonly item: Readonly<Record<string, AttributeValue>>
}

export const readOf = (
    decode: () => unknown,
): { readonly did: boolean; readonly read: unknown } => {
    const out = decode()
    return { did: !failed(out), read: out }
}

/** The fuel budget for `veq`: the value side of `fuelFor`. */
const fuelForValue = (value: unknown): number => {
    if (Array.isArray(value)) {
        return 1 + Math.max(0, ...value.map(fuelForValue))
    }
    const held = asRecordish(value)
    if (held) {
        return 1 + Math.max(0, ...Object.values(held).map(fuelForValue))
    }
    return 1
}

const asRecordish = (value: unknown): Record<string, unknown> | undefined =>
    shapeOf(value) === 'map' ? (value as Record<string, unknown>) : undefined

/**
 * `aeq` recurses on a `Nat`, because only a structurally recursive function reduces in the kernel.
 * A well-founded one elaborates to `WellFounded.fix`, which no `rfl` closes. The fuel is the attribute's document nesting, computed, not fixed.
 */
const fuelFor = (attribute: AttributeValue): number => {
    if (attribute.L !== undefined) {
        return 1 + Math.max(0, ...attribute.L.map(fuelFor))
    }
    if (attribute.M !== undefined) {
        return 1 + Math.max(0, ...Object.values(attribute.M).map(fuelFor))
    }
    return 1
}

/**
 * The `vector` tactic, and why the file carries it rather than `formal/` doing so.
 *
 * A generated file is a *proposal*. If it needed a tactic that lives in the mechanization, then
 * regenerating it could require editing the thing it is supposed to be independent of, and the
 * bridge would stop being one-directional. Everything the generated file needs is in the generated
 * file.
 */
const preamble = `import Calculus.Bridge.Vectors
import Calculus.Dynamo.Alg.Frontier
import Calculus.Dynamo.Lang.Store
import Mathlib.Tactic.FinCases

/-!
# Differential-testing vectors

**Generated — do not edit.** Emitted by \`src/codec/lean/lean.ts\` from the shipped TypeScript codecs: each
theorem below is one \`encode\` this library actually performed, proposed to the model as an
equation. A failure here is a disagreement between \`src/codec/codec.ts\` and \`Calculus.Closed.meaning\`, and the
theorem's name says which vector.
-/

/-! A key function is emitted total on the membership subtype, so a single-declared-name object
binds a \`k\` it never reads. The gate fails this file on any warning, so the linter is off; the
binder cannot be \`_\` because a multi-name object *does* read \`k.1\`. -/
set_option linter.unusedVariables false
/-! A vector's name spells the codec pair it came from, so it carries \`__\`. -/
set_option linter.style.nameCheck false

namespace Calculus

/-- The one tactic every vector uses.

    \`rfl\` alone closes the scalar vectors and none of the map-shaped ones: \`M\`'s payload is a
    key set with a *function* on it, so the model's answer is \`fun k => (c.e (f k)).get _\` — stuck
    on the bound key, pointwise equal to the emitted lambda and not definitionally equal to it. The
    gap is closed by \`funext\` and a case split on the key set, applied to a fixpoint so that a map
    nested inside a map is reached too.

    The three wire-set alternatives are the second surprise. The attribute domain types \`SS\`/\`NS\`/\`BS\` as
    \`Finset\`s, so their *order* carries no information — but a \`Finset\` is a \`Multiset\` with a
    proof, a \`Multiset\` is a quotient of lists, and two \`Quot.mk\`s of differently-ordered lists
    are not definitionally equal. This library sorts a set on the way out and the model keeps the
    order it was given, so \`rfl\` diverges on every set whose two sides disagree about order.
    \`decide\` settles it, because \`Finset\` equality at a concrete element type is decidable.

    The two list alternatives split a list into its elements before \`rfl\` runs. \`rfl\` on a whole
    list asks the kernel for each element at once, and an object inside the list answers with a
    lookup at a bound key, which \`rfl\` cannot reduce. After the split, each element is a goal of
    its own, and the map alternative reaches the object.

    The alternatives are ordered as they are because \`rfl\` first sends the top-level goal, a
    mis-ordered set, and a list that holds an object into an \`isDefEq\` loop. The loop exhausts the
    heartbeat budget rather than failing. -/
macro "vector" : tactic => \`(tactic|
  (refine congrArg some ?_
   repeat' first
     | (refine congrArg (Attr.m _) (funext fun k => ?_)
        obtain ⟨_, hk⟩ := k
        fin_cases hk)
     | (refine congrArg Attr.ss (Subtype.ext ?_); decide)
     | (refine congrArg Attr.ns (Subtype.ext ?_); decide)
     | (refine congrArg Attr.bs (Subtype.ext ?_); decide)
     | (refine congrArg Attr.l ?_)
     | (refine congrArg₂ List.cons ?_ ?_)
     | rfl
     | congr 1))
`

const checkPreamble = `import Calculus.Bridge.Vectors
import Calculus.Dynamo.Lang.Store

/-!
# Differential-testing vectors

**Generated — do not edit.** Emitted by \`src/codec/lean/lean.ts\` from the shipped TypeScript codecs: each
theorem below is one \`encode\` this library actually performed, proposed to the model. A failure
here is a disagreement between \`src/codec/codec.ts\` and \`Calculus.Closed.meaning\`, and the theorem's name says
which vector.

The verdict is \`Calculus.check\`'s, and \`check_same\` is what makes it worth having: \`.same\`
*implies* the two attributes are equal, so a line that reduces to \`.same\` is a proof and not a
comparator's opinion. The fuel on each line is the attribute's own nesting, computed by the
emitter — an under-fuelled line reduces to \`.exhausted\`, which matches neither \`.same\` nor
\`.differ\`, so it fails to compile rather than passing quietly.
-/

/-! A key function is emitted total on the membership subtype, so a single-declared-name object
binds a \`k\` it never reads. The gate fails this file on any warning, so the linter is off; the
binder cannot be \`_\` because a multi-name object *does* read \`k.1\`. -/
set_option linter.unusedVariables false
/-! A vector's name spells the codec pair it came from, so it carries \`__\`. -/
set_option linter.style.nameCheck false

namespace Calculus
`

/** Two protocols: the choice of `Protocol` is not cosmetic. */
export const leanVectorModule = (
    vectors: readonly Vector[],
    protocol: Protocol = 'check',
    refusals: readonly Refusal[] = [],
    /** The header states this count, so a readable sample cannot pass for full coverage. */
    refusalsChecked = refusals.length,
    /**
     * The read vectors that the `check` sample alone states. `Value.map` carries a function, so the read is `vcheck`.
     * The gate elaborates all of `.readvectors.lean` either way, and `equation` does not state it on `Closed.meaning`.
     */
    reads: readonly Vector[] = [],
    guards: readonly Guard[] = [],
): string => {
    const written = vectors
        .map((vector) => leanVector(vector, protocol))
        .join('\n\n')
    const readBack =
        reads.length === 0
            ? ''
            : `\n\n/-! ### Read back, through the same term\n\nThe model's \`p\`, given the attribute the library wrote, against the value the library read. Only\nthe \`check\` sample carries these: a read vector's answer is a \`Value\`, so it needs \`vcheck\`, and\nthe \`equation\` sample states each vector as an equation on \`Closed.meaning\` by design. -/\n\n${reads
                  .filter((one) => readVectorIsUnstatable(one) === undefined)
                  .map(leanReadVector)
                  .join('\n\n')}`
    const guarded =
        guards.length === 0
            ? ''
            : `\n\n/-! ### The guard of a binder -/\n\n${guards.map(leanGuard).join('\n\n')}`
    const body = `${written}${readBack}${guarded}`
    if (refusals.length === 0) {
        return leanModule(
            `${protocol === 'equation' ? preamble : checkPreamble}\n${body}\n\nend Calculus\n`,
        )
    }
    const refused = refusals.map(leanRefusal).join('\n\n')
    const heading = [
        '',
        '/-! ## Refusals — neither side writes anything for these',
        '',
        `${refusals.length} of ${refusalsChecked} shown; \`scripts/gate.sh\` elaborates all`,
        `${refusalsChecked}. One \`kernel_rfl%\` each, no comparator and no fuel: the answer is \`none\`,`,
        'which carries no function for the funext gap to open under.',
        '-/',
        '',
    ].join('\n')
    return leanModule(
        `${protocol === 'equation' ? preamble : checkPreamble}\n${body}\n${heading}\n${refused}\n\nend Calculus\n`,
    )
}

/**
 * The forms of the evaluation vectors. Each check is a `Bool` whose truth is the former statement:
 * `beq_iff_eq` makes `(v == w) = true` the equation `v = w` at `Verdict` and at `Bool`, and
 * `Option.isNone_iff_eq_none` makes `x.isNone = true` the equation `x = none`. `Attr` and `Value`
 * hold a function, so neither derives a decidable equality, and a `some` answer keeps `check` or `vcheck`.
 */
const evaluationForms = {
    writes: {
        type: '(Nat × Closed × Value × Attr)',
        ok: 'writesOk',
    },
    writesNothing: {
        type: '(Closed × Value)',
        ok: 'writesNothingOk',
    },
    reads: {
        type: '(Callers × Nat × Closed × Attr × Value)',
        ok: 'readsOk',
    },
    readsNothing: {
        type: '(Callers × Closed × Attr)',
        ok: 'readsNothingOk',
    },
    guards: {
        type: '(Graph × Bool)',
        ok: 'guardsOk',
    },
    admits: {
        type: '(Closed × Attr × Bool)',
        ok: 'admitsOk',
    },
    legacyOk: {
        type: '(Closed × Closed × Bool)',
        ok: 'legacyOkOk',
    },
    setElem: {
        type: '(Closed × Bool)',
        ok: 'setElemOk',
    },
    fills: {
        type: '(Closed × Bool)',
        ok: 'fillsOk',
    },
    migrates: {
        type: '(Callers × Nat × Closed × Attr × Option Attr)',
        ok: 'migratesOk',
    },
} as const satisfies Record<string, RowForm>

const rowChecks = `The checker of a list states \`failing ok rows = []\`, which \`ok_of_failing\` makes the
comparator at each row. The law of each comparator of \`Calculus.Bridge.Rows\` (\`writesOk_iff\` and the
rest) makes the comparator the former statement of the row. \`Attr\` and \`Value\` have no decidable
equality, because a map holds a function, so a \`some\` answer keeps \`check\` or \`vcheck\`.`

/** The corpus as rows, in the `check` protocol. */
export const vectorRows = (
    admissions: readonly Vector[],
    refusals: readonly Refusal[],
    guards: readonly Guard[],
): RowFile<'writes' | 'writesNothing' | 'guards'> => ({
    forms: {
        writes: evaluationForms.writes,
        guards: evaluationForms.guards,
        writesNothing: evaluationForms.writesNothing,
    },
    rows: (shapes) => [
        ...admissions.flatMap(({ name, codec, value }) => {
            const attribute = orThrow(encodeAny(codec, value))
            const t = shapes.closed(leanClosedOf(codec, name), 'closed')
            const row = {
                name: leanIdent(name),
                form: 'writes' as const,
                row: `(${fuelFor(attribute)}, ${t}, ${leanValueOf(value, name)}, ${leanAttrOf(attribute, name)})`,
            }
            return recursive(codec)
                ? [
                      row,
                      {
                          name: leanIdent(`${name}__guarded`),
                          form: 'guards' as const,
                          row: `(${shapes.closed(leanGraphOf(codec, name), 'graph')}, true)`,
                      },
                  ]
                : [row]
        }),
        ...guards.map(({ name, codec, guarded }) => ({
            name: leanIdent(name),
            form: 'guards' as const,
            row: `(${shapes.closed(leanGraphOf(codec, name), 'graph')}, ${guarded})`,
        })),
        ...refusals.map(({ name, codec, value }) => {
            refusedBoth(name, codec, value)
            return {
                name: leanIdent(name),
                form: 'writesNothing' as const,
                row: `(${shapes.closed(leanClosedOf(codec, name), 'closed')}, ${leanValueOf(value, name)})`,
            }
        }),
    ],
})

/** Generated at gate time, never committed. */
export const leanVectorRowModule = (
    admissions: readonly Vector[],
    refusals: readonly Refusal[],
    guards: readonly Guard[],
): string =>
    leanRowModule({
        title: 'Differential-testing vectors, the full cross product',
        states: `Emitted by \`src/codec/lean/lean.ts\` from the shipped TypeScript codecs. A \`writes\`
row is one \`encode\` that this library performed, \`check n ((t.meaning (libTable noCallers)).e v) (some a) = .same\`. A
\`writesNothing\` row is a value that this library refuses, \`(t.meaning (libTable noCallers)).e v = none\`. A \`guards\` row
is the graph guard on the graph of a codec, \`g.guarded = b\`. ${admissions.length} admissions,
${refusals.length} refusals.`,
        checks: rowChecks,
        subject: 'corpus',
        file: vectorRows(admissions, refusals, guards),
    })

export const resolutionRows = (
    writes: readonly Resolution[],
    reads: readonly ReadResolution[],
    items: readonly ItemRead[],
): RowFile<'writes' | 'writesNothing' | 'reads' | 'readsNothing'> => ({
    forms: {
        writes: evaluationForms.writes,
        writesNothing: evaluationForms.writesNothing,
        reads: evaluationForms.reads,
        readsNothing: evaluationForms.readsNothing,
    },
    rows: (shapes) => {
        const read = (
            name: string,
            u: AnyCodec,
            attribute: AttributeValue,
            decode: () => unknown,
        ) => {
            const t = shapes.closed(leanClosedOf(u, name), 'closed')
            const a = leanAttrOf(attribute, name)
            const { did, read } = readOf(decode)
            return did
                ? {
                      name: leanIdent(name),
                      form: 'reads' as const,
                      row: `(noCallers, ${fuelForValue(read)}, ${t}, ${a}, ${leanValueOf(read, name)})`,
                  }
                : {
                      name: leanIdent(name),
                      form: 'readsNothing' as const,
                      row: `(noCallers, ${t}, ${a})`,
                  }
        }
        return [
            ...writes.map(({ name, union: u, value }) => {
                const t = shapes.closed(leanClosedOf(u, name), 'closed')
                const v = leanValueOf(value, name)
                const { wrote, written } = writeOf(u, value)
                return wrote
                    ? {
                          name: leanIdent(name),
                          form: 'writes' as const,
                          row: `(${fuelFor(written)}, ${t}, ${v}, ${leanAttrOf(written, name)})`,
                      }
                    : {
                          name: leanIdent(name),
                          form: 'writesNothing' as const,
                          row: `(${t}, ${v})`,
                      }
            }),
            ...reads.map((one) =>
                read(one.name, one.union, one.attribute, () =>
                    one.union.decode(one.attribute),
                ),
            ),
            ...items.map((one) =>
                read(one.name, one.dissection, carrying('M', one.item), () =>
                    itemOf(one.dissection).decode(one.item),
                ),
            ),
        ]
    },
})

/** Generated at gate time, never committed. */
export const leanResolutionRowModule = (
    writes: readonly Resolution[],
    reads: readonly ReadResolution[],
    items: readonly ItemRead[],
): string =>
    leanRowModule({
        title: 'Union resolution, model against library',
        states: `One row per (union, value) and (union, attribute) pair: the option
the model's \`select\` resolves to, against the one this library's resolver picked.
${writes.length} on the write side, ${reads.length} on the read side, and ${items.length} read through the
index of a dissection's tags. A read row states \`vcheck\`, the \`Value\` twin of \`check\`.`,
        checks: rowChecks,
        subject: 'corpus',
        file: resolutionRows(writes, reads, items),
    })

/** The row pins a caller's predicate. `veq_pin` proves that a predicate with the same answer equals its pin. */
export const readVerdictRows = (
    verdicts: readonly ReadVerdict[],
): RowFile<'admits'> => ({
    forms: { admits: evaluationForms.admits },
    rows: (shapes) =>
        verdicts.map((one) => {
            const { decodes, pin } = readVerdictOf(one)
            const t = shapes.row(
                (fn, made) =>
                    pin !== undefined && fn === pin.is
                        ? `(fun x => if veq ${pin.fuel} x (${pin.v}) = .same then ${pin.answer} else ${made} x)`
                        : made,
                'closed',
            )(one.codec, one.name)
            return {
                name: leanIdent(one.name),
                form: 'admits' as const,
                row: `(${t}, ${leanAttrOf(one.attribute, one.name)}, ${decodes})`,
            }
        }),
})

/** Generated at gate time, never committed. */
export const leanReadRowModule = (verdicts: readonly ReadVerdict[]): string =>
    leanRowModule({
        title: "Read verdicts, proposed to the model's read row",
        states: `One row per (codec, attribute) pair: \`AdmA t a\` equals whether
\`src/\`'s \`decode\` accepted it. All ${verdicts.length} pairs are asserted here. A caller's predicate is
\`π k\`, pinned at the value that the inner term reads where the host answered the predicate there.
\`veq_pin\` proves that a predicate with that answer equals its own pin, so the row at
\`π k := q0\` states the former theorem at each such \`q0\`.`,
        checks: rowChecks,
        subject: 'corpus',
        file: readVerdictRows(verdicts),
    })

/** The `decode` of a caller is `(κ n).2`, pinned at each value that `src/` asked it. `veq_pin` proves a map with the pinned answers equals its pin. */
export const legacyReadRows = (
    reads: readonly LegacyRead[],
    constructions: readonly LegacyConstruction[] = [],
    setConstructions: readonly SetConstruction[] = [],
    fillConstructions: readonly FillConstruction[] = [],
): RowFile<
    'reads' | 'readsNothing' | 'migrates' | 'legacyOk' | 'setElem' | 'fills'
> => ({
    forms: {
        reads: evaluationForms.reads,
        readsNothing: evaluationForms.readsNothing,
        migrates: evaluationForms.migrates,
        legacyOk: evaluationForms.legacyOk,
        setElem: evaluationForms.setElem,
        fills: evaluationForms.fills,
    },
    rows: (shapes) => [
        ...fillConstructions.map((one) => ({
            name: leanIdent(`fl_${one.name}`),
            form: 'fills' as const,
            row: `(${shapes.row(undefined, 'closed')(one.codec, one.name)}, ${fillsTyped(one.codec, one.name)})`,
        })),
        ...setConstructions.map((one) => ({
            name: leanIdent(`se_${one.name}`),
            form: 'setElem' as const,
            row: `(${shapes.row(undefined, 'closed')(one.element, one.name)}, ${one.built})`,
        })),
        ...constructions.map((one) => {
            const { l, r } = shapes.pair(
                one.current,
                one.from,
                one.name,
                'closed',
            )
            return {
                name: leanIdent(`lc_${one.name}`),
                form: 'legacyOk' as const,
                row: `(${l}, ${r}, ${one.built})`,
            }
        }),
        ...reads.flatMap(
            (one): Row<'reads' | 'readsNothing' | 'migrates'>[] => {
                const { read, written, again, table } = legacyReadOf(one)
                const t = shapes.row(undefined, 'closed')(one.codec, one.name)
                const a = leanAttrOf(one.attribute, one.name)
                if (failed(read))
                    return [
                        {
                            name: leanIdent(one.name),
                            form: 'readsNothing' as const,
                            row: `(${table}, ${t}, ${a})`,
                        },
                    ]
                const migrates = (
                    name: string,
                    from: string,
                    to: AttributeValue | CodecError | undefined,
                ): Row<'migrates'>[] =>
                    to === undefined
                        ? []
                        : [
                              {
                                  name: leanIdent(name),
                                  form: 'migrates' as const,
                                  row: failed(to)
                                      ? `(${table}, 1, ${t}, ${from}, none)`
                                      : `(${table}, ${fuelFor(to)}, ${t}, ${from}, some (${leanAttrOf(to, one.name)}))`,
                              },
                          ]
                // the second row migrates the first write: the model's migration is idempotent
                const migration = [
                    ...migrates(`mg_${one.name}`, a, written),
                    ...(written === undefined || failed(written)
                        ? []
                        : migrates(
                              `mg2_${one.name}`,
                              leanAttrOf(written, one.name),
                              again,
                          )),
                ]
                return [
                    {
                        name: leanIdent(one.name),
                        form: 'reads' as const,
                        row: `(${table}, ${fuelForValue(read)}, ${t}, ${a}, ${leanValueOf(read, one.name)})`,
                    },
                    ...migration,
                ]
            },
        ),
    ],
})

/** Generated at gate time, never committed. */
export const leanLegacyReadRowModule = (
    reads: readonly LegacyRead[],
    constructions: readonly LegacyConstruction[] = [],
    setConstructions: readonly SetConstruction[] = [],
    fillConstructions: readonly FillConstruction[] = [],
): string =>
    leanRowModule({
        title: 'The legacy read gate, model against library',
        states: `One row per (codec, attribute) pair, ${reads.length} in all. An older form of
another type is a \`held\` of a caller, whose \`decode\` is \`(κ n).2\` in the table of the row, pinned
at each value that \`src/\` asked it. \`veq_pin\` proves that a map with those answers equals its own
pin, so the row at \`κ := κ₀\` states the read at each such \`κ₀\`. The model reads the older answer
only where the current term writes the answer, and \`src/\` checks the same. One migration row
per read that \`src/\` answered: \`src/\` writes again the value that it read, and the model's
\`Codec.mig\` gives the same attribute, or nothing where \`src/\` refused the write. A second
migration row migrates that write again, so the rows state the idempotence of the migration at the
host. A row whose caller refused an \`encode\` states no migration. One row per
construction of a \`legacy\`, ${constructions.length} in all: the two terms, and whether \`src/\` builds the
declaration. \`Closed.legacyOk\` gives the same answer.
One row per construction of a \`set\` over an element, ${setConstructions.length} in all: the element,
and whether \`src/\` builds the set. The model builds the set where the member of the element is
\`S\`, \`N\` or \`B\`, and the member of a \`legacy\` is the member that its two terms agree on.
One row per object with a fill, ${fillConstructions.length} in all: the codec, and whether the codec of
each fill slot writes the constant of the slot in \`src/\`. The model reads \`Closed.fills\` at the
solution, the walk that the core obligations read.`,
        checks: rowChecks,
        subject: 'corpus',
        file: legacyReadRows(
            reads,
            constructions,
            setConstructions,
            fillConstructions,
        ),
    })

export type KeyPart =
    | undefined
    | { readonly kind: 'named'; readonly name: string; readonly value: string }
    | {
          readonly kind: 'shaped'
          readonly tag: string | undefined
          readonly value: string
      }

/**
 * What the host did with a row: it threw at an absent value, it threw at a segment that holds the
 * separator, it gave no key, or it gave a key.
 */
export type KeyOutcome =
    | { readonly kind: 'refused' }
    | { readonly kind: 'separator' }
    | { readonly kind: 'nothing' }
    | { readonly kind: 'key'; readonly key: string }

/**
 * **One arm of a key spec**: a leaf with the length of the spec and the parts that the host
 * evaluated for the item, a plain leaf with the length of the spec, the tag of each component and a
 * name and a label for each part that the key keeps, which the model evaluates at the item (see
 * `plainLabel`), the `null` arm, the arm that reads one attribute and gives its printed
 * value as the key, or the arm that the host lacks. A part of a plain leaf is a plain name or a path:
 * the emitter reads a path at the item and writes the flat name and the text in the item of the row.
 */
export type KeyArm =
    | {
          readonly kind: 'leaf'
          readonly full: number
          readonly tags: readonly (string | undefined)[]
          readonly parts: readonly KeyPart[]
      }
    | {
          readonly kind: 'plain'
          readonly full: number
          readonly tags: readonly string[]
          readonly parts: readonly (readonly [
              name: readonly string[],
              label: string,
          ])[]
      }
    | { readonly kind: 'null' }
    | { readonly kind: 'attr'; readonly name: readonly string[] }
    | { readonly kind: 'missing' }

/**
 * **A key spec as a tree**: an arm, or a match on one discriminator with an arm for each literal.
 * An arm of a match is a tree, so a match nests. A literal names one arm, as the keys of an object do.
 * A match of `cases` groups literals: each case holds a list of literals and one arm.
 */
export type KeyTree =
    | { readonly kind: 'arm'; readonly arm: KeyArm }
    | {
          readonly kind: 'match'
          readonly discriminator: readonly string[]
          readonly arms: readonly (readonly [string, KeyTree])[]
      }
    | {
          readonly kind: 'cases'
          readonly discriminator: readonly string[]
          readonly cases: readonly (readonly [readonly string[], KeyTree])[]
      }

/**
 * **One row of the key builder**: the key spec as a tree, with each leaf evaluated by the host for
 * the item, the printed attributes of the item that the tree reads, the options as the host read
 * them, the separator, and what the host gave. The parts of a leaf are the components of the spec
 * cut to the depth, each one read, as the model reads them: `printed` stops at the first absent
 * part, and `Good` tests the segments of the parts that it keeps. `lawful` says that the segments
 * have a segment and that none holds the separator. An attribute with the empty value is a
 * refusal of the builder and of the model, because a full key is not empty.
 */
export type KeyRow = {
    readonly name: string
    readonly tree: KeyTree
    readonly item: readonly (readonly [readonly string[], string])[]
    readonly allowPartial: boolean
    readonly enforce: boolean
    readonly separator: string
    readonly outcome: KeyOutcome
    readonly lawful: boolean
}

/**
 * What the host gave for a sort condition: no condition, a refusal, the equality on a key, or the
 * prefix match on a key.
 */
export type ConditionOutcome =
    | { readonly kind: 'nothing' }
    | { readonly kind: 'refused' }
    | { readonly kind: 'equals'; readonly key: string }
    | { readonly kind: 'prefix'; readonly key: string }

/** A value that holds the separator throws in the builder before the condition, so a row has no such value. */
export type ConditionRow = {
    readonly name: string
    readonly full: number
    readonly tags: readonly (string | undefined)[]
    readonly parts: readonly KeyPart[]
    readonly separator: string
    readonly outcome: ConditionOutcome
}

/** A host refusal is a throw, since a returned refusal gives no row. The member is `true` for a number. */
export type ItemOutcome =
    | { readonly kind: 'refused' }
    | {
          readonly kind: 'written'
          readonly attributes: readonly (readonly [
              string,
              readonly [boolean, string] | null,
          ])[]
      }

export type ItemKey = {
    readonly name: string
    readonly numeric: boolean
    readonly tree: KeyTree
}

export type AttrText =
    | { readonly kind: 's'; readonly value: string }
    | { readonly kind: 'n'; readonly value: string }
    | {
          readonly kind: 'm'
          readonly entries: readonly (readonly [string, AttrText])[]
      }

/** A key of the member `B` is outside the rows, as it is outside the model. */
export type ItemRow = {
    readonly name: string
    readonly keys: readonly ItemKey[]
    readonly value: AttrText
    readonly separator: string
    readonly outcome: ItemOutcome
}

const leanTag = (tag: string | undefined): string =>
    tag === undefined ? 'none' : `(some ${leanString(tag)})`

const leanKeyPart = (part: KeyPart): string =>
    part === undefined
        ? 'none'
        : part.kind === 'named'
          ? `some (.named ${leanString(part.name)} ${leanString(part.value)})`
          : `some (.shaped ${part.tag === undefined ? 'none' : `(some ${leanString(part.tag)})`} ${leanString(part.value)})`

/** Both row emitters call this, so the label has one statement. The model holds no case rule. */
export const plainLabel = (path: readonly string[]): string =>
    (path[path.length - 1] ?? '').toUpperCase()

/** A name holds any character, a `.` included, so a path is a list of names. */
const leanNames = (path: readonly string[]): string =>
    `[${path.map(leanString).join(', ')}]`

const leanPlainParts = (
    parts: readonly (readonly [readonly string[], string])[],
): string =>
    parts
        .map(([n, label]) => `Part.named ${leanNames(n)} ${leanString(label)}`)
        .join(', ')

const leanKeyArm = (arm: KeyArm): string =>
    arm.kind === 'leaf'
        ? `.leaf (.const ${arm.full} [${arm.tags.map(leanTag).join(', ')}] [${arm.parts.map(leanKeyPart).join(', ')}])`
        : arm.kind === 'plain'
          ? `.leaf ⟨${arm.full}, [${leanPlainParts(arm.parts)}], [${arm.tags.map((tag) => leanTag(tag)).join(', ')}]⟩`
          : arm.kind === 'attr'
            ? `.attr ${leanNames(arm.name)}`
            : `.${arm.kind}`

const leanKeyTree = (tree: KeyTree): string =>
    tree.kind === 'arm'
        ? `.arm (${leanKeyArm(tree.arm)})`
        : tree.kind === 'cases'
          ? `.match_ ${leanNames(tree.discriminator)} (KeySpec.ofCases [${tree.cases
                .map(
                    ([literals, arm]) =>
                        `([${literals.map(leanString).join(', ')}], ${leanKeyTree(arm)})`,
                )
                .join(', ')}])`
          : `.match_ ${leanNames(tree.discriminator)} (KeySpec.ofList [${tree.arms
                .map(
                    ([literal, arm]) =>
                        `(${leanString(literal)}, ${leanKeyTree(arm)})`,
                )
                .join(', ')}])`

const leanAttr = (attr: AttrText): string =>
    attr.kind === 's'
        ? `Attr.s ${leanString(attr.value)}`
        : attr.kind === 'n'
          ? `Attr.n (WFNumeral.of ${leanString(attr.value)})`
          : `mapValue [${attr.entries.map(([name, value]) => `(${leanString(name)}, ${leanAttr(value)})`).join(', ')}]`

const leanItemOutcome = (outcome: ItemOutcome): string =>
    outcome.kind === 'refused'
        ? '.refused'
        : `.written [${outcome.attributes
              .map(
                  ([name, attribute]) =>
                      `(${leanString(name)}, ${
                          attribute === null
                              ? 'none'
                              : `some (${attribute[0]}, ${leanString(attribute[1])})`
                      })`,
              )
              .join(', ')}]`

const leanConditionOutcome = (outcome: ConditionOutcome): string =>
    outcome.kind === 'equals' || outcome.kind === 'prefix'
        ? `.${outcome.kind} ${leanString(outcome.key)}`
        : `.${outcome.kind}`

const leanKeyOutcome = (outcome: KeyOutcome): string =>
    outcome.kind === 'key'
        ? `.key ${leanString(outcome.key)}`
        : `.${outcome.kind}`

/**
 * A row is a structure of `Calculus.Bridge.KeyRows`. The model has no multi-character separator, so a row of one is refused.
 * Generated at gate time and elaborated, never committed.
 */
export const leanKeyModule = (
    rows: readonly KeyRow[],
    conditions: readonly ConditionRow[] = [],
    items: readonly ItemRow[] = [],
): string => {
    const chars = rows.map((row) => [...row.separator])
    const bad = chars.findIndex((c) => c.length !== 1)
    if (bad >= 0) {
        return refuse(
            'key',
            `the model has a one-character separator, and the row ${rows[bad]?.name} has another`,
        )
    }
    const conditionChars = conditions.map((row) => [...row.separator])
    const badCondition = conditionChars.findIndex((c) => c.length !== 1)
    if (badCondition >= 0) {
        return refuse(
            'condition',
            `the model has a one-character separator, and the row ${conditions[badCondition]?.name} has another`,
        )
    }
    const itemChars = items.map((row) => [...row.separator])
    const badItem = itemChars.findIndex((c) => c.length !== 1)
    if (badItem >= 0) {
        return refuse(
            'item',
            `the model has a one-character separator, and the row ${items[badItem]?.name} has another`,
        )
    }
    const itemLines = items.map(
        (row, i) =>
            `  { name := ${leanString(row.name)},
    keys := [${row.keys
        .map(
            (key) =>
                `{ name := ${leanString(key.name)}, numeric := ${key.numeric}, spec := ${leanKeyTree(key.tree)} }`,
        )
        .join(', ')}],
    value := ${leanAttr(row.value)},
    sep := Char.ofNat ${(itemChars[i]?.[0] ?? '').codePointAt(0)},
    host := ${leanItemOutcome(row.outcome)} }`,
    )
    const conditionLines = conditions.map(
        (row, i) =>
            `  { name := ${leanString(row.name)}, full := ${row.full},
    tags := [${row.tags.map(leanTag).join(', ')}],
    parts := [${row.parts.map(leanKeyPart).join(', ')}],
    sep := Char.ofNat ${(conditionChars[i]?.[0] ?? '').codePointAt(0)},
    host := ${leanConditionOutcome(row.outcome)} }`,
    )
    const lines = rows.map(
        (row, i) =>
            `  { name := ${leanString(row.name)}, spec := ${leanKeyTree(row.tree)},
    item := [${row.item.map(([name, value]) => `(${leanNames(name)}, ${leanString(value)})`).join(', ')}],
    allowPartial := ${row.allowPartial}, enforce := ${row.enforce}, sep := Char.ofNat ${(chars[i]?.[0] ?? '').codePointAt(0)},
    host := ${leanKeyOutcome(row.outcome)}, lawful := ${row.lawful} }`,
    )
    return leanModule(`import Calculus.Bridge.KeyRows
import Calculus.Bridge.ConditionRows
import Calculus.Bridge.ItemRows

/-!
# The derived keys of the pool, checked in the model

**Generated — do not edit.** One row per sampled item and option of a key spec of the pool: the
key spec as a tree, the attributes of the item that the tree reads, the options, the separator, and
what the builder gave. A leaf of plain components holds the name and the label of each component, and
the model reads each name at the item. A leaf with a tag, a transform or a default holds the parts
that the key builder of \`src/\` evaluated. The rows are in lists of ${rowsPerList}, each with its
check. The checker of a list selects the arm that the item reaches, and states that \`DerivedKey.build\` gives the
segments that the builder joined, that the join of the segments is the key of the builder, and that
the read of the key gives the segments back exactly where the row says so. A row where the builder
threw at an absent value, at an absent discriminator or at a literal that names no arm states that the
model gives no segments. A row where the builder threw at
a segment that holds the separator states that the model's segments hold it. A row of an attribute
with the empty value states that the model gives no key, as the builder does. A row of a \`null\` arm
states that the model gives no key, as the builder does. A row reads sampled items, so the row states a witness and not the law.
-/

namespace Calculus

open DerivedKey

${listsOf(lines)
    .map(
        (list, index) => `set_option maxRecDepth ${leanMaxRecDepth} in
set_option maxHeartbeats ${leanMaxHeartbeats} in
def keyRows${index} : List KeyRow := [
${list.join(',\n')}]

theorem keyRows${index}_check : failingKeys keyRows${index} = [] := kernel_rfl%

#eval (failingKeys keyRows${index}).forM IO.println
`,
    )
    .join('\n')}
/-- The sort conditions of the pool: what the builder of \`src/\` gave for the parts of an item. A
    row states that the model gives the same condition: none where no part is given, a refusal where
    a part prints after an absent part, and the equality or the prefix otherwise. -/
def conditionRows : List ConditionRow := [
${conditionLines.join(',\n')}]

theorem conditionRows_check : failingConditions conditionRows = [] := kernel_rfl%

#eval (failingConditions conditionRows).forM IO.println

/-- The items of the pool: what \`encode\` of a table item of \`src/\` did for the keys of an entry. A row states that
    the model builds the same key part: a refusal where a key is refused, and at each key name no
    attribute, or the text at the member. -/
def itemRows : List ItemRow := [
${itemLines.join(',\n')}]

theorem itemRows_check : failingItems libraryView itemRows = [] := kernel_rfl%

#eval (failingItems libraryView itemRows).forM IO.println

end Calculus
`)
}

type UpdateArm =
    | {
          readonly kind: 'components'
          readonly names: readonly (readonly string[])[]
      }
    | { readonly kind: 'null' }
    | { readonly kind: 'attr'; readonly name: readonly string[] }
    | { readonly kind: 'missing' }

export type UpdateTree =
    | { readonly kind: 'arm'; readonly arm: UpdateArm }
    | {
          readonly kind: 'match'
          readonly discriminator: readonly string[]
          readonly arms: readonly (readonly [string, UpdateTree])[]
      }

/** **One key of a schema**: the name, whether its member is a number, the spec as a tree, and whether the key addresses the table. */
export type SchemaKey = {
    readonly name: string
    readonly numeric: boolean
    readonly tree: UpdateTree
    readonly ofTable: boolean
}

/** **One key of an update row**: the key, and the components that `keyComponents` read at the item that the update reads. */
export type UpdateKey = SchemaKey & {
    readonly footprint: readonly (readonly string[])[]
}

/** `true` marks a number member, as in `ItemOutcome`. A `null` attribute removes the key. */
export type UpdateOutcome =
    | { readonly kind: 'decided' }
    | { readonly kind: 'rewrite' }
    | { readonly kind: 'unbuilt' }
    | {
          readonly kind: 'patch'
          readonly entries: readonly (readonly [
              string,
              readonly [boolean, string] | null,
          ])[]
      }

export type UpdateRow = {
    readonly name: string
    readonly keys: readonly UpdateKey[]
    readonly decided: readonly (readonly [readonly string[], string])[]
    /** A written value, or `null` where the change removes the attribute. */
    readonly changed: readonly (readonly [readonly string[], string | null])[]
    readonly separator: string
    readonly outcome: UpdateOutcome
}

/**
 * **A row of the update over a slice**: the keys, the values that every variant decides, the tag and
 * the literals of the slice, the change, and what `keyUpdates` of the slice gave. `null` is the
 * refusal where two variants of the slice give different updates.
 */
export type SliceUpdateRow = {
    readonly name: string
    readonly keys: readonly SchemaKey[]
    readonly decided: readonly (readonly [readonly string[], string])[]
    readonly tag: readonly string[]
    readonly literals: readonly string[]
    readonly changed: readonly (readonly [readonly string[], string | null])[]
    readonly separator: string
    readonly outcome: UpdateOutcome | null
}

const leanUpdateArm = (arm: UpdateArm): string =>
    arm.kind === 'components'
        ? `.leaf ⟨${arm.names.length}, [${leanPlainParts(
              arm.names.map((n) => [n, plainLabel(n)]),
          )}], [${arm.names.map((n) => `some ${leanString(plainLabel(n))}`).join(', ')}]⟩`
        : arm.kind === 'attr'
          ? `.attr ${leanNames(arm.name)}`
          : `.${arm.kind}`

const leanUpdateTree = (tree: UpdateTree): string =>
    tree.kind === 'arm'
        ? `Tree.arm (${leanUpdateArm(tree.arm)})`
        : `Tree.match_ ${leanNames(tree.discriminator)} [${tree.arms
              .map(
                  ([literal, arm]) =>
                      `(${leanString(literal)}, ${leanUpdateTree(arm)})`,
              )
              .join(', ')}]`

const leanPairs = (
    pairs: readonly (readonly [readonly string[], string])[],
): string =>
    `[${pairs.map(([name, value]) => `(${leanNames(name)}, ${leanString(value)})`).join(', ')}]`

const leanChanges = (
    pairs: readonly (readonly [readonly string[], string | null])[],
): string =>
    `[${pairs
        .map(
            ([name, value]) =>
                `(${leanNames(name)}, ${value === null ? 'none' : `some ${leanString(value)}`})`,
        )
        .join(', ')}]`

const leanUpdateOutcome = (outcome: UpdateOutcome): string =>
    outcome.kind === 'patch'
        ? `.patch [${outcome.entries
              .map(
                  ([name, key]) =>
                      `(${leanString(name)}, ${key === null ? 'none' : `some (${key[0]}, ${leanString(key[1])})`})`,
              )
              .join(', ')}]`
        : `.${outcome.kind}`

const leanSchemaKey = (key: SchemaKey): string =>
    `name := ${leanString(key.name)}, numeric := ${key.numeric}, tree := ${leanUpdateTree(key.tree)}, ofTable := ${key.ofTable}`

/**
 * A row is a structure of `Calculus.Bridge.UpdateRows`, and so is a slice row. The separator is one
 * character, as in a key row. Generated at gate time and elaborated, never committed.
 */
export const leanUpdateModule = (
    rows: readonly UpdateRow[],
    slices: readonly SliceUpdateRow[],
): string => {
    const all = [...rows, ...slices]
    const bad = all.findIndex((row) => [...row.separator].length !== 1)
    if (bad >= 0) {
        return refuse(
            'update',
            `the model has a one-character separator, and the row ${all[bad]?.name} has another`,
        )
    }
    const sep = (separator: string): string =>
        `Char.ofNat ${separator.codePointAt(0)}`
    const lines = rows.map(
        (row) =>
            `  { name := ${leanString(row.name)},
    keys := [${row.keys
        .map(
            (key) =>
                `{ ${leanSchemaKey(key)}, footprint := [${key.footprint.map(leanNames).join(', ')}] }`,
        )
        .join(',\n      ')}],
    decided := ${leanPairs(row.decided)}, changed := ${leanChanges(row.changed)},
    sep := ${sep(row.separator)}, host := ${leanUpdateOutcome(row.outcome)} }`,
    )
    const sliceLines = slices.map(
        (row) =>
            `  { name := ${leanString(row.name)},
    keys := [${row.keys.map((key) => `{ ${leanSchemaKey(key)} }`).join(',\n      ')}],
    decided := ${leanPairs(row.decided)}, tag := ${leanNames(row.tag)},
    literals := [${row.literals.map(leanString).join(', ')}], changed := ${leanChanges(row.changed)},
    sep := ${sep(row.separator)}, host := ${row.outcome === null ? 'none' : `some (${leanUpdateOutcome(row.outcome)})`} }`,
    )
    return leanModule(`import Calculus.Bridge.UpdateRows

/-!
# The key updates of the pool, checked in the model

**Generated — do not edit.** One row for each change of a schema: the keys as trees, the components
that \`keyComponents\` read at the item that the update reads, the values that the codec decides, the
change, and what \`keyUpdates\` of \`src/\` gave. The checker of the list states that the footprint of
each key at that item is the set that the host read, and that \`update\` of the model gives the result
of the host: a refusal of the same kind, or the same patch, where each written key is the attribute
at the member of the key, and a removed key has no value. A row reads one change, so the row states
a witness and not the law.

A slice row reads \`keyUpdates\` of a slice of a tagged codec. The checker of the slice rows states
that \`updateSlice\` of the model gives the result of the host, and no verdict where the host refuses
a change because two variants of the slice disagree.
-/

namespace Calculus

open DerivedKey

set_option maxRecDepth ${leanMaxRecDepth} in
set_option maxHeartbeats ${leanMaxHeartbeats} in
def updateRows : List UpdateRow := [
${lines.join(',\n')}]

theorem updateRows_check : failingUpdates updateRows = [] := kernel_rfl%

#eval (failingUpdates updateRows).forM IO.println

set_option maxRecDepth ${leanMaxRecDepth} in
set_option maxHeartbeats ${leanMaxHeartbeats} in
def sliceRows : List SliceUpdateRow := [
${sliceLines.join(',\n')}]

theorem sliceRows_check : failingSlices sliceRows = [] := kernel_rfl%

#eval (failingSlices sliceRows).forM IO.println

end Calculus
`)
}
