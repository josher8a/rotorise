/**
 * The static types of `extract`, `exclude`, `narrow`, `drop` and `at`, checked against the run time.
 *
 * Each root of the pool prints as library calls in a generated TypeScript file. Each check states one
 * decision of the run time. Where the run time refuses, the line sits under `@ts-expect-error`, or
 * has no directive when the row is `bare`: the error of the line is then the verdict.
 *
 * The roots go in the order of the hash of their Lean print, so a reorder of the pool moves no line.
 * A declaration takes the hash of its own content, so two equal declarations get one id.
 *
 * `TypeUnemittable` is thrown, never guessed around: a form that this module cannot print would
 * compare a codec that the library did not build.
 */
import { createHash } from 'node:crypto'
import { isDeepStrictEqual } from 'node:util'
import { DynamoNumber, memberOf } from '../attribute'
import { codecOfTerm } from '../capabilities'
import type { AnyCodec } from '../codec'
import {
    binary,
    boolean,
    encodeAny,
    legacy,
    object,
    string,
    union,
} from '../codec'
import { meetResult } from '../meet'
import { CodecError, failed } from '../result'
import { below } from '../separation'
import type { Literal, Term, TermNode } from '../term'
import {
    componentsOf,
    type Field,
    ground,
    isBase,
    isLeaf,
    kindName,
    nodeOf,
    onCycle,
    optionsOf,
    sameTerm,
    targetOf,
    unionAlternatives,
} from '../term'
import { arbitraryOf, rngFrom } from '../testing'
import { own } from '../value'
import { callOf, unreadable } from './alphabet'
import type { PathStep, PathVectors, SliceCase } from './lean'
import { hostAt, LeanUnemittable, leanClosedOf } from './lean'

export class TypeUnemittable extends Error {
    readonly at: string
    readonly reason: string
    constructor(at: string, reason: string) {
        super(`cannot emit TypeScript for ${at}: ${reason}`)
        this.name = 'TypeUnemittable'
        this.at = at
        this.reason = reason
    }
}

const refuse = (at: string, reason: string): never => {
    throw new TypeUnemittable(at, reason)
}

type Verdict = 'accept' | 'refuse'

/** A row with `after` gives no verdict where the row that `after` names disagrees. */
type TypeRow = {
    readonly id: string
    readonly file: string
    readonly line: number
    readonly expect: Verdict
    readonly after?: string | readonly string[]
    /** A refusal with no directive on the line before: the error of the line is the verdict. */
    readonly bare?: boolean
    /** The 1-based column of the line where the first error of a bare row must start. */
    readonly hop?: number
}

/** A string literal. JSON escapes each line break, so one declaration stays on one line. */
const quoted = (s: string): string => JSON.stringify(s)

const keyText = (s: string): string =>
    /^[A-Za-z_$][\w$]*$/.test(s) ? s : quoted(s)

const numeralText = (v: DynamoNumber): string =>
    `orThrow(DynamoNumber.from(${quoted(String(v))}))`

const bytesText = (v: Uint8Array): string =>
    `new Uint8Array([${Array.from(v).join(', ')}])`

const valueText = (v: unknown, at: string): string => {
    if (v === undefined) return 'undefined'
    if (v === null) return 'null'
    if (typeof v === 'string') return quoted(v)
    if (typeof v === 'boolean') return String(v)
    if (typeof v === 'number')
        return Number.isFinite(v)
            ? String(v)
            : refuse(at, 'a fill that is no finite number')
    if (v instanceof DynamoNumber) return numeralText(v)
    if (v instanceof Uint8Array) return bytesText(v)
    // a const assertion keeps each literal member, as the type of a literal set reads it
    if (v instanceof Set) {
        const members: readonly unknown[] = [...v]
        return `new Set([${members.map((x) => valueText(x, at)).join(', ')}] as const)`
    }
    if (Array.isArray(v)) {
        const items: readonly unknown[] = v
        return `[${items.map((x) => valueText(x, at)).join(', ')}]`
    }
    if (typeof v === 'object')
        return `{ ${Object.entries(v)
            .map(([k, x]) => `${keyText(k)}: ${valueText(x, at)}`)
            .join(', ')} }`
    return refuse(at, `a fill of type ${typeof v}`)
}

const isLiteral = (t: Term): t is Literal =>
    t.kind === 'prim' && t.v !== undefined

const literalArgument = (l: Literal): string => {
    switch (l.base) {
        case 'string':
            return quoted(l.v)
        case 'number':
            return numeralText(l.v)
        case 'boolean':
            return String(l.v)
        case 'binary':
            return bytesText(l.v)
    }
}

/**
 * **A union of literals at one base prints as one call**, as `string('a', 'b')` builds it. Two
 * options at one value are two codecs, which a constructor of alternatives refuses, so such a
 * union prints as a `union`.
 */
const literalCall = (
    ts: readonly Term[],
): { readonly base: Literal['base']; readonly args: string } | undefined => {
    if (!ts.every(isLiteral)) return undefined
    const base = ts[0]?.base
    if (base === undefined || !ts.every((l) => l.base === base))
        return undefined
    const args = ts.map(literalArgument)
    if (new Set(args).size < args.length) return undefined
    return { base, args: args.join(', ') }
}

const literalText = (ts: readonly Term[]): string | undefined => {
    const call = literalCall(ts)
    return call && `${ground[call.base].ctor}(${call.args})`
}

const stringLiterals = (t: Term): readonly string[] | undefined => {
    const alts = unionAlternatives(optionsOf(t))
    return alts?.base === 'string' ? alts.ls : undefined
}

const numberLiterals = (t: Term): readonly number[] | undefined => {
    const alts = unionAlternatives(optionsOf(t))
    return alts?.base === 'number'
        ? // each numeral literal holds a DynamoNumber, whose string form is its numeral
          alts.ls.map((one) => Number(String(one)))
        : undefined
}

type Ref = TermNode<'ref'>

const isBinder = (t: Term): t is Ref => t.kind === 'ref' && onCycle(t)

type Declaration = {
    readonly kind: string
    readonly content: string
    readonly line: string
    /** The term that the line spells. A scope, a predicate and a reader spell no one term. */
    readonly term: Term | undefined
}

/** A term that two roots reach is one constant. The type checker reads its type one time. */
type Shared = {
    readonly names: Map<Term, string>
    readonly state: Map<Term, 'progress' | 'done'>
    readonly adapters: Map<unknown, string>
    /** The constant of each predicate and older reader of a caller. */
    readonly code: Map<unknown, string>
    readonly sccs: ReadonlyMap<Term, Scc>
}

/**
 * A component prints as one `scope`. Its entries are the terms with a `ref`, a root, a parent outside
 * the component, or two parents. Each other term prints in place inside its one parent.
 */
type Scc = {
    readonly members: ReadonlySet<Term>
    readonly keys: ReadonlyMap<Term, string>
    name?: string
    state?: 'progress' | 'done'
}

const sccsOf = (roots: readonly Term[]): ReadonlyMap<Term, Scc> => {
    const out = new Map<Term, Scc>()
    for (const { members, keys } of componentsOf(roots)) {
        const scc: Scc = { members, keys }
        for (const m of members) out.set(m, scc)
    }
    return out
}

export const shared = (roots: readonly Term[]): Shared => ({
    names: new Map(),
    state: new Map(),
    adapters: new Map(),
    code: new Map(),
    sccs: sccsOf(roots),
})

/**
 * **A cycle prints as one `scope`.** A term outside the component names an entry as a member of
 * the constant of the scope.
 */
export const printerOf = (
    { names, state, adapters, code, sccs }: Shared,
    prefix: string,
    at: string,
) => {
    const declarations: Declaration[] = []
    let fresh = 0

    const full = (local: string): string => `${prefix}_${local}`
    const declare = (
        kind: string,
        content: string,
        line: string,
        term: Term | undefined,
    ): void => {
        declarations.push({ kind, content, line, term })
    }
    const lean = (t: Term): string =>
        leanClosedOf(codecOfTerm(t), at, freshBound())
    const nameOf = (t: Term): string => {
        let n = names.get(t)
        if (n === undefined) {
            n = full(`h${fresh++}`)
            names.set(t, n)
        }
        return n
    }
    const ref = (t: Term): string => {
        if (isLeaf(t)) return print(t, inline)
        const scc = sccs.get(t)
        if (scc !== undefined && t.kind !== 'ref') return entryOf(scc, t)
        const n = nameOf(t)
        const now = state.get(t)
        if (now === 'done') return n
        if (now === 'progress')
            return refuse(at, 'a constant that reads itself')
        state.set(t, 'progress')
        // a `ref` of a cycle names the entry that is its target: the scope is declared first
        const body = scc === undefined ? print(t, ref) : entryOf(scc, chase(t))
        declare('constant', lean(t), `export const ${n} = ${body}`, t)
        state.set(t, 'done')
        return n
    }

    const chase = (t: Term): Term => {
        const node = nodeOf(t)
        return node.kind === 'ref'
            ? refuse(at, 'a chain of thunks that returns no term')
            : node
    }

    const entryOf = (scc: Scc, t: Term): string => {
        const key = scc.keys.get(t)
        if (key === undefined)
            return refuse(at, 'a term of a cycle that no entry names')
        return `${scopeOf(scc)}.${key}`
    }

    /** Declared after each constant that its entries read: a `const` is not hoisted. */
    const scopeOf = (scc: Scc): string => {
        if (scc.state === 'done' && scc.name !== undefined) return scc.name
        if (scc.state === 'progress')
            return refuse(at, 'a scope that reads itself')
        scc.state = 'progress'
        const entries = [...scc.keys].map(
            ([t, key]) => `${key}: ${member(scc, t)}`,
        )
        const name = full(`sc${fresh++}`)
        declare(
            'scope',
            // sorted: the keys of a scope come in the order that the walk of the roots reached them
            [...scc.keys.keys()]
                .map(lean)
                .sort()
                .join(' | '),
            `export const ${name} = scope({ ${entries.join(', ')} })`,
            undefined,
        )
        scc.name = name
        scc.state = 'done'
        return name
    }

    const member = (scc: Scc, t: Term): string =>
        print(t, (c) => {
            if (isLeaf(c)) return print(c, inline)
            if (sccs.get(c) !== scc) return ref(c)
            const target = chase(c)
            const key = scc.keys.get(target)
            // a scope member names a sibling entry by its key string
            if (key !== undefined && (c.kind === 'ref' || target === c))
                return `ref('${key}')`
            if (c.kind === 'ref')
                return refuse(
                    at,
                    'a thunk of a cycle whose target no entry names',
                )
            return member(scc, c)
        })

    const typeText = (t: Term): string => {
        const scc = sccs.get(t)
        if (scc === undefined) return `Decoded<typeof ${ref(t)}>`
        if (t.kind === 'ref') return typeText(chase(t))
        if (scc.keys.has(t)) return `Decoded<typeof ${entryOf(scc, t)}>`
        switch (t.kind) {
            case 'object': {
                const fields = Object.entries(t.body.fields).map(([k, f]) => {
                    const x = typeText(f.def)
                    if (f.mark === 'optional')
                        return `readonly ${keyText(k)}?: ${x}`
                    if (f.mark === 'undefinable')
                        return `readonly ${keyText(k)}: ${x} | undefined`
                    return `readonly ${keyText(k)}: ${x}`
                })
                const body = `{ ${fields.join('; ')} }`
                if (t.body.rest === undefined) return body
                // the index admits the declared fields too, as the decoded type of the library does
                const declared = Object.values(t.body.fields).map((f) =>
                    f.mark === 'optional'
                        ? `${typeText(f.def)} | undefined`
                        : typeText(f.def),
                )
                return `(${body} & { readonly [name: string]: ${[typeText(t.body.rest), ...declared].join(' | ')} })`
            }
            case 'list': {
                if (
                    t.spread !== undefined &&
                    t.pre.length === 0 &&
                    t.suf.length === 0
                )
                    return `readonly (${typeText(t.spread)})[]`
                const parts = [
                    ...t.pre.map(typeText),
                    ...(t.spread === undefined
                        ? []
                        : [`...(${typeText(t.spread)})[]`]),
                    ...t.suf.map(typeText),
                ]
                return `readonly [${parts.join(', ')}]`
            }
            case 'union':
                return t.options.map((o) => `(${typeText(o)})`).join(' | ')
            case 'held':
                return typeText(t.outer)
            case 'refine':
            case 'legacy':
                return typeText(t.inner)
            default:
                return refuse(at, `the type of a ${t.kind} over a binder`)
        }
    }

    /** A caller's adapter prints as the call of `alphabet.ts` that made it, so the run time can build the codec. */
    const adapterOf = (t: TermNode<'held'>) => {
        let name = adapters.get(t.adapt)
        if (name === undefined) {
            const call = callOf(t.adapt)
            if (call === undefined)
                return refuse(at, 'an adapter that `alphabet.ts` did not make')
            name = full(`adapter${fresh++}`)
            declare(
                'adapter',
                lean(t),
                `export const ${name} = ${call(typeText(t.outer), typeText(t.inner))}`,
                t,
            )
            adapters.set(t.adapt, name)
        }
        return name
    }

    /**
     * A predicate or an older reader prints as the call that `alphabet.ts` gives it, one constant for
     * each object. `value` is the type text of the value that a reader gives.
     */
    const codeOf = (
        value: unknown,
        kind: 'predicate' | 'reader',
        type = '',
    ) => {
        let name = code.get(value)
        if (name === undefined) {
            const call = callOf(value)
            if (call === undefined)
                return refuse(at, `a ${kind} that \`alphabet.ts\` did not make`)
            name = full(`${kind}${fresh++}`)
            declare(
                kind,
                kind,
                `export const ${name} = ${call(type, '')}`,
                undefined,
            )
            code.set(value, name)
        }
        return name
    }

    /** `sub` prints each child: `ref` declares the child, and `inline` writes it in place. */
    const print = (t: Term, sub: (t: Term) => string): string => {
        // `codecs.ts` declares each constant of caller code. An inline term is text of a check file,
        // which reads `codecs.ts` as `C`.
        const declared = (name: string) => (sub === inline ? `C.${name}` : name)
        switch (t.kind) {
            case 'prim':
                return t.v === undefined
                    ? ground[t.base].ctor
                    : (literalText([t]) ?? refuse(at, 'a literal'))
            case 'opaq':
                return 'opaque'
            case 'never':
                return 'never'
            case 'set': {
                const e = t.elem
                if (isBase(e, 'string')) return 'set(string)'
                if (isBase(e, 'number')) return 'set(dynamoNumber)'
                if (isBase(e, 'binary')) return 'set(binary)'
                if (
                    e.kind === 'held' &&
                    e.via === 'decimalText' &&
                    isBase(e.inner, 'number')
                )
                    return 'set(decimal)'
                const call = literalCall(optionsOf(e))
                if (call?.base === 'string') return `set(string(${call.args}))`
                return refuse(at, `a set of ${kindName(e)}`)
            }
            case 'list': {
                if (
                    t.spread !== undefined &&
                    t.pre.length === 0 &&
                    t.suf.length === 0
                )
                    return `array(${sub(t.spread)})`
                return `list(${[
                    ...t.pre.map(sub),
                    ...(t.spread === undefined
                        ? []
                        : [`spread(${sub(t.spread)})`]),
                    ...t.suf.map(sub),
                ].join(', ')})`
            }
            case 'held': {
                if (t.via === 'decimalText') {
                    if (isBase(t.inner, 'number')) return 'decimal'
                    const ls = stringLiterals(t.outer)
                    return ls === undefined
                        ? refuse(at, 'a decimal over a non-literal')
                        : `decimal(${ls.map(quoted).join(', ')})`
                }
                if (t.via === 'opaqueLossy') return "opaque('lossy')"
                if (t.via === 'opaqueRefuse') return "opaque('refuse')"
                if (t.via === 'native') return 'native'
                if (t.via === 'float') {
                    if (isBase(t.inner, 'number')) return 'number'
                    const ns = numberLiterals(t.inner)
                    return ns === undefined
                        ? refuse(at, 'a number over a non-literal')
                        : `number(${ns.join(', ')})`
                }
                return `held(${sub(t.inner)}, ${sub(t.outer)}, ${declared(adapterOf(t))})`
            }
            case 'refine':
                return `refine(${sub(t.inner)}, ${declared(codeOf(t.q.is, 'predicate'))})`
            case 'legacy':
                return t.r === undefined
                    ? `legacy({ current: ${sub(t.inner)}, older: ${sub(t.from)} })`
                    : `legacy({ current: ${sub(t.inner)}, older: { from: ${sub(t.from)}, decode: ${declared(codeOf(t.r, 'reader', typeText(t.inner)))} } })`
            // a `ref` that closes no cycle prints under its own scope: the type reads a key pinned
            // through a `ref` as unpinned. A clause prints the target, because a clause holds no scope.
            case 'ref': {
                const target = targetOf(t)
                if (target === undefined) return "ref('Undeclared')"
                if (sub === inline && isBinder(t))
                    return refuse(at, 'a binder in a clause')
                // the host refuses a declared `never` by the term it reads, and a `ref` hides the
                // term: the print keeps a `ref` where its target would be that `never`
                if (sub !== inline && target.kind === 'never')
                    return "scope({ At: ref('It'), It: never }).At"
                if (sub !== inline)
                    return `scope({ At: ref('It'), It: ${sub(target)} }).At`
                return sub(target)
            }
            case 'object': {
                const fields = Object.entries(t.body.fields).map(([k, f]) => {
                    const x = sub(f.def)
                    if (f.mark === 'optional')
                        return `${keyText(k)}: optional(${x})`
                    if (f.mark === 'undefinable')
                        return `${keyText(k)}: undefinable(${x})`
                    if (f.mark === 'fill')
                        return `${keyText(k)}: fill(${x}, ${valueText(f.v, at)})`
                    return `${keyText(k)}: ${x}`
                })
                const spec = `{ ${fields.join(', ')} }`
                return t.body.rest === undefined
                    ? `object(${spec})`
                    : `object(${spec}, [string, optional(${sub(t.body.rest)})])`
            }
            case 'union':
                return (
                    literalText(t.options) ??
                    `union([${t.options.map(sub).join(', ')}])`
                )
        }
    }

    const inline = (t: Term): string => print(t, inline)

    return {
        declarations,
        full,
        constant: (local: string, kind: string, t: Term): void => {
            declare(kind, lean(t), `export const ${full(local)} = ${ref(t)}`, t)
        },
        line: (kind: string, t: Term, line: string): void =>
            declare(kind, lean(t), line, t),
        clause: (codec: AnyCodec): string => inline(codec.def),
        term: inline,
    }
}

type Check = Omit<TypeRow, 'file' | 'line'> & { readonly at: number }

type Block = { readonly lines: string[]; readonly checks: Check[] }

const block = (): Block => ({ lines: [], checks: [] })

const assert = (b: Block, row: Omit<Check, 'at'>, text: string): void => {
    if (row.expect === 'refuse') b.lines.push('// @ts-expect-error')
    b.lines.push(text)
    b.checks.push({ ...row, at: b.lines.length })
}

/** A refusal that no directive hides: the checker reads the error of the line and where it starts. */
const assertBare = (b: Block, row: Omit<Check, 'at'>, text: string): void => {
    b.lines.push(text)
    b.checks.push({ ...row, at: b.lines.length })
}

/** The hex digits of a hash that name a row. */
const HASH_DIGITS = 10

const hash = (text: string): string =>
    createHash('sha256').update(text).digest('hex').slice(0, HASH_DIGITS)

const rowId = (
    group: string,
    expect: Verdict,
    root: string,
    text: string,
): string => `${group}|${expect}|${root}|${text}`

const membersOf = (t: Term): readonly Term[] =>
    t.kind === 'never' ? [] : optionsOf(t)

/** Matches by object identity where the slice keeps the object, and by `sameTerm` where it builds a new term. */
const keptOptions = (
    options: readonly Term[],
    kept: readonly Term[],
): readonly boolean[] => {
    const byObject = options.map((o) => kept.includes(o))
    return byObject.filter(Boolean).length === kept.length
        ? byObject
        : options.map((o) => kept.some((k) => sameTerm(k, o)))
}

/** A fixed seed set: the same seeds give the same rows. */
const VALUE_SEEDS = 40

/** The size of one value that `arbitraryOf` draws for a codec. */
const VALUE_SIZE = 2

/** One draw of each option serves all its rows. */
const drawsOfOption = new WeakMap<
    Term,
    readonly { readonly value: unknown; readonly text: string }[]
>()
const drawn = (option: Term, root: string) => {
    const known = drawsOfOption.get(option)
    if (known !== undefined) return known
    const codec = codecOfTerm(option)
    const seen = new Set<string>()
    const draws: { readonly value: unknown; readonly text: string }[] = []
    for (let seed = 1; seed <= VALUE_SEEDS; seed++) {
        try {
            const value = arbitraryOf(codec, rngFrom(seed), VALUE_SIZE)
            const text = valueText(value, `${root} value`)
            if (seen.has(text)) continue
            seen.add(text)
            draws.push({ value, text })
        } catch (error) {
            // a codec that cannot draw (an adapter that refuses its inner values, or a recursive option that
            // holds no finite value) has no value to state
            if (error instanceof CodecError || error instanceof TypeUnemittable)
                continue
            throw error
        }
    }
    drawsOfOption.set(option, draws)
    return draws
}

/**
 * A member whose drawn values lie on both sides of the narrowing needs value rows. The member row
 * cannot see a type that is too narrow, so each value row states one value. A member whose drawn
 * values lie on one side has no value row.
 */
const valuesOf = (
    run: AnyCodec,
    option: Term,
    root: string,
): readonly { readonly keeps: boolean; readonly text: string }[] => {
    const values: { readonly keeps: boolean; readonly text: string }[] = []
    for (const { value, text } of drawn(option, root)) {
        const stored = encodeAny(run, value)
        if (failed(stored)) {
            values.push({ keeps: false, text })
            continue
        }
        const back = run.decode(stored)
        if (!failed(back) && isDeepStrictEqual(back, value))
            values.push({ keeps: true, text })
    }
    return values.some((v) => v.keeps) && values.some((v) => !v.keeps)
        ? values
        : []
}

/** The run-time slice, or nothing where the run time refuses the pattern. */
const sliced = (
    run: (pattern: AnyCodec) => AnyCodec,
    pattern: AnyCodec,
): readonly Term[] | undefined => {
    try {
        return membersOf(run(pattern).def)
    } catch (error) {
        if (!(error instanceof CodecError)) throw error
        return undefined
    }
}

const freshBound = () => ({
    closures: new Map<unknown, string>(),
    adapters: new Map<unknown, string>(),
    readers: new Map<unknown, string>(),
})

type Root = {
    readonly root: string
    readonly declarations: readonly Declaration[]
    readonly checks: Block
}

/** Reads through each union and `ref`. The read ends: `scope` admits no cycle without a list or an object. */
const literalsOf = (term: Term): readonly string[] => {
    const t = nodeOf(term)
    switch (t.kind) {
        case 'prim':
            return t.base === 'string' && t.v !== undefined ? [t.v] : []
        case 'union':
            return t.options.flatMap(literalsOf)
        default:
            return []
    }
}

const holdsBoolean = (term: Term): boolean => {
    const t = nodeOf(term)
    switch (t.kind) {
        case 'prim':
            return isBase(t, 'boolean')
        case 'union':
            return t.options.some(holdsBoolean)
        default:
            return false
    }
}

/** The most literals that `namedLiterals` keeps for each name. */
const LITERALS_PER_NAME = 4

/** The literals of each name that the options of a union hold, at most {@link LITERALS_PER_NAME} for each name. */
const namedLiterals = (
    options: readonly Term[],
): ReadonlyMap<string, readonly string[]> => {
    const out = new Map<string, string[]>()
    for (const o of options) {
        if (o.kind !== 'object') continue
        for (const [name, f] of Object.entries(o.body.fields)) {
            const seen = out.get(name) ?? []
            for (const l of literalsOf(f.def))
                if (!seen.includes(l) && seen.length < LITERALS_PER_NAME)
                    seen.push(l)
            out.set(name, seen)
        }
    }
    return out
}

type Pattern = {
    readonly argument: string
    readonly source: string
    readonly codec: AnyCodec
}

const stringOf = string
const booleanOf = boolean

/**
 * **The patterns that the options of a root suggest.** Each literal that an option holds at a name
 * is a clause of its own, and so is the set of them. A union pattern splits the literals of one
 * name into two members (a cover), keeps one literal and adds one that the root lacks (a partial
 * cover), and puts two names in one pattern. The base `boolean` is covered by `true` and `false`.
 * Each literal comes from the root, so the pattern meets the root.
 */
const patternsOf = (
    options: readonly Term[],
    clause: (codec: AnyCodec) => string,
): readonly Pattern[] => {
    const out: Pattern[] = []
    const member = (name: string, c: AnyCodec): AnyCodec =>
        object({ [name]: c })
    const objectPattern = (name: string, c: AnyCodec): Pattern => {
        const argument = `{ ${keyText(name)}: ${clause(c)} }`
        return {
            argument,
            source: `object(${argument})`,
            codec: member(name, c),
        }
    }
    const unionPattern = (members: readonly AnyCodec[]): Pattern => {
        const codec = union(members)
        const source = clause(codec)
        return { argument: source, source, codec }
    }
    const named = namedLiterals(options)
    const literal = [...named].filter(([, ls]) => ls.length > 0)
    // an older reading around the object of one name: the opening reads through it, as it reads
    // through the plain pattern
    const [first] = literal
    const firstLiteral = first?.[1][0]
    if (first !== undefined && firstLiteral !== undefined) {
        const read = legacy({
            current: member(first[0], stringOf(firstLiteral)),
            older: { from: binary, decode: unreadable },
        })
        const source = clause(read)
        out.push({ argument: source, source, codec: read })
    }
    for (const [name, ls] of literal) {
        for (const l of ls) out.push(objectPattern(name, stringOf(l)))
        const half = Math.ceil(ls.length / 2)
        if (ls.length >= 2) {
            out.push(objectPattern(name, stringOf(...ls)))
            out.push(
                unionPattern([
                    member(name, stringOf(...ls.slice(0, half))),
                    member(name, stringOf(...ls.slice(half))),
                ]),
            )
        }
        if (ls.length >= 3)
            out.push(unionPattern(ls.map((l) => member(name, stringOf(l)))))
        // 'zz' is a literal that no pool literal holds
        out.push(
            unionPattern([
                member(name, stringOf(...ls.slice(0, 1))),
                member(name, stringOf('zz')),
            ]),
        )
    }
    for (const name of named.keys()) {
        const field = (o: Term) =>
            o.kind === 'object' ? own(o.body.fields, name) : undefined
        if (
            !options.some((o) =>
                holdsBoolean(field(o)?.def ?? { kind: 'never' }),
            )
        )
            continue
        out.push(
            unionPattern([
                member(name, booleanOf(true)),
                member(name, booleanOf(false)),
            ]),
            unionPattern([member(name, booleanOf(true))]),
        )
    }
    literal.forEach(([a, firsts], i) => {
        const next = literal[i + 1]
        const x = firsts[0]
        const y = next?.[1][0]
        if (next === undefined || x === undefined || y === undefined) return
        out.push(
            unionPattern([
                member(a, stringOf(x)),
                member(next[0], stringOf(y)),
            ]),
        )
    })
    return out
}

const sliceRoot = (
    slice: SliceCase,
    p: ReturnType<typeof printerOf>,
    root: string,
    vocabulary: readonly (() => AnyCodec)[],
): Root => {
    const def = slice.codec.def
    if (def.kind !== 'union')
        return refuse(slice.name, `a slice root that is a ${kindName(def)}`)
    const options = def.options
    const keys = slice.keys ?? []
    // a union names the drawn union itself, so a `ref` whose target is the union reaches this one
    if (keys.length === 0) p.constant('root', 'root', def)
    options.forEach((o, i) => {
        p.constant(`o${i}`, 'option', o)
    })
    const list = `[${options.map((_, i) => p.full(`o${i}`)).join(', ')}]`
    const [key] = keys
    // the row of the dissection line: a row that reads a root that the type refuses has no verdict
    let dissection: string | undefined
    if (key !== undefined) {
        p.line(
            `dissection ${keys.join(',')}`,
            def,
            `export const ${p.full('root')} = ${keys.length === 1 ? `discriminatedUnion(${quoted(key)}, ${list})` : `discriminatedUnion([${keys.map(quoted).join(', ')}], ${list})`}`,
        )
        const line = p.declarations.at(-1)
        if (line !== undefined)
            dissection = rowId(
                'declaration',
                'accept',
                hash(line.content),
                line.kind,
            )
    }
    options.forEach((o, i) => {
        p.line(
            'sample',
            o,
            `export declare const ${p.full(`m${i}`)}: Decoded<typeof ${p.full(`o${i}`)}>`,
        )
    })
    const b = block()
    const names = new Set(
        options.flatMap((o) =>
            o.kind === 'object' ? Object.keys(o.body.fields) : [],
        ),
    )
    const patterns: Pattern[] = []
    for (const name of names)
        for (const make of vocabulary) {
            const argument = `{ ${keyText(name)}: ${p.clause(make())} }`
            patterns.push({
                argument,
                source: `object(${argument})`,
                codec: object({ [name]: make() }),
            })
        }
    const spelledAlready = new Set(patterns.map((q) => q.argument))
    for (const q of patternsOf(options, p.clause)) {
        if (spelledAlready.has(q.argument)) continue
        spelledAlready.add(q.argument)
        patterns.push(q)
    }
    for (const shape of slice.shapes ?? []) {
        const codec = object(shape)
        const fields = codec.def.kind === 'object' ? codec.def.body.fields : {}
        const slot = (name: string, f: Field): string => {
            const text = p.term(f.def)
            switch (f.mark) {
                case 'req':
                    return text
                case 'optional':
                case 'undefinable':
                    return `${f.mark}(${text})`
                case 'fill':
                    return refuse(name, 'a fill slot in a pattern shape')
            }
        }
        const argument = `{ ${Object.entries(fields)
            .map(([name, f]) => `${keyText(name)}: ${slot(name, f)}`)
            .join(', ')} }`
        patterns.push({ argument, source: `object(${argument})`, codec })
    }
    for (const pattern of patterns)
        for (const op of ['extract', 'exclude', 'narrow', 'drop'] as const) {
            const text = `${op}(${pattern.argument})`
            const kept = sliced(slice.codec[op], pattern.codec)
            const callRow = rowId(
                'call',
                kept === undefined ? 'refuse' : 'accept',
                root,
                text,
            )
            b.lines.push('{')
            assert(
                b,
                {
                    id: callRow,
                    expect: kept === undefined ? 'refuse' : 'accept',
                    ...(dissection === undefined ? {} : { after: dissection }),
                },
                `const r = ${op}(C.${p.full('root')}, ${pattern.source})`,
            )
            if (kept !== undefined) {
                const after =
                    dissection === undefined ? callRow : [callRow, dissection]
                const run = slice.codec[op](pattern.codec)
                keptOptions(options, kept).forEach((keeps, i) => {
                    // `Decoded` is a set of values, so the row reads whether the result holds each
                    // value of the member: a dropped member below a kept member is held. The order
                    // reads each object as written, and one kept member at a time, as the type does
                    const holds =
                        keeps ||
                        kept.some((k) => below(options[i] as Term, k, 'value'))
                    const expect = holds ? 'accept' : 'refuse'
                    assert(
                        b,
                        {
                            id: rowId(op, expect, root, `${text} member ${i}`),
                            expect,
                            after,
                        },
                        `const m${i}: Decoded<typeof r> = C.${p.full(`m${i}`)}`,
                    )
                    valuesOf(run, options[i] as Term, root).forEach(
                        (value, n) => {
                            const verdict = value.keeps ? 'accept' : 'refuse'
                            assert(
                                b,
                                {
                                    id: rowId(
                                        'value',
                                        verdict,
                                        root,
                                        `${text} member ${i} value ${n}`,
                                    ),
                                    expect: verdict,
                                    after,
                                },
                                `const v${i}_${n}: Decoded<typeof r> = ${value.text}`,
                            )
                        },
                    )
                })
            }
            b.lines.push('}')
        }
    return { root, declarations: p.declarations, checks: b }
}

const decodedSample = (codec: AnyCodec, root: string): string | undefined => {
    try {
        return valueText(
            arbitraryOf(codec, rngFrom(1), VALUE_SIZE),
            `${root} decoded`,
        )
    } catch (error) {
        if (error instanceof CodecError) return undefined
        throw error
    }
}

/**
 * A term whose decoded type is `unknown`: `opaque`, a union with an `opaque` option, or a `legacy` over
 * one, each read through a `ref`. The read is of the term, not of what `encode` writes: a codec that
 * writes much can still refuse a value, and owes a row. The read meets no cycle that `scope` admits.
 *
 * A `refine` and a `held` are not read through. A `refine` decodes the type its predicate proves, and
 * a `held` decodes the type of its caller.
 */
const decodesUnknown = (term: Term): boolean => {
    const t = nodeOf(term)
    return (
        t.kind === 'opaq' ||
        (t.kind === 'union' && t.options.some(decodesUnknown)) ||
        (t.kind === 'legacy' && decodesUnknown(t.inner))
    )
}

/**
 * A value of another kind that the codec at a path refuses, or nothing. The run time confirms the refusal.
 *
 * **A codec that decodes `unknown` gives no row.** `opaque` refuses the JS number `1`, and TypeScript
 * cannot type "unknown except a number". A row there would count a limit of the host language as a defect.
 */
const foreignAt = (codec: AnyCodec): number | string | undefined => {
    if (decodesUnknown(codec.def)) return undefined
    let drawn: unknown
    try {
        drawn = arbitraryOf(codec, rngFrom(1), VALUE_SIZE)
    } catch (error) {
        if (error instanceof CodecError) return undefined
        throw error
    }
    const foreign = typeof drawn === 'number' ? '1' : 1
    return failed(encodeAny(codec, foreign)) ? foreign : undefined
}

/**
 * The number of steps of the shortest prefix where the walk of `at` gives none, or nothing. A prefix
 * that refuses keeps refusing, so the first one is the hop that the path cannot take. A prefix of the
 * kind `someVariants` or `ambiguous` gives none: the refusal is on use, and such kinds find no hop.
 * A clause adds no hop: a clause that keeps no option gives the bottom, which the vector reads as
 * `vacant`, and the next segment is the hop that the path cannot take.
 */
const noneAt = (
    codec: AnyCodec,
    path: readonly PathStep[],
): number | undefined => {
    for (let n = 1; n <= path.length; n++) {
        const at = hostAt(codec, path.slice(0, n)).kind
        const bottom = at === 'vacant' && typeof path[n - 1] === 'object'
        if ((at === 'vacant' && !bottom) || at === 'refused') return n
    }
    return undefined
}

const pathRoot = (
    vectors: PathVectors,
    p: ReturnType<typeof printerOf>,
    root: string,
): Root => {
    p.constant('root', 'root', vectors.codec.def)
    p.line(
        'wrapper',
        vectors.codec.def,
        `export const ${p.full('w')} = item(object({ r: optional(${p.full('root')}) }))`,
    )
    const spelled = (path: readonly PathStep[]) => {
        let call = `C.${p.full('w')}`
        // offsets[i] is the column where segment i starts. A clause adds no hop, and `clauseOf` refuses
        // no pattern, so a clause has no column
        let offsets: number[] = []
        let run: { text: string; step: number }[] = [
            { text: quoted('r'), step: -1 },
        ]
        const placed = (from: number, into: number[]): void => {
            let at = from
            for (const { text, step } of run) {
                if (step >= 0) into[step] = at
                at += text.length + ', '.length
            }
        }
        path.forEach((s, step) => {
            if (typeof s !== 'object') {
                run.push({
                    text: typeof s === 'number' ? String(s) : quoted(s),
                    step,
                })
                return
            }
            const op = 'narrow' in s ? 'narrow' : 'drop'
            const pattern = 'narrow' in s ? s.narrow : s.drop
            const head = run.length === 0 ? `${op}(` : `${op}(at(`
            const tuple = run.map((r) => r.text).join(', ')
            const mid = run.length === 0 ? '' : `, [${tuple}])`
            const moved = offsets.map((o) => o + head.length)
            placed(head.length + call.length + ', ['.length, moved)
            call = `${head}${call}${mid}, ${p.clause(pattern)})`
            offsets = moved
            run = []
        })
        const head = 'at('
        const moved = offsets.map((o) => o + head.length)
        placed(head.length + call.length + ', ['.length, moved)
        return {
            call: `at(${call}, [${run.map((r) => r.text).join(', ')}])`,
            offsets: moved,
            tuple: head.length + call.length + ', '.length,
        }
    }
    const b = block()
    for (const path of [...vectors.paths, ...(vectors.drops ?? [])]) {
        const host = hostAt(vectors.codec, path)
        const none = noneAt(vectors.codec, path)
        // A vacant path with no hop that the path cannot take is the bottom of a clause. The type
        // accepts the call, and the codec admits no value
        const bottom = host.kind === 'vacant' && none === undefined
        const expect = host.kind === 'resolved' || bottom ? 'accept' : 'refuse'
        const spelling = spelled(path)
        const call = spelling.call
        const text = call
        const id = rowId('path', expect, root, text)
        if (expect === 'accept') assert(b, { id, expect }, call)
        else {
            const start =
                (none === undefined ? undefined : spelling.offsets[none - 1]) ??
                spelling.tuple
            assertBare(b, { id, expect, bare: true, hop: start + 1 }, call)
        }
        if (host.kind !== 'resolved') continue
        const sample = decodedSample(host.codec, root)
        if (sample !== undefined)
            assert(
                b,
                {
                    id: rowId(
                        'decoded',
                        'accept',
                        root,
                        `${text} ${hash(sample)}`,
                    ),
                    expect: 'accept',
                    after: id,
                },
                `{ const c = ${call}; const d: Decoded<typeof c> = ${sample}; void d }`,
            )
        // the decoded type of the codec at the path refuses a value of another kind, which `unknown` would admit
        const foreign = foreignAt(host.codec)
        if (foreign !== undefined)
            assert(
                b,
                {
                    id: rowId(
                        'decoded',
                        'refuse',
                        root,
                        `${text} foreign ${String(foreign)}`,
                    ),
                    expect: 'refuse',
                    after: id,
                },
                `{ const c = ${call}; const d: Decoded<typeof c> = ${valueText(foreign, `${root} foreign`)}; void d }`,
            )
        for (const key of writtenKeys(host.codec))
            assert(
                b,
                {
                    id: rowId('encoded', 'accept', root, `${text} ${key}`),
                    expect: 'accept',
                    after: id,
                },
                `encodes(${call}, ${quoted(key)})`,
            )
    }
    return { root, declarations: p.declarations, checks: b }
}

export type MeetPair = {
    readonly left: AnyCodec
    readonly right: AnyCodec
    /** A pinned pair keeps a root beside the share of `MEET_SHARE`, whatever its hash. */
    readonly pinned?: boolean
}

export type ForeignSample = {
    readonly codec: AnyCodec
    readonly sample: unknown
}

/**
 * The value is a `refuse` row of the `decoded` group. The run time must refuse the value, so the
 * verdict is its answer. A widened `Decoded` of `unknown` would accept the value.
 */
const foreignRoot = (
    foreign: ForeignSample,
    p: ReturnType<typeof printerOf>,
    root: string,
): Root => {
    if (!failed(encodeAny(foreign.codec, foreign.sample)))
        refuse(root, 'a foreign sample that the codec writes')
    p.constant('c', 'foreign', foreign.codec.def)
    const sample = valueText(foreign.sample, `${root} foreign`)
    const b = block()
    b.lines.push('{')
    assert(
        b,
        {
            id: rowId(
                'decoded',
                'refuse',
                root,
                `Decoded of the codec = ${sample}`,
            ),
            expect: 'refuse',
        },
        `const d: Decoded<typeof C.${p.full('c')}> = ${sample}`,
    )
    b.lines.push('}')
    return { root, declarations: p.declarations, checks: b }
}

const met = (pair: MeetPair): AnyCodec | undefined => {
    const result = meetResult([pair.left, pair.right])
    return failed(result) ? undefined : result
}

/** The values that a meet result generates, as value expressions, from the seeds of `rngFrom`. */
const meetSamples = (result: AnyCodec, at: string): readonly string[] => {
    const out = new Set<string>()
    for (const seed of SAMPLES) {
        try {
            const value = arbitraryOf(result, rngFrom(seed), SAMPLE_SIZE)
            // a value that the run-time codec itself cannot write is no sample of the result
            if (!failed(encodeAny(result, value))) out.add(valueText(value, at))
        } catch (error) {
            if (
                !(
                    error instanceof CodecError ||
                    error instanceof TypeUnemittable
                )
            )
                throw error
        }
    }
    return [...out]
}

/** The row expects `accept` where the run time builds the meet, and `refuse` where it throws. */
const meetRoot = (
    pair: MeetPair,
    result: AnyCodec | undefined,
    p: ReturnType<typeof printerOf>,
    root: string,
    at: string,
): Root => {
    p.constant('l', 'left', pair.left.def)
    p.constant('r', 'right', pair.right.def)
    const text = `meet(${p.full('l')}, ${p.full('r')})`
    const callRow = rowId(
        'meet',
        result === undefined ? 'refuse' : 'accept',
        root,
        text,
    )
    const b = block()
    b.lines.push('{')
    assert(
        b,
        { id: callRow, expect: result === undefined ? 'refuse' : 'accept' },
        `const m = meet(C.${p.full('l')}, C.${p.full('r')})`,
    )
    if (result !== undefined)
        meetSamples(result, at).forEach((expression, i) => {
            assert(
                b,
                {
                    id: rowId(
                        'meetvalue',
                        'accept',
                        root,
                        `${text} ${expression}`,
                    ),
                    expect: 'accept',
                    after: callRow,
                },
                `const v${i}: Decoded<typeof m> = ${expression}`,
            )
        })
    b.lines.push('}')
    return { root, declarations: p.declarations, checks: b }
}

/** The seeds of the samples that `meetSamples` and `writtenKeys` draw. */
const SAMPLES = [1, 2, 3, 4, 5, 6] as const

/** The size of each sample that `arbitraryOf` draws for `SAMPLES`. */
const SAMPLE_SIZE = 3

/**
 * The members that a codec writes for its generated values, in the order of the member name. A draw
 * that exhausts the stack adds no member.
 */
const writtenKeys = (codec: AnyCodec): readonly string[] => {
    const keys = new Set<string>()
    for (const seed of SAMPLES) {
        let value: unknown
        try {
            value = arbitraryOf(codec, rngFrom(seed), SAMPLE_SIZE)
        } catch (error) {
            if (!(error instanceof CodecError)) throw error
            continue
        }
        const written = encodeAny(codec, value)
        if (failed(written)) continue
        const key = memberOf(written)
        if (key !== undefined) keys.add(key)
    }
    return [...keys].sort()
}

const library = '../../src/codec'

const codecsHeader = [
    `import type { AttributeCodec, Decoded } from '${library}/codec'`,
    `import { array, binary, boolean, decimal, discriminatedUnion, fill, held, item, legacy, list, never, nullValue, number, object, opaque, optional, ref, refine, scope, set, spread, string, undefinable, union } from '${library}/codec'`,
    `import { dynamoNumber } from '${library}/prisms'`,
    `import { DynamoNumber } from '${library}/attribute'`,
    `import { native } from '${library}/native'`,
    `import { orThrow } from '${library}/result'`,
    `import { constantly, identity, nonEmptyX, notNull, notZz, numeral, shifted, storedNumeral, unreadable } from '${library}/lean/alphabet'`,
]

// `encodes` rejects a key that the attribute type does not write
const checksHeader = [
    `import type { Decoded } from '${library}/codec'`,
    `import { array, at, binary, boolean, decimal, drop, exclude, extract, fill, legacy, list, meet, narrow, number, object, opaque, optional, set, spread, string, undefinable, union } from '${library}/codec'`,
    `import { dynamoNumber } from '${library}/prisms'`,
    `import { DynamoNumber, type AttributeValue } from '${library}/attribute'`,
    `import { native } from '${library}/native'`,
    `import { orThrow } from '${library}/result'`,
    "import * as C from './codecs'",
    'type Category<A> = A extends unknown ? keyof { [K in keyof A as A[K] extends undefined ? never : K]: 0 } : never',
    'const encodes = <A extends AttributeValue>(_at: { readonly unsafeEncode: (value: never) => A }, _key: Category<A>): void => {}',
]

/** The slice checks go to ten programs, cut at the boundary of a root, to bound the peak memory. */
const SLICE_PROGRAMS = [
    ['slices0.ts', 'tsconfig.slices0.json'],
    ['slices1.ts', 'tsconfig.slices1.json'],
    ['slices2.ts', 'tsconfig.slices2.json'],
    ['slices3.ts', 'tsconfig.slices3.json'],
    ['slices4.ts', 'tsconfig.slices4.json'],
    ['slices5.ts', 'tsconfig.slices5.json'],
    ['slices6.ts', 'tsconfig.slices6.json'],
    ['slices7.ts', 'tsconfig.slices7.json'],
    ['slices8.ts', 'tsconfig.slices8.json'],
    ['slices9.ts', 'tsconfig.slices9.json'],
] as const
const SLICE_FILES = SLICE_PROGRAMS.map(([file]) => file)

/** The path checks go to three programs, cut at the boundary of a root. A narrowing at a recursive union costs the checker the most. */
const PATH_FILES = [
    ['paths0.ts', 'tsconfig.paths0.json'],
    ['paths1.ts', 'tsconfig.paths1.json'],
    ['paths2.ts', 'tsconfig.paths2.json'],
] as const

/** The meet checks go to their own programs, cut at the boundary of a root. */
const MEET_FILES = [['meets0.ts', 'tsconfig.meets0.json']] as const

/**
 * The meets that the bridge sends to the checker: the pairs whose hash starts with a byte under this
 * share of 256. A meet over a pair costs the checker more than a slice. A share of the hash, not the
 * first pairs: a pool that loses a pair loses its root.
 */
const MEET_SHARE = 10
const meetShared = (root: string): boolean =>
    Number.parseInt(root.slice(0, 2), 16) < MEET_SHARE

const placed = (
    file: string,
    header: readonly string[],
    blocks: readonly {
        readonly lines: readonly string[]
        readonly checks: readonly Check[]
    }[],
): { readonly text: string; readonly rows: readonly TypeRow[] } => {
    const lines = [...header]
    const rows: TypeRow[] = []
    for (const b of blocks) {
        const offset = lines.length
        lines.push(...b.lines)
        for (const { at, ...row } of b.checks)
            rows.push({ ...row, file, line: offset + at })
    }
    lines.push('')
    return { text: lines.join('\n'), rows }
}

const split = <B extends { readonly lines: readonly string[] }>(
    blocks: readonly B[],
    parts: number,
): readonly (readonly B[])[] => {
    const total = blocks.reduce((n, b) => n + b.lines.length, 0)
    const out: B[][] = Array.from({ length: parts }, () => [])
    let seen = 0
    for (const b of blocks) {
        const part = Math.min(parts - 1, Math.floor((seen * parts) / total))
        out[part]?.push(b)
        seen += b.lines.length
    }
    return out
}

const tsconfig = (files: readonly string[]): string =>
    `${JSON.stringify(
        {
            extends: '../../tsconfig.json',
            compilerOptions: {
                rootDir: '../..',
                composite: false,
                declaration: false,
                declarationMap: false,
                noEmit: true,
                incremental: false,
                noUnusedLocals: false,
                noUnusedParameters: false,
            },
            files,
            include: [],
        },
        null,
        2,
    )}\n`

const byHash = <T>(
    items: readonly T[],
    identity: (item: T) => string,
): readonly (readonly [string, T])[] => {
    const out = new Map<string, T>()
    for (const item of items) {
        const root = hash(identity(item))
        if (!out.has(root)) out.set(root, item)
    }
    return [...out].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
}

/**
 * A root that the printer refuses throws, except a meet: the function drops that meet. A root that
 * stops halfway leaves shared constants that no check reads.
 */
export const typeVectorFiles = ({
    slices,
    paths,
    meets,
    foreign,
    clauses,
}: {
    readonly slices: readonly SliceCase[]
    readonly paths: readonly PathVectors[]
    readonly meets: readonly MeetPair[]
    readonly foreign: readonly ForeignSample[]
    readonly clauses: readonly (() => AnyCodec)[]
}): {
    readonly files: readonly (readonly [string, string])[]
    readonly declarations: readonly Declaration[]
} => {
    /** The meets whose two factors print as library calls, each once by the identity of its pair. */
    const printable = byHash(
        meets.flatMap((pair) => {
            try {
                const scratch = shared([pair.left.def, pair.right.def])
                const p = printerOf(scratch, 'x', 'meet')
                p.constant('l', 'left', pair.left.def)
                p.constant('r', 'right', pair.right.def)
                return [pair]
            } catch (error) {
                if (
                    !(
                        error instanceof TypeUnemittable ||
                        error instanceof LeanUnemittable
                    )
                )
                    throw error
                return []
            }
        }),
        (pair) =>
            `meet|${leanClosedOf(pair.left, 'meet', freshBound())}|${leanClosedOf(pair.right, 'meet', freshBound())}`,
    )
    const meetRootsOf = [
        ...printable.filter(([, pair]) => pair.pinned),
        ...printable.filter(([root, pair]) => !pair.pinned && meetShared(root)),
    ]
    const constants = shared([
        ...slices.flatMap((s) => [
            s.codec.def,
            ...(s.codec.def.kind === 'union' ? s.codec.def.options : []),
        ]),
        ...paths.map((v) => v.codec.def),
        ...meetRootsOf.flatMap(([, pair]) => [pair.left.def, pair.right.def]),
        ...foreign.map((v) => v.codec.def),
    ])
    const sliceRoots = byHash(
        slices,
        (s) =>
            `slice|${(s.keys ?? []).join(',')}|${leanClosedOf(s.codec, 'slice', freshBound())}`,
    ).map(([root, s]) =>
        sliceRoot(s, printerOf(constants, `s${root}`, s.name), root, clauses),
    )
    const pathRoots = byHash(
        paths,
        // the term and not `leanPath`'s print, which holds the rows: a root keeps its id when the
        // pool draws another set of paths at it
        (v) => `path|${leanClosedOf(v.codec, 'path', freshBound())}`,
    ).map(([root, v]) =>
        pathRoot(v, printerOf(constants, `p${root}`, v.name), root),
    )
    const meetRoots = meetRootsOf.map(([root, pair]) =>
        meetRoot(
            pair,
            met(pair),
            printerOf(constants, `m${root}`, 'meet'),
            root,
            'meet',
        ),
    )
    const foreignRoots = byHash(
        foreign,
        (v) =>
            `foreign|${valueText(v.sample, 'foreign')}|${leanClosedOf(v.codec, 'foreign', freshBound())}`,
    ).map(([root, v]) =>
        foreignRoot(v, printerOf(constants, `f${root}`, 'foreign'), root),
    )
    const codecs = placed(
        'codecs.ts',
        codecsHeader,
        [...sliceRoots, ...pathRoots, ...meetRoots, ...foreignRoots].map(
            ({ declarations }) => ({
                lines: declarations.map((d) => d.line),
                checks: declarations.map((d, i) => ({
                    id: rowId('declaration', 'accept', hash(d.content), d.kind),
                    expect: 'accept' as const,
                    at: i + 1,
                })),
            }),
        ),
    )
    const parts = split(
        sliceRoots.map((r) => r.checks),
        SLICE_FILES.length,
    )
    const sliceFiles = SLICE_FILES.map((file, i) => ({
        file,
        ...placed(file, checksHeader, parts[i] ?? []),
    }))
    const pathParts = split(
        pathRoots.map((r) => r.checks),
        PATH_FILES.length,
    )
    const pathFiles = PATH_FILES.map(([file], i) => ({
        file,
        ...placed(file, checksHeader, pathParts[i] ?? []),
    }))
    const meetParts = split(
        [...meetRoots, ...foreignRoots].map((r) => r.checks),
        MEET_FILES.length,
    )
    const meetFiles = MEET_FILES.map(([file], i) => ({
        file,
        ...placed(file, checksHeader, meetParts[i] ?? []),
    }))
    const rows = [
        ...codecs.rows,
        ...sliceFiles.flatMap((f) => f.rows),
        ...pathFiles.flatMap((f) => f.rows),
        ...meetFiles.flatMap((f) => f.rows),
    ]
    // two declarations of one content share one id; each check has an id of its own
    const checks = rows.filter((r) => !r.id.startsWith('declaration|'))
    if (new Set(checks.map((r) => r.id)).size !== checks.length)
        throw new Error(
            'two type rows share one id: a root prints one check twice',
        )
    const files: readonly (readonly [string, string])[] = [
        ['codecs.ts', codecs.text],
        ...sliceFiles.map((f) => [f.file, f.text] as const),
        ...pathFiles.map((f) => [f.file, f.text] as const),
        ...meetFiles.map((f) => [f.file, f.text] as const),
        [
            'rows.json',
            `[\n${rows.map((r) => JSON.stringify(r)).join(',\n')}\n]\n`,
        ],
        ...[...SLICE_PROGRAMS, ...PATH_FILES, ...MEET_FILES].map(
            ([file, config]) =>
                [config, tsconfig(['codecs.ts', file])] as const,
        ),
    ]
    // the declarations of `codecs.ts`, each with the Lean print of the term that the line spells
    const declarations = [
        ...sliceRoots,
        ...pathRoots,
        ...meetRoots,
        ...foreignRoots,
    ].flatMap((r) => r.declarations)
    return { files, declarations }
}
