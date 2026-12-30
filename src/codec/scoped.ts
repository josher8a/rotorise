/**
 * The decisions over the graph of a closed codec: disjointness and compatibility. Each decision reads
 * the flat scope of the codec (flatOf).
 *
 * The walk of this file is the one disjointness decision of the host, the TypeScript library. Each walk
 * takes a fuel, so each walk ends.
 */

import type { Attribute, AttributeName } from './attribute'
import type {
    Alternatives,
    Body,
    Field,
    NonEmpty,
    Presence,
    Term,
    TermNode,
} from './term'
import { openBlock } from './term'

type StoredLiteral =
    | Attribute<'S'>
    | Attribute<'N'>
    | Attribute<'BOOL'>
    | Attribute<'B'>

/**
 * Rotorise states the fact at a path. The caller's expression library renders it as a condition. The
 * three forms are DynamoDB's `IN`, `attribute_type` and `attribute_exists`.
 */
export type PreconditionAtom =
    | {
          readonly segments: readonly (string | number)[]
          readonly in: NonEmpty<StoredLiteral>
      }
    | {
          readonly segments: readonly (string | number)[]
          readonly type: AttributeName
      }
    | { readonly segments: readonly (string | number)[]; readonly exists: true }

/**
 * A precondition is an atom, or the Boolean algebra over the atoms that a condition expression
 * evaluates: `NOT`, `OR` and `AND`. An atom at a path that the item does not hold is false, so `not`
 * of `exists` is DynamoDB's `attribute_not_exists`. `or` of nothing holds on no item, and `and` of
 * nothing holds on each item.
 */
export type Precondition =
    | PreconditionAtom
    | { readonly not: Precondition }
    | { readonly or: readonly Precondition[] }
    | { readonly and: readonly Precondition[] }

import {
    absentBelow,
    childrenOf,
    componentsOf,
    cycleReason,
    entryOrder,
    formerOf,
    ground,
    markField,
    memoClosed,
    nodeOf,
    oneAlternative,
    primsApart,
    recursionClass,
    sameAdapter,
    targetOf,
    unionAlternatives,
} from './term'
import { own } from './value'

/** `raw` is the term. `caller` is the writer view, and `stored` is the reader view. */
type Mode = 'raw' | 'caller' | 'stored'

/**
 * Each child of a container is an entry, so `index` holds an entry for each term at such a child. A
 * wall keeps the children below it in place, so a walk below a wall needs no table.
 */
export type FlatScope = {
    readonly bodies: readonly Term[]
    readonly cycles: ReadonlyMap<Term, number>
    readonly index: ReadonlyMap<Term, number>
    readonly root: number
    /** The second root, an entry of the same scope. One root twice names the same entry twice. */
    readonly other: number
}

/** The flat scope of a term, or the reason that the term has no scoped form. */
type FlatResult =
    | ({ readonly kind: 'flat' } & FlatScope)
    | { readonly kind: 'refused'; readonly reason: string }

const buildFlat = (root: Term, other: Term = root): FlatResult => {
    const bodies: Term[] = []
    for (const component of componentsOf([root, other])) {
        const order = entryOrder(component)
        if (order.kind === 'refused')
            return { kind: 'refused', reason: cycleReason[order.cause] }
        bodies.push(...order.entries)
    }
    for (const one of [root, other]) if (!bodies.includes(one)) bodies.push(one)
    const cycles = new Map(bodies.map((one, j) => [one, j]))
    const index = new Map(cycles)
    const hoist = (t: Term): void => {
        if (index.has(t)) return
        if (t.kind === 'ref') {
            const target = targetOf(t)
            if (target !== undefined) hoist(target)
            return
        }
        index.set(t, bodies.length)
        bodies.push(t)
    }
    const visit = (t: Term): void => {
        switch (t.kind) {
            case 'list':
            case 'set':
            case 'object':
                for (const one of childrenOf(t)) hoist(one)
                return
            case 'held':
            case 'legacy':
                return
        }
        for (const one of childrenOf(t)) keep(one)
    }
    const keep = (t: Term): void => {
        if (cycles.has(t)) return
        if (t.kind !== 'ref') {
            visit(t)
            return
        }
        const target = targetOf(t)
        if (target !== undefined) keep(target)
    }
    for (const one of bodies) visit(one)
    return {
        kind: 'flat',
        bodies,
        cycles,
        index,
        root: bodies.indexOf(root),
        other: bodies.indexOf(other),
    }
}

/**
 * The memo builds the flat scope of a closed root one time. Each reader after the scope closes reads
 * that one scope.
 */
export const flatOf: (root: Term) => FlatResult = memoClosed((root) =>
    buildFlat(root),
)

/** A node that both options hold is one entry. */
export const sharedFlatOf = (left: Term, right: Term): FlatResult =>
    buildFlat(left, right)

/**
 * A position of the graph. A `refine` is a position over its inner term. A term below a wall is
 * `closed`: its children stay in place, and a `ref` reads as `free`.
 */
export type At =
    | Entry
    | {
          readonly kind: 'term'
          readonly def: PlacedTerm
          readonly side: Side
          readonly closed: boolean
      }
    | { readonly kind: 'refine'; readonly inner: At }
    | Free

type PlacedTerm = Exclude<Term, TermNode<'ref' | 'refine'>>

export type Entry = { readonly kind: 'entry'; readonly j: number }

type Free = { readonly kind: 'free' }

type Side = {
    readonly bodies: readonly Term[]
    readonly cycles: ReadonlyMap<Term, number>
    readonly index: ReadonlyMap<Term, number>
    readonly root: number
    readonly mode: Mode
    /** The entries that reach an adapter: a `held`, a `legacy`, or an object with a `fill` field. */
    readonly adapts: readonly boolean[]
    readonly stable: boolean
}

type Table = readonly (readonly [number, number])[]

type Ctx = {
    readonly left: Side
    readonly right: Side
    readonly prev: (table: Table, l: At, r: At) => boolean
    readonly same: (table: Table, l: At, r: At) => boolean
}

const sideOfFlat = (flat: FlatScope, mode: Mode): Side => {
    const base = {
        bodies: flat.bodies,
        cycles: flat.cycles,
        index: flat.index,
        root: flat.root,
        mode: 'raw' as const satisfies Mode,
        adapts: [],
        stable: true,
    }
    const [raw, rawStable] = adaptersOf(base)
    const rawSide: Side = { ...base, adapts: raw, stable: rawStable }
    if (mode === 'raw') return rawSide
    const viewed: Side = { ...rawSide, mode }
    const [adapts, stable] = adaptersOf(viewed)
    return { ...viewed, adapts, stable }
}

export const sideOf = (t: Term, mode: Mode): Side | undefined => {
    const flat = flatOf(t)
    return flat.kind === 'refused' ? undefined : sideOfFlat(flat, mode)
}

const sharedSidesOf = (
    left: Term,
    right: Term,
    mode: Mode,
): readonly [Side, Side] | undefined => {
    const flat = sharedFlatOf(left, right)
    if (flat.kind === 'refused') return undefined
    const side = sideOfFlat(flat, mode)
    return [side, { ...side, root: flat.other }]
}

const adaptersOf = (side: Side): readonly [readonly boolean[], boolean] => {
    let table: boolean[] = side.bodies.map(() => false)
    for (let round = 0; round < side.bodies.length; round++) {
        const known = table
        table = side.bodies.map((_, j) => reachesAdapter(known, body(side, j)))
    }
    const final = table
    const stable = side.bodies.every(
        (_, j) => reachesAdapter(final, body(side, j)) === final[j],
    )
    return [final, stable]
}

const reachesAdapter = (table: readonly boolean[], at: At): boolean => {
    switch (at.kind) {
        case 'entry':
            return table[at.j] ?? true
        case 'free':
            return true
        case 'refine':
            return reachesAdapter(table, at.inner)
        case 'term': {
            const t = at.def
            if (recursionClass(t) === 'wall') return true
            if (
                t.kind === 'object' &&
                Object.values(t.body.fields).some(
                    (field) => markOf(field, at.side.mode) === 'fill',
                )
            )
                return true
            return childrenAt(at.side, t, at.closed).some((one) =>
                reachesAdapter(table, one),
            )
        }
    }
}

/** A position below the top reaches no adapter. */
const belowTopAt = (side: Side, at: At): boolean =>
    side.stable && !reachesAdapter(side.adapts, at)

export const body = (side: Side, j: number): At => {
    const t = side.bodies[j] as Term
    if (t.kind !== 'ref') return viewAt(side, t, false)
    const target = targetOf(t)
    return target === undefined ? { kind: 'free' } : place(side, target)
}

const place = (side: Side, t: Term): At => {
    const j = side.cycles.get(t)
    if (j !== undefined) return { kind: 'entry', j }
    if (t.kind !== 'ref') return viewAt(side, t, false)
    const target = targetOf(t)
    return target === undefined ? { kind: 'free' } : place(side, target)
}

export const closedAt = (side: Side, t: Term): At => {
    const node = nodeOf(t)
    return node.kind === 'ref' ? { kind: 'free' } : viewAt(side, node, true)
}

const inPlace = (side: Side, t: Term, closed: boolean): At =>
    closed ? closedAt(side, t) : place(side, t)

/**
 * The throw stays: a default entry would hide a child that `flatOf` missed. No public builder reaches
 * it.
 */
const entryAt = (side: Side, t: Term): Entry | Free => {
    const j = side.index.get(t)
    if (j !== undefined) return { kind: 'entry', j }
    if (t.kind !== 'ref')
        throw new Error(
            'the flat scope holds no entry for a child of a container: flatOf missed the child',
        )
    const target = targetOf(t)
    return target === undefined ? { kind: 'free' } : entryAt(side, target)
}

export const childAt = (side: Side, t: Term, closed: boolean): At =>
    closed ? closedAt(side, t) : entryAt(side, t)

/** A `legacy` writes as its current term, and it reads as the union of its two terms. */
const legacyAs = (writes: boolean, t: TermNode<'legacy'>): Term =>
    writes ? t.inner : { kind: 'union', options: [t.inner, t.from] }

/**
 * A `held` reads its `outer` term where it writes, and its `inner` term where it reads. A `legacy`
 * acts as `legacyAs` states.
 */
const viewAt = (
    side: Side,
    t: Exclude<Term, TermNode<'ref'>>,
    closed: boolean,
): At => {
    switch (t.kind) {
        case 'refine':
            return { kind: 'refine', inner: inPlace(side, t.inner, closed) }
        case 'held':
            if (side.mode === 'raw') break
            return closedAt(side, side.mode === 'caller' ? t.outer : t.inner)
        case 'legacy':
            if (side.mode === 'raw') break
            return closedAt(side, legacyAs(side.mode === 'caller', t))
    }
    return { kind: 'term', def: t, side, closed }
}

/** A `fill` holds the name where the codec writes. A caller requires it, and the stored view reads it as optional. */
const markOf = (field: Field, mode: Mode): Presence => {
    switch (field.mark) {
        case 'req':
            return 'req'
        case 'fill':
            return mode === 'raw'
                ? 'fill'
                : mode === 'caller'
                  ? 'req'
                  : 'optional'
        default:
            return 'optional'
    }
}

const childrenAt = (side: Side, t: Term, closed: boolean): readonly At[] => {
    const down = recursionClass(t) === 'guard'
    return childrenOf(t).map((one) =>
        down ? childAt(side, one, closed) : inPlace(side, one, closed),
    )
}

const row = (c: Ctx, table: Table, l: At, r: At): boolean => {
    const restart = (r1: At) => c.prev(table, l, r1)
    switch (l.kind) {
        case 'entry':
            return c.prev(table, body(c.left, l.j), r)
        case 'free':
            return rightRows(c, restart, () => false, r)
        case 'refine':
            return row(c, table, l.inner, r)
        case 'term':
            break
    }
    const t = l.def
    const pair = (a: At) => (b: At) => pairX(c, table, a, b)
    switch (t.kind) {
        case 'never':
            return true
        case 'held':
        case 'legacy':
        case 'opaq':
            return rightRows(c, restart, () => false, r)
        case 'union':
            return t.options.every((option) =>
                row(c, table, inPlace(c.left, option, l.closed), r),
            )
        case 'set': {
            const elem = childAt(c.left, t.elem, l.closed)
            return rightRows(
                c,
                restart,
                (r1) =>
                    termOf(r1, (u, closed) =>
                        u.kind === 'set'
                            ? pair(elem)(childAt(c.right, u.elem, closed))
                            : formerOf(u) !== undefined,
                    ),
                r,
            )
        }
        case 'list': {
            const parts = (
                u: TermNode<'list'>,
                side: Side,
                closed: boolean,
            ) => ({
                pre: u.pre.map((one) => childAt(side, one, closed)),
                spread:
                    u.spread === undefined
                        ? undefined
                        : childAt(side, u.spread, closed),
                suf: u.suf.map((one) => childAt(side, one, closed)),
            })
            const mine = parts(t, c.left, l.closed)
            return rightRows(
                c,
                restart,
                (r1) =>
                    termOf(r1, (u, closed) => {
                        if (u.kind !== 'list') return formerOf(u) !== undefined
                        const theirs = parts(u, c.right, closed)
                        return listRows(
                            mine.pre.map(pair),
                            mine.spread === undefined
                                ? undefined
                                : pair(mine.spread),
                            mine.suf.map(pair),
                            theirs.pre,
                            theirs.spread,
                            theirs.suf,
                        )
                    }),
                r,
            )
        }
        case 'object': {
            const body = t.body
            const block =
                body.rest === undefined
                    ? () => true
                    : pair(childAt(c.left, body.rest, l.closed))
            return rightRows(
                c,
                restart,
                (r1) =>
                    termOf(r1, (u, closed) =>
                        u.kind === 'object'
                            ? Object.entries(body.fields).some(
                                  ([name, field]) => {
                                      const slot = slotAt(
                                          c.right,
                                          u.body,
                                          name,
                                          closed,
                                      )
                                      return (
                                          (markOf(field, c.left.mode) ===
                                              'req' ||
                                              slot.mark === 'req') &&
                                          pair(
                                              childAt(
                                                  c.left,
                                                  field.def,
                                                  l.closed,
                                              ),
                                          )(slot.at)
                                      )
                                  },
                              ) ||
                              Object.entries(u.body.fields).some(
                                  ([name, field]) =>
                                      !Object.hasOwn(body.fields, name) &&
                                      markOf(field, c.right.mode) === 'req' &&
                                      block(
                                          childAt(c.right, field.def, closed),
                                      ),
                              )
                            : formerOf(u) !== undefined,
                    ),
                r,
            )
        }
        case 'prim':
            return rightRows(
                c,
                restart,
                (r1) =>
                    termOf(r1, (u) =>
                        u.kind === 'prim'
                            ? primsApart(t, u)
                            : formerOf(u) !== undefined,
                    ),
                r,
            )
        // the arm for a kind that has no row is the build error, so a new kind is not a primitive
        default:
            return t satisfies never
    }
}

const termOf = (at: At, fam: (t: Term, closed: boolean) => boolean): boolean =>
    at.kind === 'term' && fam(at.def, at.closed)

/**
 * A pair that is not two entries holds a term below a wall. No cycle passes that pair, so it runs the
 * row at the same fuel.
 */
const pairX = (c: Ctx, table: Table, a: At, b: At): boolean =>
    a.kind === 'entry' && b.kind === 'entry'
        ? table.some(([i, j]) => i === a.j && j === b.j) ||
          c.prev([[a.j, b.j], ...table], body(c.left, a.j), body(c.right, b.j))
        : c.same(table, a, b)

const walkOf = <K extends Ctx>(
    row: (k: K, table: Table, l: At, r: At) => boolean,
    make: (c: Ctx) => K,
    left: Side,
    right: Side,
): ((n: number, table: Table, l: At, r: At) => boolean) => {
    const walk = (n: number, table: Table, l: At, r: At): boolean => {
        if (n === 0) return false
        const k: K = make({
            left,
            right,
            prev: (t, l1, r1) => walk(n - 1, t, l1, r1),
            same: (t, l1, r1) => row(k, t, l1, r1),
        })
        return row(k, table, l, r)
    }
    return walk
}

/**
 * The slot that an object gives one name: the declared field, or `optional` of the open block. Where
 * the object has no block, that is the bottom.
 */
const slotAt = (
    side: Side,
    b: Body,
    name: string,
    closed: boolean,
): { readonly mark: Presence; readonly at: At } => {
    const field = own(b.fields, name)
    if (field !== undefined)
        return {
            mark: markOf(field, side.mode),
            at: childAt(side, field.def, closed),
        }
    return {
        mark: 'optional',
        at:
            b.rest === undefined
                ? { kind: 'term', def: never, side, closed: true }
                : childAt(side, b.rest, closed),
    }
}

const rightRows = (
    c: Ctx,
    restart: (r: At) => boolean,
    fam: (r: At) => boolean,
    r: At,
): boolean => {
    switch (r.kind) {
        case 'entry':
            return fam(r) || restart(body(c.right, r.j))
        case 'refine':
            return fam(r) || rightRows(c, restart, fam, r.inner)
        case 'free':
            return fam(r)
        case 'term':
            switch (r.def.kind) {
                case 'never':
                    return true
                case 'union':
                    return (
                        fam(r) ||
                        r.def.options.every((option) =>
                            rightRows(
                                c,
                                restart,
                                fam,
                                inPlace(c.right, option, r.closed),
                            ),
                        )
                    )
            }
            return fam(r)
    }
}

/**
 * Both spreading: the lengths from `lo` to `hi + 1` reach every pair of positions.
 */
export const alignedRows = <L, R>(
    lpre: readonly L[],
    lsp: L | undefined,
    lsuf: readonly L[],
    rpre: readonly R[],
    rsp: R | undefined,
    rsuf: readonly R[],
): readonly (readonly [readonly L[], readonly R[]])[] => {
    if (lsp !== undefined && rsp !== undefined) {
        const lo = Math.max(
            lpre.length + lsuf.length,
            rpre.length + rsuf.length,
        )
        const hi =
            Math.max(lpre.length, rpre.length) +
            Math.max(lsuf.length, rsuf.length)
        return Array.from({ length: hi + 2 - lo }, (_, k) => lo + k).flatMap(
            (n) => {
                const ls = rowAt(lpre, lsp, lsuf, n)
                const rs = rowAt(rpre, rsp, rsuf, n)
                return ls === undefined || rs === undefined
                    ? []
                    : [[ls, rs] as const]
            },
        )
    }
    if (lsp === undefined) {
        const rs = rowAt(rpre, rsp, rsuf, lpre.length + lsuf.length)
        return rs === undefined ? [] : [[[...lpre, ...lsuf], rs] as const]
    }
    const ls = rowAt(lpre, lsp, lsuf, rpre.length + rsuf.length)
    return ls === undefined ? [] : [[ls, [...rpre, ...rsuf]] as const]
}

const listRows = (
    fpre: readonly ((r: At) => boolean)[],
    fsp: ((r: At) => boolean) | undefined,
    fsuf: readonly ((r: At) => boolean)[],
    pre: readonly At[],
    sp: At | undefined,
    suf: readonly At[],
): boolean =>
    alignedRows(fpre, fsp, fsuf, pre, sp, suf).every(([fs, us]) =>
        fs.some((f, at) => {
            const u = us[at]
            return u !== undefined && f(u)
        }),
    )

const rowAt = <T>(
    pre: readonly T[],
    spread: T | undefined,
    suf: readonly T[],
    n: number,
): readonly T[] | undefined => {
    const declared = pre.length + suf.length
    if (spread === undefined)
        return n === declared ? [...pre, ...suf] : undefined
    if (n < declared) return undefined
    return [
        ...pre,
        ...Array.from({ length: n - declared }, () => spread),
        ...suf,
    ]
}

/**
 * The fuel of a walk: one unit for each pair of entries below a guard, and for each unguarded
 * unfolding between two guards.
 */
const fuelOf = (left: Side, right: Side): number =>
    (left.bodies.length * right.bodies.length + 1) *
    (left.bodies.length + right.bodies.length + 2)

/**
 * `true` says that no datum is accepted by both positions at either orientation. `false` states
 * nothing: the test is sound, not complete.
 *
 * A `held`, a `legacy` and an `opaq` are disjoint only from the bottom. The admission of a `held` or a
 * `legacy` is a function that no reader can read without running it. An `opaq` admits every value.
 *
 * A `ref` with no target is a free variable, disjoint from the bottom alone.
 */
const apartAt = (left: Side, right: Side, l: At, r: At): boolean =>
    walkOf(row, (c) => c, left, right)(fuelOf(left, right), [], l, r)

const viewOf = (side: Side, at: At): At => {
    switch (at.kind) {
        case 'entry':
        case 'free':
            return at
        case 'refine':
            return { kind: 'refine', inner: viewOf(side, at.inner) }
        case 'term':
            return viewAt(side, at.def, at.closed)
    }
}

/**
 * A view keeps an entry an entry, so the root of a view is the root entry. `false` states nothing,
 * and so does a term with no graph.
 */
const apartIn = (mode: Mode, x: Term, y: Term): boolean => {
    const left = sideOf(x, mode)
    const right = sideOf(y, mode)
    if (left === undefined || right === undefined) return false
    return apartAt(
        left,
        right,
        { kind: 'entry', j: left.root },
        { kind: 'entry', j: right.root },
    )
}

/**
 * Whether two terms share no value and no attribute. `true` says that no datum is accepted by both
 * terms at either orientation. `false` states nothing, and so does a term with no graph.
 */
export const disjoint = (x: Term, y: Term): boolean => apartIn('raw', x, y)

/**
 * Two options whose views are disjoint are orthogonal: no value has two writers, and no attribute has
 * two readers. `false` states nothing, and so does a term with no graph.
 */
export const viewsDisjoint = (x: Term, y: Term): boolean =>
    apartIn('caller', x, y) && apartIn('stored', x, y)

export const callerApart = (x: Term, y: Term): boolean =>
    apartIn('caller', x, y)

export const storedApart = (x: Term, y: Term): boolean =>
    apartIn('stored', x, y)

/**
 * The write half: two writers of one value write one attribute. The read half: two readers of one
 * attribute read one value.
 */
type Half = 'write' | 'read'

/**
 * `one` says that both options sit in one flat scope, so a node that both options hold is one entry.
 */
type Agreement = Ctx & {
    readonly half: Half
    readonly viewL: Side
    readonly viewR: Side
    readonly one: boolean
    readonly unit: boolean
}

/**
 * A union is the join of its options, which exists only when the options are compatible. The two
 * options sit in one term, so each name binds once for both, and the decision reads one flat scope.
 * A term with no graph agrees with nothing.
 */
export const agrees = (x: Term, y: Term): boolean =>
    agreesAt('write', x, y, true) && agreesAt('read', x, y, true)

/** The two answers differ only on a pair that shares a node. */
export const agreesApart = (x: Term, y: Term): boolean =>
    agreesAt('write', x, y, false) && agreesAt('read', x, y, false)

/**
 * A write half is not asked, so a term that is only read (the stored term of a `legacy`) is judged by
 * this half alone.
 */
export const agreesRead = (x: Term, y: Term): boolean =>
    agreesAt('read', x, y, true)

/** The write half alone: two writers of one value write one attribute. */
export const agreesWrite = (x: Term, y: Term): boolean =>
    agreesAt('write', x, y, true)

/**
 * The write half of two factors of a meet. The open block is the unit of the meet, so each term agrees
 * with it: an object that is read open states nothing at a name that it does not declare. A declared
 * `opaque` writes the raw value, so it agrees only with a term that writes each common value alike.
 */
export const agreesMet = (x: Term, y: Term): boolean =>
    agreesAt('write', x, y, true, true)

/** `scoped` says whether the two options are two roots of one flat scope. */
const agreesAt = (
    half: Half,
    x: Term,
    y: Term,
    scoped: boolean,
    unit = false,
): boolean => {
    const mode: Mode = half === 'write' ? 'caller' : 'stored'
    const sidesOf = (m: Mode): readonly [Side, Side] | undefined => {
        if (scoped) return sharedSidesOf(x, y, m)
        const l = sideOf(x, m)
        const r = sideOf(y, m)
        return l === undefined || r === undefined ? undefined : [l, r]
    }
    const operands = sidesOf('raw')
    const views = sidesOf(mode)
    if (operands === undefined || views === undefined) return false
    const [left, right] = operands
    const [viewL, viewR] = views
    // one scope names each entry once, so each entry agrees with itself wherever the walk meets it
    const diagonal: Table = scoped ? left.bodies.map((_, j) => [j, j]) : []
    return walkOf(
        agreeRow,
        (c): Agreement => ({ ...c, half, viewL, viewR, one: scoped, unit }),
        left,
        right,
    )(
        fuelOf(left, right),
        diagonal,
        { kind: 'entry', j: left.root },
        { kind: 'entry', j: right.root },
    )
}

const isNeverAt = (at: At): boolean =>
    at.kind === 'term' && at.def.kind === 'never'

/**
 * A `held` writes inside its outer term and reads inside its inner term. Where that term is a `held`
 * too, the half acts inside its term in turn. An entry stops the walk.
 */
const heldIn = (half: Half, side: Side, at: At): At =>
    at.kind === 'term' && at.def.kind === 'held'
        ? heldIn(
              half,
              side,
              closedAt(side, half === 'write' ? at.def.outer : at.def.inner),
          )
        : at

/**
 * The rows that read no structure. The bottom agrees with every position. Two positions below the top
 * are bounded by the top. Two positions that share no datum agree, and so do the two positions inside
 * which their `held`s act, and the two views of the half.
 */
const isOpenBlockAt = (at: At): boolean =>
    at.kind === 'term' && at.def === openBlock

const agreeBase = (k: Agreement, l: At, r: At): boolean =>
    (k.unit && (isOpenBlockAt(l) || isOpenBlockAt(r))) ||
    isNeverAt(l) ||
    isNeverAt(r) ||
    (belowTopAt(k.left, l) && belowTopAt(k.right, r)) ||
    apartAt(k.left, k.right, l, r) ||
    apartAt(
        k.left,
        k.right,
        heldIn(k.half, k.left, l),
        heldIn(k.half, k.right, r),
    ) ||
    apartAt(k.viewL, k.viewR, viewOf(k.viewL, l), viewOf(k.viewR, r))

const legacyIn = (half: Half, side: Side, t: TermNode<'legacy'>): At =>
    closedAt(side, legacyAs(half === 'write', t))

/** The rows of the right operand of the agreement: a `legacy` agrees where the term that it acts as does. */
const agreeRight = (
    k: Agreement,
    restart: (r: At) => boolean,
    fam: (r: At) => boolean,
    r: At,
): boolean => {
    const own = (r1: At): boolean =>
        fam(r1) ||
        termOf(
            r1,
            (u) =>
                u.kind === 'legacy' &&
                rightRows(k, () => false, own, legacyIn(k.half, k.right, u)),
        )
    return rightRows(k, restart, own, r)
}

/** In one scope, an entry agrees with the same entry, because one entry has one meaning. */
const agreeRow = (k: Agreement, table: Table, l: At, r: At): boolean => {
    const restart = (r1: At) => k.prev(table, l, r1)
    const base = (r1: At) => agreeBase(k, l, r1)
    switch (l.kind) {
        case 'entry':
            return (
                base(r) ||
                (k.one && r.kind === 'entry' && r.j === l.j) ||
                k.prev(table, body(k.left, l.j), r)
            )
        case 'refine':
            return base(r) || agreeRow(k, table, l.inner, r)
        case 'free':
            return agreeRight(k, restart, base, r)
        case 'term':
            break
    }
    const t = l.def
    switch (t.kind) {
        case 'never':
            return true
        case 'union':
            return (
                base(r) ||
                t.options.every((option) =>
                    agreeRow(k, table, inPlace(k.left, option, l.closed), r),
                )
            )
        case 'held':
            return agreeRight(
                k,
                restart,
                (r1) =>
                    base(r1) ||
                    termOf(
                        r1,
                        (u) =>
                            u.kind === 'held' &&
                            sameAdapter(t, u) &&
                            pairX(
                                k,
                                table,
                                closedAt(k.left, t.inner),
                                closedAt(k.right, u.inner),
                            ),
                    ),
                r,
            )
        case 'set':
            return agreeRight(
                k,
                restart,
                (r1) =>
                    base(r1) ||
                    termOf(
                        r1,
                        (u, closed) =>
                            u.kind === 'set' &&
                            pairX(
                                k,
                                table,
                                childAt(k.left, t.elem, l.closed),
                                childAt(k.right, u.elem, closed),
                            ),
                    ),
                r,
            )
        case 'list':
            return agreeRight(
                k,
                restart,
                (r1) =>
                    base(r1) ||
                    termOf(
                        r1,
                        (u, closed) =>
                            u.kind === 'list' &&
                            alignedRows(
                                t.pre,
                                t.spread,
                                t.suf,
                                u.pre,
                                u.spread,
                                u.suf,
                            ).every(([ones, others]) =>
                                ones.every((one, at) => {
                                    const other = others[at]
                                    return (
                                        other === undefined ||
                                        pairX(
                                            k,
                                            table,
                                            childAt(k.left, one, l.closed),
                                            childAt(k.right, other, closed),
                                        )
                                    )
                                }),
                            ),
                    ),
                r,
            )
        case 'object':
            return agreeRight(
                k,
                restart,
                (r1) =>
                    base(r1) ||
                    termOf(
                        r1,
                        (u, closed) =>
                            u.kind === 'object' &&
                            bodiesAgree(k, table, t.body, u.body, {
                                left: l.closed,
                                right: closed,
                            }),
                    ),
                r,
            )
        case 'legacy':
            return base(r) || agreeRow(k, table, legacyIn(k.half, k.left, t), r)
        case 'prim':
        case 'opaq':
            return agreeRight(k, restart, base, r)
        // the arm for a kind that has no row is the build error
        default:
            return t satisfies never
    }
}

const bodiesAgree = (
    k: Agreement,
    table: Table,
    a: Body,
    b: Body,
    closed: { readonly left: boolean; readonly right: boolean },
): boolean => {
    const fieldOf = (body: Body, name: string): Field =>
        own(body.fields, name) ?? markField('optional', body.rest ?? never)
    const mayAgree = (name: string) =>
        k.half === 'write' || fillsAgree(fieldOf(a, name), fieldOf(b, name))
    return (
        Object.entries(a.fields).every(
            ([name, field]) =>
                mayAgree(name) &&
                pairX(
                    k,
                    table,
                    childAt(k.left, field.def, closed.left),
                    slotAt(k.right, b, name, closed.right).at,
                ),
        ) &&
        Object.entries(b.fields).every(
            ([name, field]) =>
                mayAgree(name) &&
                pairX(
                    k,
                    table,
                    slotAt(k.left, a, name, closed.left).at,
                    childAt(k.right, field.def, closed.right),
                ),
        ) &&
        (a.rest === undefined ||
            pairX(
                k,
                table,
                childAt(k.left, a.rest, closed.left),
                b.rest === undefined
                    ? { kind: 'term', def: never, side: k.right, closed: true }
                    : childAt(k.right, b.rest, closed.right),
            ))
    )
}

/**
 * A required slot lies below a fill, a fill lies below a fill of one fill value, and a fill lies
 * below no other slot. Every other pair agrees.
 */
const fillsAgree = (a: Field, b: Field): boolean =>
    absentBelow(a, b, 'relation') || absentBelow(b, a, 'relation')

/**
 * Each conjunct holds of each attribute that the position stores, so the conjuncts are an upper bound
 * on the position. A precondition refuses at `inexact`. A dispatch reads the conjuncts alone, because
 * a dispatch needs an upper bound.
 *
 * A recursion is no finite conjunction, so the walk spends `fuel` on each entry met again.
 */
export const guardAt = (
    side: Side,
    at: At,
    segments: readonly (string | number)[],
    fuel: number,
): Guard => {
    const conjuncts: PreconditionAtom[] = []
    let inexact: Guard['inexact']
    const walk = (
        at: At,
        segments: readonly (string | number)[],
        fuel: number,
    ): void => {
        const refuse = (what: string) => {
            inexact ??= { segments, what }
        }
        if (fuel === 0) {
            refuse('a recursion')
            return
        }
        switch (at.kind) {
            case 'entry':
                walk(body(side, at.j), segments, fuel - 1)
                return
            case 'free':
                refuse('a name that no scope binds')
                return
            case 'refine':
                if (belowTopAt(side, at.inner)) refuse('a refinement')
                walk(at.inner, segments, fuel)
                return
        }
        const t = at.def
        switch (t.kind) {
            case 'prim':
                conjuncts.push(
                    t.v === undefined
                        ? { segments, type: ground[t.base].member }
                        : { segments, in: storedLiterals(oneAlternative(t)) },
                )
                return
            case 'union': {
                const options: Term[] = []
                for (const option of t.options) {
                    const one = storedLiteralAt(
                        side,
                        inPlace(side, option, at.closed),
                    )
                    if (one !== undefined) options.push(one)
                }
                const alts =
                    options.length === t.options.length
                        ? unionAlternatives(options)
                        : undefined
                if (alts) {
                    conjuncts.push({ segments, in: storedLiterals(alts) })
                    return
                }
                refuse('a union of terms that are not literals at one base')
                // the union stores what one option stores, so a path that each option pins holds
                // one of the literals of the options there
                const each = t.options.map(
                    (option) =>
                        guardAt(
                            side,
                            inPlace(side, option, at.closed),
                            segments,
                            fuel,
                        ).conjuncts,
                )
                conjuncts.push(...pinnedByEach(each))
                return
            }
            case 'opaq':
                conjuncts.push({ segments, exists: true })
                return
            // the stored view of an older reading is the union of its two terms, and it reads
            // every attribute where one of them does. No precondition of that union is built.
            case 'legacy':
                if (
                    storedOpaqueAt(side, closedAt(side, t.inner)) ||
                    storedOpaqueAt(side, closedAt(side, t.from))
                )
                    conjuncts.push({ segments, exists: true })
                else refuse('an older reading whose terms read some attributes')
                return
            case 'held':
                walk(closedAt(side, t.inner), segments, fuel)
                return
            case 'object': {
                const { rest } = t.body
                if (
                    rest === undefined ||
                    !storedOpaqueAt(side, childAt(side, rest, at.closed))
                )
                    refuse('a closed object')
                conjuncts.push({ segments, type: 'M' })
                for (const [key, field] of Object.entries(t.body.fields)) {
                    if (field.mark !== 'req') {
                        refuse(`an object whose key '${key}' is not required`)
                        continue
                    }
                    walk(
                        childAt(side, field.def, at.closed),
                        [...segments, key],
                        fuel,
                    )
                }
                return
            }
            case 'list':
                refuse('a list')
                return
            case 'set':
                refuse('a set')
                return
            case 'never':
                refuse('`never`')
                return
            // a kind left out would state no precondition with no error. This arm is the build error
            default:
                t satisfies never
        }
    }
    walk(at, segments, fuel)
    return { conjuncts, inexact }
}

const pinnedByEach = (
    each: readonly (readonly PreconditionAtom[])[],
): PreconditionAtom[] => {
    const [head, ...others] = each.map((conjuncts) => {
        const pins = new Map<
            string,
            Extract<PreconditionAtom, { in: unknown }>
        >()
        for (const one of conjuncts) {
            if ('in' in one) pins.set(JSON.stringify(one.segments), one)
        }
        return pins
    })
    const met: PreconditionAtom[] = []
    for (const [id, pin] of head ?? []) {
        const theirs = others.map((pins) => pins.get(id))
        if (theirs.some((one) => one === undefined)) continue
        const ls = new Map<string, StoredLiteral>()
        for (const one of [pin, ...theirs]) {
            for (const l of one?.in ?? []) ls.set(JSON.stringify(l), l)
        }
        met.push({
            segments: pin.segments,
            in: [pin.in[0], ...[...ls.values()].slice(1)],
        })
    }
    return met
}

export type Guard = {
    readonly conjuncts: readonly PreconditionAtom[]
    readonly inexact?:
        | {
              readonly segments: readonly (string | number)[]
              readonly what: string
          }
        | undefined
}

const storedLiteralAt = (side: Side, at: At): Term | undefined => {
    if (at.kind !== 'term') return undefined
    switch (at.def.kind) {
        case 'prim':
            return at.def.v === undefined ? undefined : at.def
        case 'held':
            return storedLiteralAt(side, closedAt(side, at.def.inner))
        default:
            return undefined
    }
}

const storedOpaqueAt = (side: Side, at: At): boolean => {
    const here = at.kind === 'entry' ? body(side, at.j) : at
    if (here.kind !== 'term') return false
    switch (here.def.kind) {
        case 'opaq':
            return true
        case 'legacy':
            return (
                storedOpaqueAt(side, closedAt(side, here.def.inner)) ||
                storedOpaqueAt(side, closedAt(side, here.def.from))
            )
        case 'held':
            return storedOpaqueAt(side, closedAt(side, here.def.inner))
        default:
            return false
    }
}

/** The DynamoDB attribute of each alternative, as the base writes it. */
const storedLiterals = (alts: Alternatives): NonEmpty<StoredLiteral> => {
    switch (alts.base) {
        case 'string':
            return eachOf(alts.ls, (v) => ({ S: v }))
        case 'number':
            return eachOf(alts.ls, (v) => ({ N: v.digits }))
        case 'boolean':
            return eachOf(alts.ls, (v) => ({ BOOL: v }))
        case 'binary':
            return eachOf(alts.ls, (v) => ({ B: v }))
    }
}

const eachOf = <V>(
    ls: NonEmpty<V>,
    stored: (v: V) => StoredLiteral,
): NonEmpty<StoredLiteral> => {
    const [one, ...more] = ls
    return [stored(one), ...more.map(stored)]
}

const never: TermNode<'never'> = { kind: 'never' }
