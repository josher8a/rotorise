/**
 * **The decisions over the graph of a closed codec**: disjointness and compatibility, the model's
 * `Scoped.disjoint` and `Scoped.compat`.
 *
 * Each decision reads the flat scope that the emitter prints for a closed codec ({@link flatOf}): an
 * entry for each entry of each cycle, the root, and each child of a container. Below a guard a walk
 * assumes a pair of entries while it compares the two bodies. At an unguarded position a walk
 * unfolds an entry. A fuel bounds each walk as the model's fuel does, so the host and the model
 * compute one function.
 *
 * **The host has one disjointness decision**, the walk of this file. {@link agrees}, path narrowing
 * and the disjointness rows each read the walk, and each Lean twin reads `Scoped.disjoint`.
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

/** The stored value of a literal: the members a literal stores, and no set, list or map. */
export type StoredLiteral =
    | Attribute<'S'>
    | Attribute<'N'>
    | Attribute<'BOOL'>
    | Attribute<'B'>

/**
 * **A stored fact at a path that a condition expression tests**: the stored attribute at
 * `segments` holds one of the values in `in`, holds the member `type`, or exists. The three forms
 * are DynamoDB's `IN`, `attribute_type` and `attribute_exists`. Rotorise states the fact, and the
 * caller's expression library renders the fact.
 */
export type Precondition =
    | {
          readonly segments: readonly (string | number)[]
          readonly in: NonEmpty<StoredLiteral>
      }
    | {
          readonly segments: readonly (string | number)[]
          readonly type: AttributeName
      }
    | { readonly segments: readonly (string | number)[]; readonly exists: true }

import {
    absentBelow,
    childrenOf,
    componentsOf,
    entryOrder,
    formerOf,
    ground,
    markField,
    memoClosed,
    oneAlternative,
    primsApart,
    sameAdapter,
    targetOf,
    unionAlternatives,
} from './term'
import { own } from './value'

/** The term, or one of its two views. */
type Mode = 'raw' | 'caller' | 'stored'

/**
 * **The flat scope of a term, as the emitter prints the closed codec**: the entries of each cycle in
 * the order of {@link entryOrder}, scope by scope in the order of {@link componentsOf}, then the root
 * where no cycle holds it, then each child of a container as an entry of its own.
 *
 * A position above every guard names an entry of a cycle only, so `cycles` holds the entries that
 * such a position names. **Each child of a container is an entry**, so `index` holds an entry for
 * each term at such a child. A child that a cycle holds is the entry of the cycle, and every other
 * child is an entry after the root, in the order that the walk of the bodies meets it. A wall closes
 * the names below it, so the children below a wall stay in place. A cycle passes no wall, so no
 * cycle passes a term in place, and the walk below a wall needs no table.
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
            return { kind: 'refused', reason: order.reason }
        bodies.push(...order.entries)
    }
    for (const one of [root, other]) if (!bodies.includes(one)) bodies.push(one)
    const cycles = new Map(bodies.map((one, j) => [one, j]))
    const index = new Map(cycles)
    // a child of a container is an entry: an entry of a cycle, or a new entry after the others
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
    // the children of a term in place: a container hoists each child, and a wall keeps them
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
    // a term in place above every guard: an entry of a cycle is visited as an entry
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
 * **The flat scope of a term**, or the reason that the term has no scoped form. The flat scope of a
 * closed root is built one time, so each reader that runs after the scope closes reads one scope.
 */
export const flatOf: (root: Term) => FlatResult = memoClosed((root) =>
    buildFlat(root),
)

/**
 * **The flat scope of two options**, the model's `Closed.Shared`: one scope with two roots. A node
 * that both options hold is one entry, so a position of one option and a position of the other that
 * name the node name one entry.
 */
export const sharedFlatOf = (left: Term, right: Term): FlatResult =>
    buildFlat(left, right)

/**
 * **A position of the graph**: an entry, a term in place, a refinement over a position, or a `ref`
 * with no target. A term below a wall is `closed`: its children stay in place.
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

/**
 * **A term in place**: the flat scope reads a `ref` as its target or its entry, and a `refine` as a
 * refinement over a position, so a term in place is neither.
 */
type PlacedTerm = Exclude<Term, TermNode<'ref' | 'refine'>>

/** An entry of the flat scope. */
export type Entry = { readonly kind: 'entry'; readonly j: number }

/** A `ref` with no target. */
type Free = { readonly kind: 'free' }

/** One operand: its entries, its view, and the entries that reach an adapter. */
export type Side = {
    readonly bodies: readonly Term[]
    readonly cycles: ReadonlyMap<Term, number>
    readonly index: ReadonlyMap<Term, number>
    readonly root: number
    readonly mode: Mode
    /** The entries that reach an adapter in the operand that the test reads. */
    readonly adapts: readonly boolean[]
    readonly stable: boolean
}

/** The pairs of entries assumed apart, or assumed to agree. */
type Table = readonly (readonly [number, number])[]

/**
 * **The context of a walk**: the two operands, the walk at the next fuel (`prev`), and the row at
 * the same fuel (`same`). One walk serves each relation, and only the row differs.
 */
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

/**
 * **The two operands of one scope**: one flat scope that holds both options, so the two sides share
 * their bodies, and the second side reads the second root.
 */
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

/**
 * **The entries that reach an adapter**, the model's `adOf`: the table after one round per entry,
 * and whether the table is a fixed point (`adStable`).
 */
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

/** Whether a position reaches an adapter, where `table` answers at each entry. */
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
            if (t.kind === 'held' || t.kind === 'legacy') return true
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

/** **A position below the top**, the model's `belowTop`: the position reaches no adapter. */
export const belowTopAt = (side: Side, at: At): boolean =>
    side.stable && !reachesAdapter(side.adapts, at)

/** The body of an entry, in the operand that the test reads. */
export const body = (side: Side, j: number): At => {
    const t = side.bodies[j] as Term
    if (t.kind !== 'ref') return viewAt(side, t, false)
    const target = targetOf(t)
    return target === undefined ? { kind: 'free' } : place(side, target)
}

/**
 * **A term in place above every guard**: a `ref` reads its target, an entry of a cycle prints as its
 * entry, and any other term prints in place.
 */
const place = (side: Side, t: Term): At => {
    const j = side.cycles.get(t)
    if (j !== undefined) return { kind: 'entry', j }
    if (t.kind !== 'ref') return viewAt(side, t, false)
    const target = targetOf(t)
    return target === undefined ? { kind: 'free' } : place(side, target)
}

/** **A term in place below a wall**: a `ref` reads its target, and the term names no entry. */
export const closedAt = (side: Side, t: Term): At => {
    if (t.kind !== 'ref') return viewAt(side, t, true)
    const target = targetOf(t)
    return target === undefined ? { kind: 'free' } : closedAt(side, target)
}

/** A term in place, below a wall or above every guard. */
export const inPlace = (side: Side, t: Term, closed: boolean): At =>
    closed ? closedAt(side, t) : place(side, t)

/**
 * **A child of a container above every wall is an entry.** {@link flatOf} holds an entry for each
 * such child, so a child with no entry is a broken invariant of the flat scope, and throws.
 *
 * The throw stays. A total form needs a second statement of the flat scope: either a default entry
 * that hides a missed child, or a child that carries its own entry, which is the index again. No
 * public builder reaches the throw, and the spec of the flat scope walks generated codecs to pin
 * that.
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

/** **A child of a container**: an entry, or a term in place below a wall. */
export const childAt = (side: Side, t: Term, closed: boolean): At =>
    closed ? closedAt(side, t) : entryAt(side, t)

/**
 * **The view of a term in place**, the model's `viewG`. A `held` reads its caller side, and a
 * `legacy` reads its inner term where it writes and the union of its inner term and its stored term
 * where it reads. A refinement
 * is a position over its inner term.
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
            return closedAt(
                side,
                side.mode === 'caller'
                    ? t.inner
                    : { kind: 'union', options: [t.inner, t.from] },
            )
    }
    return { kind: 'term', def: t, side, closed }
}

/** **The presence of a field in the view**: a `fill` holds the name where it writes. */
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

/** The positions of a term in place: a container names an entry at each child, and a wall closes. */
const childrenAt = (side: Side, t: Term, closed: boolean): readonly At[] => {
    const down = t.kind === 'list' || t.kind === 'set' || t.kind === 'object'
    return childrenOf(t).map((one) =>
        down ? childAt(side, one, closed) : inPlace(side, one, closed),
    )
}

/**
 * **One row per operation of the left operand**, the model's `rowG`, with `prev` as the walk at
 * the next fuel.
 */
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

/** A family over a term in place; every other position answers `false`. */
const termOf = (at: At, fam: (t: Term, closed: boolean) => boolean): boolean =>
    at.kind === 'term' && fam(at.def, at.closed)

/**
 * **A pair of positions below a guard**, the model's `pairX`, for both relations. A pair of entries
 * already assumed holds, and a new pair is assumed while the walk compares the two bodies. Each
 * child of a container is an entry, so any other pair has a term in place below a wall: a closed
 * term names no entry, so no cycle passes through the pair. That pair runs the row at the same
 * fuel.
 */
const pairX = (c: Ctx, table: Table, a: At, b: At): boolean =>
    a.kind === 'entry' && b.kind === 'entry'
        ? table.some(([i, j]) => i === a.j && j === b.j) ||
          c.prev([[a.j, b.j], ...table], body(c.left, a.j), body(c.right, b.j))
        : c.same(table, a, b)

/**
 * **The walk of one relation**, the model's `walk`: the fuel and the table live here, and the row
 * of the relation is the argument. `make` gives the context of the relation from the context of
 * the walk. An empty fuel answers `false`.
 */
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
 * **The slot that an object gives one name**: the declared field, or `optional` of the open block,
 * which is the bottom where the object has no block.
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

/**
 * **The rows of the right operand**, the model's `rightC`. `fam` answers each position first. The
 * bottom agrees with every position. A union agrees where each option does, and a refinement
 * where its inner position does. An entry unfolds through `restart`.
 */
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
 * **The aligned rows of two list shapes**, the model's `alignedRows`: one pair of rows at each
 * common length. **Either side without a spread** fixes the one length, and the pair is absent
 * where the other side refuses that length. **Both spreading**: the shapes share the lengths from
 * `max (p1 + s1) (p2 + s2)` up. The middle positions pair the two spreads from `hi + 1` up, where
 * `hi` is `max p1 p2 + max s1 s2`, and each longer row re-spreads the row at `hi + 1`. So the
 * lengths from the first bound to `hi + 1` reach every pair of positions.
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

/**
 * **Two list shapes apart**, the model's `listRowG`. Two values of different lengths differ, so
 * the shapes are disjoint where the aligned rows at each common length hold one disjoint position.
 */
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

/**
 * **The row a list shape assigns to `n` positions**, the model's `rowOfG`: the prefix, the spread
 * as often as the middle needs, then the suffix. `undefined` is a length the shape refuses.
 */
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
 * **The fuel of a walk between two operands**, the model's: one unit for each pair of entries below
 * a guard, and for each unguarded unfolding between two guards.
 */
const fuelOf = (left: Side, right: Side): number =>
    (left.bodies.length * right.bodies.length + 1) *
    (left.bodies.length + right.bodies.length + 2)

/**
 * **Whether two positions share no datum**, the model's walk `decG` with no assumed pair, at the
 * fuel of the two operands. `true` says that no datum is accepted by both positions at either
 * orientation. `false` states nothing: the test is sound, not complete.
 *
 * **A `held`, a `legacy` and `opaque` are disjoint only from the bottom.** The admission
 * of the first two is a function that no reader can read without running it, and `opaque` admits
 * every value. The views read a `held` ({@link viewOf}).
 *
 * **A `ref` with no target is a free variable.** The model has none, because the emitter prints no
 * codec that holds one. A free variable is disjoint from the bottom alone.
 */
const apartAt = (left: Side, right: Side, l: At, r: At): boolean =>
    walkOf(row, (c) => c, left, right)(fuelOf(left, right), [], l, r)

/**
 * **The view of a position**, the model's `viewG` on a graph term: an entry stays an entry, and a
 * term reads its view at the operand of the view.
 */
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
 * **Whether two terms share no datum in one mode**: the walk of {@link apartAt} with no assumed
 * pair, each term rooted as its own graph at its root entry, at the fuel of the two graphs. A view
 * keeps an entry an entry, so the root of a view is the root entry. `false` states nothing, and so
 * does a term with no graph.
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
 * **Whether two terms share no value and no attribute**, the model's `Closed.disjoint`: the walk of
 * {@link apartAt} over the raw graphs. `true` says that no datum is accepted by both terms at either
 * orientation (`Closed.disjoint_sound`). `false` states nothing, and so does a term with no graph.
 */
export const disjoint = (x: Term, y: Term): boolean => apartIn('raw', x, y)

/**
 * **Whether the two pairs of views are disjoint**, the model's `Closed.viewsDisjoint`: the caller
 * views share no value, and the stored views share no attribute. Two options whose views are
 * disjoint are orthogonal: no value has two writers, and no attribute has two readers
 * (`Closed.viewsDisjoint_sound`). `false` states nothing, and so does a term with no graph.
 */
export const viewsDisjoint = (x: Term, y: Term): boolean =>
    apartIn('caller', x, y) && apartIn('stored', x, y)

/**
 * **Whether the caller views of two terms share no value**, the caller half of the model's
 * `Closed.viewsDisjoint`: {@link apartIn} at the caller view of each term, the model's `viewG`. A
 * `held` reads its held side, and an older reading reads its current form.
 */
export const callerApart = (x: Term, y: Term): boolean =>
    apartIn('caller', x, y)

/**
 * **Whether the stored views of two terms share no attribute**, the model's `narrowC` at one
 * option: {@link apartIn} at the stored view of each term.
 */
export const storedApart = (x: Term, y: Term): boolean =>
    apartIn('stored', x, y)

/* ── compatibility ────────────────────────────────────────────────────────────────────── */

/**
 * One half of agreement: on the write half two writers of one value write one attribute, and on
 * the read half two readers of one attribute read one value. The write half is the model's
 * orientation `.host`, and the read half is `.dual`.
 */
type Half = 'write' | 'read'

/**
 * **Where the decision is**: the half, the two operands, the two operands of the view, and whether
 * the two operands are one scope. `one` is the model's identification `oneScope`, and its absence is
 * `twoScopes`. One scope holds both options in one flat scope ({@link sharedFlatOf}), so a node that
 * both options hold is one entry.
 */
type Agreement = Ctx & {
    readonly half: Half
    readonly viewL: Side
    readonly viewR: Side
    readonly one: boolean
}

/**
 * **Whether two options agree on both halves**, the model's `Scoped.compatPair`. A union is the
 * join of its options, and the join of two lawful options exists exactly when the two are
 * compatible (Lawson: `s ∨ t` exists iff `s ∼ t`). Compatibility of two partial bijections is two
 * halves of agreement. `true` gives agreement on both halves of the two meanings
 * (`Closed.Shared.compat_of_compatPair`). The two options sit in one term, so lexical scope binds
 * each name once for both, and the decision reads one flat scope that holds both ({@link sharedFlatOf}).
 * A term with no graph agrees with nothing.
 */
export const agrees = (x: Term, y: Term): boolean =>
    agreesAt('write', x, y, true) && agreesAt('read', x, y, true)

/**
 * **Whether two options agree on both halves, read as two scopes**, the model's
 * `Closed.compatPair`: the decision identifies no entry of one option with an entry of the other.
 * {@link agrees} reads one scope, so the two answers differ only on a pair that shares a node.
 */
export const agreesApart = (x: Term, y: Term): boolean =>
    agreesAt('write', x, y, false) && agreesAt('read', x, y, false)

/**
 * **Whether two terms agree on the read half**, the model's `Scoped.compat` at the stored view: an
 * attribute that both terms read is read to one value. A write half is not asked, so a term that
 * is only read (the stored term of a `legacy`) is judged by this half alone. The two terms sit in
 * one scope, as in {@link agrees}.
 */
export const agreesRead = (x: Term, y: Term): boolean =>
    agreesAt('read', x, y, true)

/**
 * **One half of agreement**, the model's `Scoped.compat` at the orientation of the half. `scoped`
 * says whether the two options are two roots of one flat scope.
 */
const agreesAt = (half: Half, x: Term, y: Term, scoped: boolean): boolean => {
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
    // the model's `diagTbl`: one scope names each entry once, so the walk assumes each entry to
    // agree with itself wherever it meets the pair, below a guard as well as at a root
    const diagonal: Table = scoped ? left.bodies.map((_, j) => [j, j]) : []
    return walkOf(
        agreeRow,
        (c): Agreement => ({ ...c, half, viewL, viewR, one: scoped }),
        left,
        right,
    )(
        fuelOf(left, right),
        diagonal,
        { kind: 'entry', j: left.root },
        { kind: 'entry', j: right.root },
    )
}

/** The bottom, as a position. */
const isNeverAt = (at: At): boolean =>
    at.kind === 'term' && at.def.kind === 'never'

/**
 * **The position inside which a `held` acts on one half**, the model's `heldIn`: a `held` writes
 * inside its outer term and reads inside its inner term. Where that term is a `held` too, the half
 * acts inside its term in turn. An entry stops the walk.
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
 * **The rows that read no structure**, the model's `cbaseG`. The bottom agrees with every
 * position. Two positions below the top are bounded by the top. Two positions that share no datum
 * agree, and so do the two positions inside which their `held`s act, and the two views of the half.
 */
const agreeBase = (k: Agreement, l: At, r: At): boolean =>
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

/**
 * **One row per operation of the left operand**, the model's `rowSpecC`, with `prev` as the walk at
 * the next fuel. In one scope, an entry agrees with the same entry, because one entry has one
 * meaning (`identSound_oneScope`). A set and an object compare their positions below the guard ({@link pairX}). A
 * list compares the aligned rows at each common length ({@link alignedRows}). A `held` compares its inner terms, which are closed, through the same test.
 */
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
            return rightRows(k, restart, base, r)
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
        // two `held`s of one adapter agree where their inner terms agree
        case 'held':
            return rightRows(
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
            return rightRows(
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
            return rightRows(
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
            return rightRows(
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
        case 'prim':
        case 'legacy':
        case 'opaq':
            return rightRows(k, restart, base, r)
        // the arm for a kind that has no row is the build error
        default:
            return t satisfies never
    }
}

/**
 * **Two bodies agree**, the model's `objK`: at each name that a body declares, the two slots agree
 * and answer alike at absence, and the two open blocks agree. An undeclared name holds `optional`
 * of the open block, which is the bottom where the body has no block.
 */
const bodiesAgree = (
    k: Agreement,
    table: Table,
    a: Body,
    b: Body,
    closed: { readonly left: boolean; readonly right: boolean },
): boolean => {
    const fieldOf = (body: Body, name: string): Field =>
        own(body.fields, name) ?? markField('optional', body.rest ?? never)
    const absent = (name: string) =>
        k.half === 'write' || fillsAgree(fieldOf(a, name), fieldOf(b, name))
    return (
        Object.entries(a.fields).every(
            ([name, field]) =>
                absent(name) &&
                pairX(
                    k,
                    table,
                    childAt(k.left, field.def, closed.left),
                    slotAt(k.right, b, name, closed.right).at,
                ),
        ) &&
        Object.entries(b.fields).every(
            ([name, field]) =>
                absent(name) &&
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
 * **Two fields read a map without the name to one value**, or one of the two reads no such map. A
 * field with a fill reads such a map to its fill value. The model's `absentAgreeG` admits two slots
 * where one lies below the other at the absent row of the `relation` order ({@link absentBelow}). A
 * required slot lies below a fill, a fill lies below a fill of one fill value, and a fill lies
 * below no other slot. Every other pair agrees.
 */
const fillsAgree = (a: Field, b: Field): boolean =>
    absentBelow(a, b, 'relation') || absentBelow(b, a, 'relation')

/**
 * **The guard of a position at a path**, the model's `termPreAt`, as conjuncts: `in` for a literal
 * or a union of literals at one base, `type` for a ground base, `exists` for `opaque` and for
 * `legacy`, and `type M` with the conjuncts of each required key for an object. A `held`
 * reads its stored side, and a refinement reads its inner term.
 *
 * **Each conjunct holds of each attribute that the position stores**, so the conjuncts are an upper
 * bound on the position. `inexact` names the first position where the conjunction admits more than
 * the position: a refinement below the top, a closed object, a key that is not required, a list, a
 * set, `never`, a recursion, or a union of terms that are not literals at one base. A precondition
 * refuses at `inexact`. A dispatch reads the conjuncts alone, because a dispatch needs an upper bound.
 *
 * `fuel` is the model's bound on the unfoldings of an entry: the count of the entries plus one. An
 * entry met again is a recursion, which no finite conjunction states, and the walk spends the bound
 * on it.
 */
export const guardAt = (
    side: Side,
    at: At,
    segments: readonly (string | number)[],
    fuel: number,
): Guard => {
    const conjuncts: Precondition[] = []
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
            // every attribute where one of them does. No precondition of the union of two other
            // terms is built, so the precondition is a refusal, as the model's `termPreAt` gives `none`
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

/** The `in` conjunct at each path that every guard pins, at the union of their literals. */
const pinnedByEach = (
    each: readonly (readonly Precondition[])[],
): Precondition[] => {
    const [head, ...others] = each.map((conjuncts) => {
        const pins = new Map<string, Extract<Precondition, { in: unknown }>>()
        for (const one of conjuncts) {
            if ('in' in one) pins.set(JSON.stringify(one.segments), one)
        }
        return pins
    })
    const met: Precondition[] = []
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

/** The conjuncts of a guard, and the first position where the conjunction admits more. */
export type Guard = {
    readonly conjuncts: readonly Precondition[]
    readonly inexact?:
        | {
              readonly segments: readonly (string | number)[]
              readonly what: string
          }
        | undefined
}

/**
 * **The literal that the stored view of a position is**, the model's `storedLitG`: a literal, or
 * the stored side of a `held` over one. An entry is no literal.
 */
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

/**
 * **Whether the stored view of a position is `opaque`**, the model's `storedOpaqG` at the body of
 * the entry that the position names. A `legacy` reads every attribute where its inner term or its
 * stored term does, so its stored view is the union of the two.
 */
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

/** The stored attribute of each alternative, as the base writes it. */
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
