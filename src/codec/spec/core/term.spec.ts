/**
 * The functions of a term, against the rules they are ported from.
 *
 * Each test names the rule of the judgement, of choice or of the equations that the answer serves, not the answer. The terms are
 * built as data rather than through the constructors on purpose: the point of `term.ts` is that the
 * model's language is expressible directly, so a test that could only reach a term through a codec
 * would be testing the conversion twice and the language never.
 */

import { describe, expect, it } from 'vitest'
import { DynamoNumber } from '../../attribute'
import { opened } from '../../clause'
import type { AnyCodec } from '../../codec'
import {
    array,
    at,
    decimal,
    held,
    legacy,
    object,
    opaque,
    optional,
    ref,
    refine,
    scope,
    set,
    string,
    termOf,
    union,
} from '../../codec'
import { assignmentOf, judgeLegacy } from '../../denote'
import { leanClosedOf } from '../../lean/lean'
import { failed, orThrow } from '../../result'
import { flatOf } from '../../scoped'
import type { Field, RefSlot, Term, TermNode } from '../../term'
import {
    childrenOf,
    clauseForm,
    closedCopy,
    componentsOf,
    fillEquals,
    formerOf,
    holdsNoValue,
    isOpaqueSugar,
    kindName,
    literalAlternatives,
    mapChildren,
    member,
    namesOnePair,
    occV,
    onCycle,
    openRefusal,
    optionsOf,
    ownsNullOf,
    recursionRefusal,
    sameOrigin,
    sameTerm,
    storedPin,
    unanimous,
    unboundRefs,
    unionAlternatives,
    unionNodeOf,
    widensRead,
} from '../../term'

const erase = (codec: unknown): AnyCodec => codec as AnyCodec

const str: Term = { kind: 'prim', base: 'string' }
/** A `ref` whose scope binds its name to the term. */
const refTo = (target: Term): Term => ({
    kind: 'ref',
    slot: { name: 'T', bound: { T: target } },
})
const bool: Term = { kind: 'prim', base: 'boolean' }

type Held = TermNode<'held'>
type Legacy = TermNode<'legacy'>
type Refine = TermNode<'refine'>

const literal = (base: 'string' | 'boolean', v: string | boolean): Term =>
    ({ kind: 'prim', base, v }) as Term
const A = literal('string', 'A')
const flag = literal('boolean', true)
const unionOf = (...options: Term[]): Term => ({ kind: 'union', options })
const legacyOf = (inner: Term): Legacy => ({
    kind: 'legacy',
    inner,
    from: { kind: 'opaq' },
    r: () => undefined,
    judged: judgeLegacy,
})
const heldDef = (): Held => {
    const codec = held(string, string, {
        encode: (v: string) => v,
        decode: (v: string) => v,
    })
    return codec.def as Held
}

describe('the member a term stores', () => {
    /**
     * The rule `(union)` concludes `μ` where every option agrees and `⊤` otherwise. `⊤` is the honest
     * index for a term that writes two members, and it is what costs the union (W) and its
     * read-side corollary — so the difference between the two answers is a difference in which
     * laws pin the term, not a nicety.
     */
    it('a union stores one member only where every option stores that member', () => {
        expect(
            member({
                kind: 'union',
                options: [str, { kind: 'prim', base: 'number' }],
            }),
        ).toBe(undefined)
        expect(
            member({
                kind: 'union',
                options: [
                    { kind: 'prim', base: 'number' },
                    { kind: 'set', elem: { kind: 'prim', base: 'number' } },
                ],
            }),
        ).toBe(undefined)
        // one option is the model's `union(c) ≡ c` at the index
        expect(member({ kind: 'union', options: [str] })).toBe('S')
    })

    /**
     * The judgement gives two terms a `⊤` index and gives each a different reason: a free `ref` names no
     * target, and `opaque` writes whatever the value turns out to be. A term
     * with no member is one only (MP) constrains. A union of several members answers nothing for a
     * third reason, which is `unanimous` and is asked in its own test.
     */
    it('the two terms whose member the term does not determine answer nothing', () => {
        expect(member({ kind: 'ref', slot: { name: 'X' } })).toBe(undefined)
        expect(member({ kind: 'opaq' })).toBe(undefined)
    })

    /**
     * The equation `μ(w(c)) = μ(c)` for the wrappers. This is what keeps a key's attribute type stable
     * under a refactor: putting a `refine` or a `legacy` around a sort key must not change what the
     * index is built on.
     */
    it('a wrapper stores what it wraps, so a key survives being wrapped', () => {
        const dec: Term = { kind: 'prim', base: 'number' }
        expect(
            member({
                kind: 'refine',
                inner: dec,
                q: { is: () => true, what: 'any' },
            }),
        ).toBe('N')
        expect(
            member({
                kind: 'held',
                inner: dec,
                outer: { kind: 'prim', base: 'string' },
                f: () => '1',
                g: () => 1,
            }),
        ).toBe('N')
    })

    /**
     * A `legacy` reads its stored term as well as its current term, so it stores the member that the two
     * agree on, as a union does. Two members, or a stored term that names none, give `⊤`.
     */
    it('a legacy stores the member that its two terms agree on, and nothing where they do not', () => {
        const dec: Term = { kind: 'prim', base: 'number' }
        const legacyOver = (from: Term): Term => ({
            kind: 'legacy',
            inner: dec,
            from,
            r: () => undefined,
            judged: judgeLegacy,
        })
        expect(member(legacyOver({ kind: 'prim', base: 'number' }))).toBe('N')
        expect(
            member(legacyOver({ kind: 'prim', base: 'string' })),
        ).toBeUndefined()
        expect(member(legacyOver({ kind: 'opaq' }))).toBeUndefined()
    })

    /**
     * The rule `(set)`: a set's member is `setMember` of its element's member. An element of any other
     * member has no stored set, which is the DynamoDB set obligation, and the index says `⊤`.
     */
    it("a set stores the set member of its element's member, and nothing for any other member", () => {
        expect(
            member({ kind: 'set', elem: { kind: 'prim', base: 'string' } }),
        ).toBe('SS')
        expect(
            member({ kind: 'set', elem: { kind: 'prim', base: 'binary' } }),
        ).toBe('BS')
        expect(
            member({ kind: 'set', elem: { kind: 'prim', base: 'boolean' } }),
        ).toBe(undefined)
    })

    it('answers no member where one option stores another member', () => {
        expect(unanimous(['S', 'S', 'N'])).toBeUndefined()
        expect(unanimous(['S', 'S'])).toBe('S')
        expect(unanimous([])).toBeUndefined()
    })

    it('reads a union by the members of its options', () => {
        expect(member(unionOf(string.def, A))).toBe('S')
        expect(member(unionOf(string.def, flag))).toBeUndefined()
    })

    it('a set stores the set member of the member that the target of its element stores', () => {
        expect(member({ kind: 'set', elem: refTo(str) })).toBe('SS')
        expect(member({ kind: 'set', elem: refTo(refTo(str)) })).toBe('SS')
        expect(
            member({ kind: 'set', elem: { kind: 'ref', slot: { name: 'X' } } }),
        ).toBe(undefined)
    })

    it('reads the member of a union through the ref of an option', () => {
        const bound: Term = {
            kind: 'ref',
            slot: { name: 'E', bound: { E: string.def } },
        }
        expect(member(unionOf(bound, A))).toBe('S')
    })
})

describe('the occupancy of a term', () => {
    /**
     * **A thunk carries a term, so both projections read through it.** The model has no thunk: the
     * emitter prints the term that a thunk returns, so the model reads that term on both
     * projections. Only the member is lost.
     *
     * **This answered `⊤` on both sides until it was measured, and `⊤` was the unsound
     * direction rather than the safe one.** The claim was that an over-approximation costs a
     * certificate and never buys a wrong one. It was backwards here: the guard then refused a
     * union when two occupancies *met*, so an unknown occupancy made it decline to refuse.
     * A union of a thunk of `string` and `string` was accepted at the declaration, and a write
     * then reported two options admitting one value — the migration from declaration time to
     * write time that the calculus exists to stop. `lazy` was the only term answering unknown on
     * both projections, which is why it was the only hole.
     *
     * The other half of the old reason was that reading through throws on the recursive entity
     * the thunk exists to allow. It does not: forcing at the declaration is what `object()`
     * already does, and `scope/recursive.spec.ts` declares such an entity and still passes.
     */
    it('a ref answers what its target answers, the member included', () => {
        const recursive = refTo(str)
        expect(occV(recursive)).toEqual(occV(str))
        expect(member(recursive)).toBe(member(str))
    })

    /**
     * `held` writes where its held side does, because the held side restricts every value `f`
     * receives, while its `g` only post-processes a read. `legacy`'s `r` widens exactly the
     * reading and adds no way to write.
     */
    it('an adapter writes where its held side does', () => {
        const at: Term = {
            kind: 'held',
            inner: { kind: 'prim', base: 'number' },
            outer: { kind: 'prim', base: 'string' },
            f: () => '',
            g: () => 0,
        }
        expect(occV(at)).toEqual(['string'])
        // a held side with no codec is the top, so the adapter writes every slot
        expect(occV({ ...at, outer: { kind: 'opaq' } })).toEqual(
            occV({ kind: 'opaq' }),
        )
    })

    it('a legacy occupies the slots of its current term and of its older term, as a union occupies its options', () => {
        const older: Term = {
            kind: 'legacy',
            inner: { kind: 'prim', base: 'number' },
            from: { kind: 'prim', base: 'string' },
            r: () => undefined,
            judged: judgeLegacy,
        }
        expect([...occV(older)].sort()).toEqual(['number', 'string'])
    })

    it('a legacy with an opaque older term occupies every slot, as the opaque term does', () => {
        const older: Term = {
            kind: 'legacy',
            inner: { kind: 'prim', base: 'number' },
            from: { kind: 'opaq' },
            r: () => undefined,
            judged: judgeLegacy,
        }
        expect(new Set(occV(older))).toEqual(new Set(occV({ kind: 'opaq' })))
    })

    /**
     * The rule `(opaque)` is **total**: it holds a number as a `DynamoNumber`, so it writes every slot.
     *
     * **The closed form, and `undefined` would be the wrong answer.** Separation tells apart the two things
     * a `⊤` covers: *unknown*, which is `held`, `custom` and a host `lazy`, and *everything*,
     * which is what `opaque` is by design. An `opaque` answering `undefined` would claim its
     * occupancy cannot be read, about the one term whose occupancy is completely known, and the
     * declaration guard would decline to compare it.
     *
     * **The `'refuse'` policy declares every slot but `number`**, so its write side is as before
     * it was a `held`. Its read side is the canonical term's, `N` included: a wider occupancy is
     * sound, and it refuses the unions a `Pred` complement would separate.
     */
    it('the total opaque answers every slot, never `⊤`', () => {
        expect(occV({ kind: 'opaq' })).toContain('number')
        expect(occV({ kind: 'opaq' })).toContain('numSet')
        expect(occV({ kind: 'opaq' })).toContain('string')
        expect(occV({ kind: 'opaq' })).not.toBe(undefined)
        expect(occV(erase(opaque('refuse')).def)).not.toContain('number')
        expect(occV(erase(opaque('refuse')).def)).toContain('string')
        expect(occV(erase(opaque('lossy')).def)).toContain('number')
    })

    /**
     * A null point is the null term joined by a union, which is what {@link nullable} builds, so
     * the occupancy gains it through the union's own row rather than through a wrapper of its own.
     */
    it('a union carrying the null term holds the null point', () => {
        const maybe: Term = {
            kind: 'union',
            options: [str, { kind: 'prim', base: 'null' }],
        }
        expect(occV(maybe)).toEqual(['string', 'null'])
    })

    /**
     * `decimal` is an adapter over `number`, so every set base is disjoint from every other.
     */
    it('the set bases are disjoint on the write side', () => {
        for (const base of ['string', 'number', 'binary'] as const) {
            const one: Term = { kind: 'set', elem: { kind: 'prim', base } }
            for (const other of ['string', 'number', 'binary'] as const) {
                if (base === other) continue
                const two: Term = {
                    kind: 'set',
                    elem: { kind: 'prim', base: other },
                }
                expect(occV(one)).not.toEqual(occV(two))
            }
        }
    })
})

describe('the tag a variant answers to', () => {
    const literal: Term = { kind: 'prim', base: 'string', v: 'A' }
    const variant = (field: Field) =>
        assignmentOf(['kind'], { fields: { kind: field } })

    /** The rule `(dunion)`: the tag is read off the variant's own required literal. */
    it('a required string literal at the discriminator names the tag', () => {
        expect(variant({ kind: 'field', mark: 'req', def: literal })).toEqual({
            kind: 'A',
        })
    })

    /**
     * A `fill` discriminator would fill an absent tag with a value no tag set vouched for, and
     * (C) would then re-encode a variant no tag selects; an `optional` one would let the tag be
     * absent altogether. Both name no tag, which is what makes the arity premise reachable.
     */
    it('a discriminator that may be absent or stood in for names no tag', () => {
        expect(
            failed(variant({ kind: 'field', mark: 'optional', def: literal })),
        ).toBe(true)
        expect(
            failed(
                variant({ kind: 'field', mark: 'fill', def: literal, v: 'A' }),
            ),
        ).toBe(true)
    })

    /** A tag is a stored string or numeral, so a literal at any other base names none. */
    it('a discriminator that is not a literal at a stored base names no tag', () => {
        expect(failed(variant({ kind: 'field', mark: 'req', def: bool }))).toBe(
            true,
        )
        expect(
            failed(
                variant({
                    kind: 'field',
                    mark: 'req',
                    def: { kind: 'prim', base: 'boolean', v: true },
                }),
            ),
        ).toBe(true)
    })
})

describe('the term `set(...)` writes', () => {
    /**
     * The rule `(set)` is the finite-powerset lift of an element term, so a restriction rides at the
     * element: the set of `refine(decimal, q)` holds that refinement as its element, and the
     * predicate tests the text the caller holds.
     */
    it('a set over a restricted element holds the restriction at the element', () => {
        const positive = refine(
            decimal,
            (value: string): value is string => !value.startsWith('-'),
            { describe: 'non-negative' },
        )
        const term = erase(set(positive)).def
        expect(term).toEqual({ kind: 'set', elem: positive.def })
        // the element writes `N`, so the set writes `NS`
        expect(member(term)).toBe('NS')
    })

    /**
     * …and a set over a *literal* element carries the alternatives as data at the element, which
     * is what makes the disjointness test able to read them.
     */
    it('a set over a literal carries the alternatives, so the declaration can read them', () => {
        const term = erase(set(string('a', 'b'))).def
        expect(term).toEqual({
            kind: 'set',
            elem: {
                kind: 'union',
                options: [
                    { kind: 'prim', base: 'string', v: 'a' },
                    { kind: 'prim', base: 'string', v: 'b' },
                ],
            },
        })
        expect(member(term)).toBe('SS')
    })

    it('a set over a bare base holds the base as its element', () => {
        expect(erase(set(string)).def).toEqual({
            kind: 'set',
            elem: { kind: 'prim', base: 'string' },
        })
    })

    /**
     * The term indexes the value by the base. A decimal literal is the pair that shows why: its
     * value is text and it stores `N`, so neither the member nor the JS type of the value recovers
     * the base.
     */
    it("a literal's value is indexed by the base that stores it", () => {
        expect(erase(string('A')).def).toEqual({
            kind: 'prim',
            base: 'string',
            v: 'A',
        })
        // a decimal literal is that same literal at the numeric base, under the text adapter
        const dec = erase(decimal('1')).def
        expect(dec.kind).toBe('held')
        expect((dec as { inner: Term }).inner).toEqual({
            kind: 'prim',
            base: 'number',
            v: orThrow(DynamoNumber.from('1')),
        })
    })

    /**
     * **Several alternatives are a union of singletons**, which is the rule the model states: a
     * literal carries one value, and a set of them is a certified union whose members are told
     * apart because the values differ. The builder stays a builder because the hand-written union
     * costs the type checker linearly in the alternatives where the call is flat.
     */
    it('builds a union of singleton literals where several values are named', () => {
        const several = erase(decimal('1', '2.5')).def
        expect(several.kind).toBe('held')
        expect((several as { inner: Term }).inner).toEqual({
            kind: 'union',
            options: [
                {
                    kind: 'prim',
                    base: 'number',
                    v: orThrow(DynamoNumber.from('1')),
                },
                {
                    kind: 'prim',
                    base: 'number',
                    v: orThrow(DynamoNumber.from('2.5')),
                },
            ],
        })
    })
})

/**
 * **A reader reads the slot of each `ref` at the call.** A scope binds no slot of a fragment: the
 * scope binds a closed copy. So a read of an open root is not kept. Each test binds the slot by
 * hand after a first call, and the second call answers from the bound term.
 */
describe('a reader during construction reads the term, where a scope binds a name late', () => {
    const open = (): { readonly t: Term; readonly slot: RefSlot } => {
        const slot: RefSlot = { name: 'T' }
        return { t: { kind: 'ref', slot }, slot }
    }

    it('holdsNoValue holds a value at a ref that no scope binds, and holds no value once the name is never', () => {
        const { t, slot } = open()
        expect(holdsNoValue(t)).toBe(false)
        slot.bound = { T: { kind: 'never' } }
        expect(holdsNoValue(t)).toBe(true)
    })

    it('ownsNullOf leaves undetermined a free variable, and reads the point once the name is bound', () => {
        const { t, slot } = open()
        expect(ownsNullOf(t)).toBe(undefined)
        slot.bound = { T: { kind: 'prim', base: 'null' } }
        expect(ownsNullOf(t)).toBe(true)
    })

    it('occV lets a free variable write every slot, and reads the slot once the name is bound', () => {
        const { t, slot } = open()
        expect(occV(t).length).toBeGreaterThan(1)
        slot.bound = { T: str }
        expect(occV(t)).toEqual(['string'])
    })

    it('member reads a bound name as its target, and a free variable answers nothing', () => {
        const { t, slot } = open()
        expect(member(t)).toBe(undefined)
        slot.bound = { T: str }
        expect(member(t)).toBe('S')
    })

    it('a union of one union that sits on a cycle stays a union of that entry, and a union off every cycle is read through', () => {
        const { Cycle } = scope({
            Cycle: union([string, array(ref('Cycle'))]),
        })
        const flat = unionNodeOf([str, { kind: 'prim', base: 'number' }])
        expect(unionNodeOf([flat])).toBe(flat)
        const wrapped = unionNodeOf([Cycle.def])
        expect(wrapped).not.toBe(Cycle.def)
        expect(wrapped.options).toEqual([Cycle.def])
    })

    it('onCycle finds a cycle only once the name is bound, and keeps the answer of a closed term', () => {
        const { t, slot } = open()
        const root: Term = {
            kind: 'object',
            body: { fields: { next: { kind: 'field', mark: 'req', def: t } } },
        }
        expect(onCycle(root)).toBe(false)
        slot.bound = { T: root }
        expect(onCycle(root)).toBe(true)
        expect(onCycle(str)).toBe(false)
    })

    it('unboundRefs finds the slot of a free name, and none once a scope binds it', () => {
        const { t, slot } = open()
        expect([...unboundRefs([t])]).toEqual([slot])
        slot.bound = { T: str }
        expect([...unboundRefs([t])]).toEqual([])
    })

    it('componentsOf finds a cycle only once the name is bound, which is how the scope orders its entries', () => {
        const { t, slot } = open()
        const root: Term = {
            kind: 'object',
            body: { fields: { next: { kind: 'field', mark: 'req', def: t } } },
        }
        expect(componentsOf([root])).toEqual([])
        slot.bound = { T: root }
        expect(componentsOf([root]).length).toBe(1)
    })

    it('widens the read where a ref names no entry, because the entry may hold a legacy', () => {
        expect(widensRead({ kind: 'ref', slot: { name: 'X' } })).toBe(true)
        expect(widensRead(string.def)).toBe(false)
    })

    it('reads a recursive entry as widening, and does not loop', () => {
        const { Node } = scope({
            Node: object({ next: array(ref('Node')) }),
        })
        expect(widensRead(Node.def)).toBe(true)
    })

    it('names each free name in the refusal', () => {
        const refusal = openRefusal(object({ a: ref('X'), b: ref('Y') }).def)
        expect(String(refusal)).toContain("'X', 'Y'")
    })
})

describe('the flat scope of a root', () => {
    const rootOver = (t: Term): Term => ({
        kind: 'object',
        body: { fields: { x: { kind: 'field', mark: 'req', def: t } } },
    })

    /** The readers that run after a scope closes each read one flat scope of the root. */
    it('is built one time for a closed root, so each reader after the scope closes reads one scope', () => {
        const root = rootOver(str)
        expect(flatOf(root)).toBe(flatOf(root))
    })

    /**
     * An open root holds a `ref` that a scope binds later, and the child that the name reaches is
     * an entry once the name is bound. A scope read kept for the open root gives the root no entry
     * for that child.
     */
    it('is read again for an open root, because a scope that binds a name adds the entries of the name', () => {
        const slot: RefSlot = { name: 'T' }
        const root = rootOver({ kind: 'ref', slot })
        const entries = (t: Term): number => {
            const flat = flatOf(t)
            return flat.kind === 'flat' ? flat.bodies.length : -1
        }
        const before = entries(root)
        slot.bound = { T: str }
        expect(entries(root)).toBeGreaterThan(before)
    })
})

describe('two terms of one library adapter are one term', () => {
    const base = heldDef()

    /**
     * The tag of a library adapter that names one pair is its `via` name, so two calls of
     * `decimal('1')` build two pairs of functions and one adapter. The held row of `sameTerm` reads
     * the same test as `sameAdapter`, which the slice and the meet read.
     */
    it('equates two calls of decimal at one literal, and separates two literals', () => {
        expect(sameTerm(termOf(decimal('1')), termOf(decimal('1')))).toBe(true)
        expect(sameTerm(termOf(decimal('1')), termOf(decimal('2')))).toBe(false)
    })

    /**
     * The judge of a `legacy` node is the rule of the declaration, and it carries no meaning. Two
     * codecs over equal terms are one term, whichever closure carries the judge.
     */
    it('equates two identity legacy codecs over equal terms and prints one text, because the judge carries no meaning', () => {
        const x = legacy({ current: string, older: string })
        const y = legacy({ current: string, older: string })
        expect(sameTerm(termOf(x), termOf(y))).toBe(true)
        expect(leanClosedOf(x)).toBe(leanClosedOf(y))
        expect(
            sameTerm(termOf(x), {
                ...termOf(x),
                judged: () => undefined,
            } as Term),
        ).toBe(true)
    })

    it('lets a path reach a name that two variants declare through one adapter', () => {
        const prices = union([
            object({ kind: string('DOG'), price: decimal('1') }),
            object({ kind: string('CAT'), price: decimal('1') }),
        ])
        const located = at(prices, ['price'] as never) as unknown as {
            encode: (value: unknown) => unknown
        }
        expect(located.encode('1')).toEqual({ N: '1' })
    })

    it('reads an adapter with no origin as of no origin', () => {
        const none = { ...base, adapt: undefined }
        expect(sameOrigin(none, none)).toBe(false)
        const origin = (() => undefined) as never
        expect(
            sameOrigin({ ...base, adapt: origin }, { ...base, adapt: origin }),
        ).toBe(true)
    })

    it('equals a ref that nothing binds to itself only', () => {
        const open: Term = { kind: 'ref', slot: { name: 'X' } }
        expect(sameTerm(open, open)).toBe(true)
        expect(sameTerm(open, { kind: 'ref', slot: { name: 'X' } })).toBe(false)
    })

    it('compares the arbitrary and the shrinker of an adapter', () => {
        expect(sameTerm(base, { ...base, arbitrary: () => 'a' })).toBe(false)
        expect(sameTerm(base, { ...base, shrink: () => [] })).toBe(false)
    })

    it('compares the reader of a legacy', () => {
        const one = legacyOf(string.def)
        expect(sameTerm(one, { ...one, r: () => 1 })).toBe(false)
    })

    it('maps the current term and the stored term of a legacy, and lists both as children', () => {
        const one = legacyOf(string.def)
        const never: Term = { kind: 'never' }
        expect(mapChildren(one, () => never)).toMatchObject({
            inner: never,
            from: never,
        })
        expect(childrenOf(one)).toEqual([one.inner, one.from])
    })

    it('maps the inner term of a refine', () => {
        const never: Term = { kind: 'never' }
        const refined: Term = {
            kind: 'refine',
            inner: string.def,
            q: { is: () => true, what: 'any' },
        }
        expect(mapChildren(refined, () => never)).toMatchObject({
            inner: never,
        })
    })

    it('compares the stored term of a legacy', () => {
        const one = legacyOf(string.def)
        expect(sameTerm(one, { ...one, from: string.def })).toBe(false)
    })

    it('compares the mark, the fill value and the open block of an object', () => {
        const fields = (
            mark: 'req' | 'optional' | 'fill',
            v?: unknown,
        ): Term => ({
            kind: 'object',
            body: {
                fields: {
                    a: { kind: 'field', mark, def: string.def, v } as never,
                },
            },
        })
        expect(sameTerm(fields('req'), fields('optional'))).toBe(false)
        expect(sameTerm(fields('fill', 'a'), fields('fill', 'b'))).toBe(false)
        const open = (rest?: Term): Term => ({
            kind: 'object',
            body: { fields: {}, ...(rest === undefined ? {} : { rest }) },
        })
        expect(sameTerm(open(), open(string.def))).toBe(false)
        expect(sameTerm(open(string.def), open(opaque.def))).toBe(false)
    })

    it('compares the predicate of a refine by its name, its arbitrary and its thin search', () => {
        const refined = (extra: object): Refine => ({
            kind: 'refine',
            inner: string.def,
            q: { is: () => true, what: 'x', ...extra } as never,
        })
        const same = refined({})
        const q = same.q
        expect(sameTerm(same, { ...same, q: { ...q, what: 'y' } })).toBe(false)
        expect(
            sameTerm(same, { ...same, q: { ...q, arbitrary: () => 1 } }),
        ).toBe(false)
        expect(
            sameTerm(same, {
                ...same,
                q: { ...q, onThinSearch: () => undefined },
            }),
        ).toBe(false)
        expect(refine).toBeDefined()
    })

    it('compares the spread of a list, and its absence', () => {
        const list = (spread?: Term): Term => ({
            kind: 'list',
            pre: [],
            ...(spread === undefined ? {} : { spread }),
            suf: [],
        })
        expect(sameTerm(list(string.def), list())).toBe(false)
        expect(sameTerm(list(string.def), list(opaque.def))).toBe(false)
        expect(sameTerm(list(string.def), list(string.def))).toBe(true)
    })

    it('compares the count of the fields of an object', () => {
        const fields = (...names: string[]): Term => ({
            kind: 'object',
            body: {
                fields: Object.fromEntries(
                    names.map((name) => [
                        name,
                        { kind: 'field', mark: 'req', def: string.def },
                    ]),
                ),
            },
        })
        expect(sameTerm(fields('a'), fields('a', 'b'))).toBe(false)
        expect(sameTerm(fields('a', 'b'), fields('a'))).toBe(false)
        expect(sameTerm(fields('a', 'b'), fields('a', 'b'))).toBe(true)
    })

    it('compares each option of a union', () => {
        expect(
            sameTerm(unionOf(string.def, A), unionOf(string.def, flag)),
        ).toBe(false)
        expect(sameTerm(unionOf(string.def, A), unionOf(string.def, A))).toBe(
            true,
        )
    })
})

describe('an adapter names one pair of functions where the library ships the pair', () => {
    it('reads each numeric policy of opaque as a policy, and no other name', () => {
        expect(isOpaqueSugar('opaqueLossy')).toBe(true)
        expect(isOpaqueSugar('opaqueRefuse')).toBe(true)
        expect(isOpaqueSugar('float')).toBe(false)
        expect(isOpaqueSugar(undefined)).toBe(false)
    })

    it('names one pair for decimalText, float and each policy, and for no family', () => {
        for (const via of [
            'decimalText',
            'float',
            'opaqueLossy',
            'opaqueRefuse',
        ])
            expect(namesOnePair(via)).toBe(true)
        expect(namesOnePair('native')).toBe(false)
        expect(namesOnePair(undefined)).toBe(false)
    })
})

describe('two fill values are one value where they print as one value', () => {
    it('compares bytes by what they hold', () => {
        expect(fillEquals(new Uint8Array([1, 2]), new Uint8Array([1, 2]))).toBe(
            true,
        )
        expect(fillEquals(new Uint8Array([1, 2]), new Uint8Array([1, 3]))).toBe(
            false,
        )
    })

    it('pairs each member of a set with one member of the other set', () => {
        expect(fillEquals(new Set([[1], [1]]), new Set([[1], [2]]))).toBe(false)
        expect(fillEquals(new Set([[1], [2]]), new Set([[2], [1]]))).toBe(true)
    })
})

describe('a term owns null where the term stores null, and the answer is unknown where an adapter hides it', () => {
    it('answers unknown for a refine over a term that owns null, and false over one that does not', () => {
        const refined = (inner: Term): Refine => ({
            kind: 'refine',
            inner,
            q: { is: () => true, what: 'x' },
        })
        expect(ownsNullOf(refined(opaque.def))).toBeUndefined()
        expect(ownsNullOf(refined(string.def))).toBe(false)
    })

    it('answers unknown for a union with an option of unknown answer', () => {
        expect(
            ownsNullOf(unionOf(string.def, legacyOf(string.def))),
        ).toBeUndefined()
        expect(ownsNullOf(unionOf(string.def, opaque.def))).toBe(true)
    })
})

describe('a clause reads the literals that a field pins', () => {
    it('reads no form through an adapter over an opaque outer term', () => {
        const over = (outer: Term): Held => ({
            ...heldDef(),
            inner: A,
            outer,
        })
        expect(clauseForm(over({ kind: 'opaq' }))).toBeUndefined()
        expect(clauseForm(over(string.def))?.adapter).toBeDefined()
    })

    it('reads no alternatives from options of two bases', () => {
        expect(unionAlternatives([A, flag])).toBeUndefined()
        expect(unionAlternatives([A, literal('string', 'B')])?.ls).toEqual([
            'A',
            'B',
        ])
    })
})

describe('the refusal of a recursion names the adapter first', () => {
    it('refuses neither a term that names itself nowhere nor a guarded cycle', () => {
        expect(recursionRefusal(string.def)).toBeUndefined()
        const { Node } = scope({ Node: object({ next: array(ref('Node')) }) })
        expect(recursionRefusal(Node.def)).toBeUndefined()
    })

    it('reads a wall cycle before an unguarded cycle whatever the order of the cycles', () => {
        const record: Record<string, Term> = {}
        const [close] = closedCopy(record)
        const wall = held(object({ x: ref('W') }), string, {
            encode: (v: string) => v as never,
            decode: (v: never) => v as string,
        } as never)
        record.W = close(wall.def)
        record.U = close(unionOf(string.def, ref('U').def))
        const pair = (first: string, second: string): Term =>
            close(object({ [first]: ref(first), [second]: ref(second) }).def)
        expect(recursionRefusal(pair('W', 'U'))).toBe('wall')
        expect(recursionRefusal(pair('U', 'W'))).toBe('wall')
    })
})

describe('a copy of a term keeps each part that it does not view', () => {
    it('views the open block of an object, and the set of a term', () => {
        const { A: entry } = scope({
            E: string,
            A: object({}, [string, optional(ref('E'))]),
        })
        expect(entry.unsafeDecode({ M: { k: { S: 'x' } } })).toEqual({ k: 'x' })
    })

    it('keeps the outer term of an adapter when the view reads the wire side', () => {
        const outer = object({ a: string })
        const adapter = held(
            string,
            outer as never,
            {
                encode: (v: unknown) => v as string,
                decode: (v: string) => v,
            } as never,
        )
        const def = adapter.def as Held
        const copy = opened(def) as Held
        expect(copy.outer).toBe(def.outer)
        expect(mapChildren(def, (t) => ({ ...t }), 'wire')).toMatchObject({
            outer: def.outer,
        })
    })
})

describe('the former class of a term is the class of its root shape', () => {
    it('reads a container as its own class, a primitive as prim, and any other term as no former', () => {
        const list: Term = { kind: 'list', pre: [], suf: [] }
        const never: Term = { kind: 'never' }
        expect(formerOf(list)).toBe('list')
        expect(formerOf(string.def)).toBe('prim')
        expect(formerOf(never)).toBeUndefined()
    })
})
// a scope that the types refuse to bind by name, so the test reads each bound `ref` through an erased call
const bind = scope as unknown as <K extends string>(
    spec: Record<K, unknown>,
) => Record<K, AnyCodec>

/**
 * **A bound `ref` reads as its target.** A reader that takes a node from a child term calls
 * `nodeOf` first. A `ref` that a scope binds then gives the reader the term that the `ref` names,
 * and the answer equals the answer for the target.
 */
describe('a bound ref reads as its target at each reader of a child term', () => {
    const adapter = {
        encode: (_: 'dog') => 'a' as const,
        decode: (_: 'a') => 'dog' as const,
    }
    const S = bind({
        L: string('a'),
        L2: string('b'),
        U: union([string('a'), string('b')]),
        RL: ref('L'),
        RU: ref('U'),
        H: held(ref('L') as never, string('dog') as never, adapter as never),
    })

    it('literalAlternatives pins the alternative of a literal behind a bound ref', () => {
        expect(literalAlternatives(S.RL.def)).toBeDefined()
        expect(literalAlternatives(S.RL.def)).toEqual(
            literalAlternatives(S.L.def),
        )
    })

    it('optionsOf gives the options of a union behind a bound ref', () => {
        expect(optionsOf(S.RU.def)).toHaveLength(2)
        expect(optionsOf(S.RU.def)).toEqual(optionsOf(S.U.def))
    })

    it('unionAlternatives pins an alternative that is a bound ref to a literal', () => {
        expect(unionAlternatives([S.RL.def, S.L2.def])).toBeDefined()
        expect(unionAlternatives([S.RL.def, S.L2.def])).toEqual(
            unionAlternatives([S.L.def, S.L2.def]),
        )
    })

    it('storedPin reads the term under a held as the target of its inner bound ref', () => {
        expect(kindName(storedPin(S.H.def).under)).toBe('literal')
    })
})
