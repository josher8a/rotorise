/**
 * The multi-key `dunion`: a dissection is a key set and a set of members, and a member carries one
 * tag per key.
 *
 * `discriminatedUnion` builds one at any arity, and a bare key is a key set of one. The term
 * it builds is a `Term.union` of objects; the tag table is the builder's own index, and each test
 * below names one rule that index needs.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import type { Attribute } from '../../attribute'
import type { Decoded, Writes } from '../../codec'
import {
    at,
    boolean,
    CodecError,
    discriminatedUnion,
    extract,
    item,
    narrow,
    object,
    optional,
    string,
} from '../../codec'
import type { ItemPair } from '../../denote'
import { assignmentOf } from '../../denote'
import { failed } from '../../result'
import type { Term, TermNode } from '../../term'

const pet = object({ kind: string('pet'), size: string('small'), toy: string })
const dog = object({ kind: string('pet'), size: string('large'), pen: string })
const food = object({
    kind: string('food'),
    size: string('small'),
    gram: boolean,
})

/** A dissection's term is an ordinary union of its members now; the tag table is the builder's. */
const unionTerm = (codec: { readonly def: Term }) =>
    codec.def as TermNode<'union'>

/** Two discriminators, `kind` and `size`, and three members over their assignments. */
const twoKey = discriminatedUnion(['kind', 'size'], [pet, dog, food])
// the untyped item pair, which is what these tests are about: several of them feed a partial or a
// mistyped entity on purpose, to assert the runtime refusal the tag index gives. The typed
// `UnionItemCodec` reading refuses those at the call, where the rule under test is the run-time one
const pair = item(twoKey) as unknown as ItemPair

describe("a member's assignment is read off the member's own body", () => {
    /**
     * The tag at each key is the one alternative the body's own `req` literal names. The field
     * cannot go — the codec writes the tag out of it — so the index reads its keys off the members
     * rather than carrying them beside the members.
     */
    it('reads one tag per key off the body, and names the key it cannot read', () => {
        const body = unionTerm(twoKey).options[0] as TermNode<'object'>
        expect(assignmentOf(['kind', 'size'], body.body)).toEqual({
            kind: 'pet',
            size: 'small',
        })
        const missing = assignmentOf(['kind', 'colour'], body.body)
        expect(failed(missing)).toBe(true)
        expect(String(missing)).toMatch(/must name 'colour' with a literal/)
    })

    /**
     * `req` only: a `fill` discriminator would fill an absent tag with a default, and the
     * index would key a member on a value no item carries.
     */
    it('refuses a member whose discriminator is not required', () => {
        const optionalTag = {
            kind: 'object',
            body: {
                fields: {
                    kind: {
                        kind: 'field',
                        mark: 'optional',
                        def: { kind: 'literal', base: 'string', ls: ['pet'] },
                    },
                },
            },
        } as unknown as TermNode<'object'>
        const refused = assignmentOf(['kind'], optionalTag.body)
        expect(failed(refused)).toBe(true)
        expect(String(refused)).toMatch(/declares it `optional`/)
    })
})

describe('the members of a dissection form a set', () => {
    /** The index must be a lookup, so one assignment reaches at most one member. */
    it('refuses two members carrying the same assignment', () => {
        const twin = object({
            kind: string('pet'),
            size: string('small'),
            other: string,
        })
        expect(() =>
            // @ts-expect-error the type refuses the pair; this asserts the runtime half too
            discriminatedUnion(['kind', 'size'], [pet, twin]),
        ).toThrow(/two options answer to 'kind' = 'pet' and 'size' = 'small'/)
    })

    /** …and the same rule at one key is the refusal `discriminatedUnion` always gave. */
    it('refuses two members carrying the same tag at one key', () => {
        expect(() =>
            // @ts-expect-error the same refusal at one key, on both levels
            discriminatedUnion(['kind'], [pet, dog]),
        ).toThrow(/two options answer to 'kind' = 'pet'/)
    })
})

describe('selection reads every key', () => {
    it('reaches the member whose whole assignment matches, and no other', () => {
        // the two agree at `kind` and differ at `size`, which is the case one key cannot tell
        // apart: `kind` alone reaches both
        expect(
            pair.encode({ kind: 'pet', size: 'small', toy: 'ball' }),
        ).toEqual({
            kind: { S: 'pet' },
            size: { S: 'small' },
            toy: { S: 'ball' },
        })
        expect(pair.encode({ kind: 'pet', size: 'large', pen: 'p1' })).toEqual({
            kind: { S: 'pet' },
            size: { S: 'large' },
            pen: { S: 'p1' },
        })
    })

    it('decodes back through the same member, where two members share a tag', () => {
        for (const entity of [
            { kind: 'pet', size: 'small', toy: 'ball' },
            { kind: 'pet', size: 'large', pen: 'p1' },
            { kind: 'food', size: 'small', gram: true },
        ]) {
            const written = pair.encode(entity)
            expect(failed(written)).toBe(false)
            expect(pair.decode(written as Record<string, never>)).toEqual(
                entity,
            )
        }
    })

    /** One absent tag chooses nothing: the assignment is incomplete, so no member matches it. */
    it('refuses a value missing one discriminator', () => {
        const written = pair.encode({ kind: 'pet', toy: 'ball' })
        expect(failed(written)).toBe(true)
        expect(String(written)).toMatch(/'size' chooses the variant/)
    })

    /** …and an item missing it on the stored side, which is the reader's own half. */
    it('refuses a stored item missing one discriminator', () => {
        const read = pair.decode({ kind: { S: 'pet' }, toy: { S: 'ball' } })
        expect(failed(read)).toBe(true)
        expect(String(read)).toMatch(/'size' chooses the variant/)
    })

    /**
     * An assignment no member carries names the **key** whose tag no member carries, which is a
     * question each key answers on its own and so needs no order to ask.
     */
    it('names the discriminator whose tag matched nothing', () => {
        const read = pair.decode({
            kind: { S: 'pet' },
            size: { S: 'enormous' },
            toy: { S: 'ball' },
        })
        expect(failed(read)).toBe(true)
        expect(String(read)).toMatch(/'enormous' is not a variant of 'size'/)
    })

    /**
     * Where each tag names some member and no member carries all of them, the combination is what
     * failed. Reading the stored item as the member that matches one key would give a value that
     * the codec cannot write back.
     */
    it('refuses a combination of tags that no member carries, where each tag names a member', () => {
        const read = pair.decode({
            kind: { S: 'food' },
            size: { S: 'large' },
            gram: { BOOL: true },
        })
        expect(failed(read)).toBe(true)
        expect(String(read)).toMatch(
            /no variant carries kind='food', size='large'/,
        )
    })

    /**
     * The combination is a fact about the whole object, so the refusal sits at the object. A path
     * that ends at one key would blame one member of an assignment that no member carries.
     */
    it('refuses a combination of tags at the object, and names no single key, on encode and on decode', () => {
        const read = pair.decode({
            kind: { S: 'food' },
            size: { S: 'large' },
            gram: { BOOL: true },
        })
        expect(failed(read) && read.path).toEqual([])
        const written = pair.encode({ kind: 'food', size: 'large', gram: true })
        expect(failed(written) && written.path).toEqual([])
    })
})

describe('neither the keys nor the members carry an order', () => {
    /**
     * **The rule the term exists to state.** A dissection is a *set* of keys, so declaring the same
     * dissection with `size` written first declares the same term. A shape with a head and a tail
     * made two terms for one dissection, and this is the test it could not pass.
     */
    it('reads the same dissection declared with the keys the other way round', () => {
        const swapped = item(
            discriminatedUnion(['size', 'kind'], [pet, dog, food]),
        ) as unknown as ItemPair
        for (const entity of [
            { kind: 'pet', size: 'small', toy: 'ball' },
            { kind: 'pet', size: 'large', pen: 'p1' },
            { kind: 'food', size: 'small', gram: true },
        ]) {
            expect(swapped.encode(entity)).toEqual(pair.encode(entity))
            const written = pair.encode(entity) as Record<string, never>
            expect(swapped.decode(written)).toEqual(pair.decode(written))
        }
    })

    /** …and a *set* of members, so the order the caller listed them in reaches nothing. */
    it('reads the same dissection with the members declared in another order', () => {
        const reordered = item(
            discriminatedUnion(['kind', 'size'], [food, dog, pet]),
        ) as unknown as ItemPair
        for (const entity of [
            { kind: 'pet', size: 'small', toy: 'ball' },
            { kind: 'pet', size: 'large', pen: 'p1' },
            { kind: 'food', size: 'small', gram: true },
        ]) {
            expect(reordered.encode(entity)).toEqual(pair.encode(entity))
            const written = pair.encode(entity) as Record<string, never>
            expect(reordered.decode(written)).toEqual(pair.decode(written))
        }
    })
})

describe('a member is selected by its assignment', () => {
    /** An object literal, matched key by key: the clause is as unordered as the term's key. */
    it('reaches a member by the assignment it carries', () => {
        const Holder = item(object({ x: twoKey }))
        const chosen = at(
            narrow(
                at(Holder, ['x']),
                object({
                    kind: string('pet'),
                    size: string('large'),
                }),
            ),
            ['pen'],
        )
        const reordered = at(
            narrow(
                at(Holder, ['x']),
                object({
                    size: string('large'),
                    kind: string('pet'),
                }),
            ),
            ['pen'],
        )
        expect(chosen.unsafeEncode('p1')).toEqual({ S: 'p1' })
        expect(reordered.unsafeEncode('p1')).toEqual({ S: 'p1' })
    })

    /** The key set, and no `discriminator`: at several keys there is no single name to give. */
    it('carries the key set', () => {
        expect(item(twoKey).keys).toEqual(['kind', 'size'])
    })

    /** At several keys the codec has no `discriminator`, and the spec is the list of the member specs. */
    it('carries no discriminator at several keys, and the member specs in the order of the options', () => {
        const reading = item(twoKey) as unknown as {
            readonly spec: readonly Record<string, unknown>[]
        }
        expect('discriminator' in reading).toBe(false)
        expect(reading.spec.map((one) => Object.keys(one))).toEqual([
            ['kind', 'size', 'toy'],
            ['kind', 'size', 'pen'],
            ['kind', 'size', 'gram'],
        ])
    })

    /** A tuple of one key is the bare key: the one name stays, because one key has a single name to give. */
    it('gives a tuple of one key the discriminator of the bare key', () => {
        const options = [pet, food] as const
        expect(item(discriminatedUnion(['kind'], options)).discriminator).toBe(
            'kind',
        )
    })
})

/**
 * **Every rule is refused at the declaration, and asked of each member.**
 *
 * A dissection is correct when the members are pairwise distinguishable by a lookup, and that is a
 * property of every member rather than of the collection: an option that names no tag at a key
 * cannot be found there, whatever its neighbours name. `tsc` is the assertion — each directive
 * below has to be used, so a rule that stops firing fails the build as an unused directive.
 */
describe('the type refuses what a lookup could not reach', () => {
    const noSize = object({ kind: string('food'), gram: string })
    const twoTags = object({
        kind: string('a', 'b'),
        size: string('small'),
        z: string,
    })

    it('refuses a member that names no tag at one key', () => {
        expect(() =>
            // @ts-expect-error `noSize` declares no `size`, so no assignment reaches it
            discriminatedUnion(['kind', 'size'], [pet, noSize]),
        ).toThrow(/must name 'size' with a literal/)
    })

    it('refuses a member whose literal admits several values at one key', () => {
        expect(() =>
            // @ts-expect-error arity one: a member answers to one tag at each key
            discriminatedUnion(['kind', 'size'], [pet, twoTags]),
        ).toThrow(/names 2 values at one option/)
    })

    it('refuses an empty member list, which is `never` and not a dissection', () => {
        expect(() =>
            // @ts-expect-error an empty list is a typo, and the bottom has its own name
            discriminatedUnion(['kind'], []),
        ).toThrow(/needs at least one option/)
    })

    it('refuses an empty key set, because every value carries the empty assignment', () => {
        const run = () =>
            // @ts-expect-error a dissection names at least one key
            discriminatedUnion([], [pet, dog])
        expect(run).toThrow(CodecError)
        expect(run).toThrow(/needs at least one discriminator/)
    })

    it('admits a dissection whose members are pairwise distinct', () => {
        expect(() =>
            discriminatedUnion(['kind', 'size'], [pet, dog, food]),
        ).not.toThrow()
    })
})

describe('a whole write names each attribute of the variant, and a patch names only some', () => {
    const reading = item(twoKey) as unknown as {
        readonly encode: (v: unknown) => unknown
        readonly encodePartial: (v: unknown) => unknown
        readonly variants: () => readonly { readonly spec: object }[]
    }

    it('refuses a whole write that lacks an attribute of the variant', () => {
        expect(String(reading.encode({ kind: 'pet', size: 'small' }))).toMatch(
            /'toy' is required/,
        )
    })

    it('accepts a patch that names the tags and no other attribute', () => {
        expect(reading.encodePartial({ kind: 'pet', size: 'small' })).toEqual({
            kind: { S: 'pet' },
            size: { S: 'small' },
        })
    })

    it('lists the variants in the order of the options', () => {
        expect(reading.variants().map((one) => Object.keys(one.spec))).toEqual([
            ['kind', 'size', 'toy'],
            ['kind', 'size', 'pen'],
            ['kind', 'size', 'gram'],
        ])
    })
})

describe('a dissection of two keys keeps what its members declare, in its type', () => {
    const open = discriminatedUnion(
        ['kind', 'size'],
        [
            object({ kind: string('a'), size: string('x') }, [
                string,
                optional(string),
            ]),
            object({ kind: string('b'), size: string('y'), z: string }),
        ],
    )

    /**
     * The pin is the row that the codec writes: one member's attributes or another's. A member that
     * drifts from its row is no row of the dissection, so the pin refuses the drifted union.
     */
    it('pins the row as one member or another, and refuses a row that drifts from a member', () => {
        type Row =
            | {
                  readonly kind: Attribute<'S'>
                  readonly size: Attribute<'S'>
                  readonly [name: string]: Attribute<'S'>
              }
            | {
                  readonly kind: Attribute<'S'>
                  readonly size: Attribute<'S'>
                  readonly z: Attribute<'S'>
              }
        type Drifted =
            | { readonly kind: Attribute<'N'>; readonly size: Attribute<'S'> }
            | {
                  readonly kind: Attribute<'S'>
                  readonly size: Attribute<'S'>
                  readonly z: Attribute<'S'>
              }
        void (open satisfies Writes<Row>)
        // @ts-expect-error the first member writes `kind` at S, and the drifted row writes it at N
        void (open satisfies Writes<Drifted>)
    })

    /**
     * The reading of the dissection as a whole item pins the same row as the union, because the
     * reading holds the specs of the members at every index.
     */
    it('pins the row at the whole-item reading, and refuses a row that drifts from a member', () => {
        type Row =
            | {
                  readonly kind: Attribute<'S'>
                  readonly size: Attribute<'S'>
                  readonly [name: string]: Attribute<'S'>
              }
            | {
                  readonly kind: Attribute<'S'>
                  readonly size: Attribute<'S'>
                  readonly z: Attribute<'S'>
              }
        type Drifted =
            | { readonly kind: Attribute<'N'>; readonly size: Attribute<'S'> }
            | {
                  readonly kind: Attribute<'S'>
                  readonly size: Attribute<'S'>
                  readonly z: Attribute<'S'>
              }
        const whole = item(open)
        void (whole satisfies Writes<Row>)
        // @ts-expect-error the first member writes `kind` at S, and the drifted row writes it at N
        void (whole satisfies Writes<Drifted>)
    })

    /**
     * A slice keeps the members that the clause keeps, each with its rest. The kept member declares
     * `kind` and `size` and holds any other attribute at a string, so the entity says so.
     */
    it('keeps the rest of a member that a slice keeps', () => {
        const kept = extract(open, object({ kind: string('a') }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            { readonly kind: 'a'; readonly size: 'x' } & {
                readonly [name: string]: string
            }
        >()
    })
})
