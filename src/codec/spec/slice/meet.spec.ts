/**
 * The meet of two objects: the founding operation of the lattice over codecs.
 *
 * The run-time meet: its construction, the factors it reads open, and the laws that it keeps. The type
 * of the meet is in `meet-type.spec.ts`.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import { codecOfTerm } from '../../capabilities'
import { opened } from '../../clause'
import type { AnyCodec, Decoded } from '../../codec'
import {
    array,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    fill,
    held,
    item,
    legacy,
    list,
    meet,
    never,
    nullable,
    nullValue,
    number,
    object,
    opaque,
    optional,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    termOf,
    undefinable,
    union,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import { failed, orThrow } from '../../result'
import { mapChildren, openBlock } from '../../term'
import {
    arbitraryOf,
    checkDecodesAreWritable,
    checkRoundTrip,
    rngFrom,
} from '../../testing'
import { meetOrdered } from './meet.testkit'

const Pet = object({ petId: string, name: string })
const Price = object({ price: decimal, gift: optional(boolean) })

/** The definition of a codec, read through `AnyCodec` because a meet at `never` has the type `never`. */
const defOf = (codec: AnyCodec) => codec.def

describe('the meet of two closed objects', () => {
    /**
     * **The law.** The field tables are a disjoint union and the rest policies merge, so the term
     * the meet denotes is the term the merged spec denotes. Asserted against a body written by
     * hand rather than against another `meet`, which would compare the operation with itself.
     */
    it('is the object of the merged spec', () => {
        expect(meet(Pet, Price).def).toEqual(
            object({
                petId: string,
                name: string,
                price: decimal,
                gift: optional(boolean),
            }).def,
        )
    })

    it('merges strict object bodies', () => {
        const leftThenRight = meet(object({ a: string }), object({ b: string }))
        const rightThenLeft = meet(object({ b: string }), object({ a: string }))
        expect(leftThenRight.def).toEqual(object({ a: string, b: string }).def)
        expect(rightThenLeft.def).toEqual(object({ a: string, b: string }).def)
    })

    /** The two directions agree with the merged object, which is what the term equality buys. */
    it('encodes and decodes what the merged object does', () => {
        const merged = object({
            petId: string,
            name: string,
            price: decimal,
            gift: optional(boolean),
        })
        const entity = {
            petId: 'o1',
            name: 'Rex',
            price: '10',
            gift: true,
        } as const
        expect(item(meet(Pet, Price)).unsafeEncode(entity)).toEqual(
            item(merged).unsafeEncode(entity),
        )
        expect(
            item(meet(Pet, Price)).unsafeDecode(
                item(merged).unsafeEncode(entity),
            ),
        ).toEqual(entity)
    })

    it('round-trips over generated values', () => {
        checkRoundTrip(item(meet(Pet, Price)), {
            count: 200,
            seed: 20260914,
        })
    })
})

describe('a meet is taken of one factor or more', () => {
    /**
     * **The meet of one factor is the factor.** The fold takes no step. A meet of no factor has no
     * head, so the constructor refuses. The type refuses the empty tuple, and a list whose length
     * the type does not know reaches the same throw at run time.
     */
    it('gives the factor back for one factor', () => {
        const alone = meet(Pet)
        expectTypeOf(alone).toEqualTypeOf<typeof Pet>()
        expect(alone).toBe(Pet)
        const one: readonly AnyCodec[] = [Pet]
        expect(meet(...one)).toBe(Pet)
    })

    it('is refused at the type for no factor, and throws for a list of unknown length that holds none', () => {
        // @ts-expect-error a meet is taken of one factor or more
        expect(() => meet()).toThrow(/one factor or more/)
        const none: readonly AnyCodec[] = []
        expect(() => meet(...none)).toThrow(/one factor or more/)
    })
})

describe('the meet of two objects at a shared name', () => {
    /**
     * **A shared name holds the meet of its two fields**, as `A & B` reads it: the values that both
     * factors admit at that name. Asserted against an object written by hand.
     */
    it('meets the two fields of a name that both factors declare', () => {
        expect(
            meet(
                object({ a: string('x', 'y'), b: string }),
                object({ a: string('y', 'z'), c: boolean }),
            ).def,
        ).toEqual(object({ a: string('y'), b: string, c: boolean }).def)
        expect(meet(object({ a: string }), object({ a: string })).def).toEqual(
            object({ a: string }).def,
        )
    })

    /** A name that one factor requires is required in the meet, because the meet admits fewer values. */
    it('requires a name that one factor requires and the other leaves optional', () => {
        const expected = object({ a: string }).def
        expect(
            meet(object({ a: string }), object({ a: optional(string) })).def,
        ).toEqual(expected)
        expect(
            meet(object({ a: optional(string) }), object({ a: string })).def,
        ).toEqual(expected)
    })

    /**
     * **`optional` and `undefinable` share the absent row.** `optional` reads `{}` and
     * `{ a: undefined }` as one value, and `undefinable` reads the absent row to `{ a: undefined }`,
     * so the meet keeps the key at `undefined`, as TypeScript reads `{ a?: X } & { a: X | undefined }`.
     */
    it('meets an optional field and an undefinable field of one name at undefinable', () => {
        const expected = object({ a: undefinable(string('y')) }).def
        expect(
            meet(
                object({ a: optional(string('x', 'y')) }),
                object({ a: undefinable(string('y', 'z')) }),
            ).def,
        ).toEqual(expected)
        expect(
            meet(
                object({ a: undefinable(string('y', 'z')) }),
                object({ a: optional(string('x', 'y')) }),
            ).def,
        ).toEqual(expected)
        const both = meet(
            object({ a: optional(string) }),
            object({ a: undefinable(string) }),
        )
        expectTypeOf<Decoded<typeof both>>().toEqualTypeOf<{
            readonly a: string | undefined
        }>()
        const other = meet(
            object({ a: undefinable(string) }),
            object({ a: optional(string) }),
        )
        expectTypeOf<Decoded<typeof other>>().toEqualTypeOf<{
            readonly a: string | undefined
        }>()
        expect(both.decode({ M: {} })).toEqual({ a: undefined })
    })

    /**
     * **A `fill` side shares no absent row with a side that admits absence.** The fill value
     * side decodes the absent row to the fill value, and the other side to no value, so the meet drops
     * the row and the name is required. A required side holds no absent row either.
     */
    it('requires a name that one factor reads through fill', () => {
        const filled = object({
            a: fill(string('x', 'y'), 'x'),
        })
        const expected = object({ a: string('y') }).def
        for (const other of [
            object({ a: optional(string('y', 'z')) }),
            object({ a: undefinable(string('y', 'z')) }),
            object({ a: string('y', 'z') }),
        ]) {
            expect(meet(filled, other).def).toEqual(expected)
            expect(meet(other, filled).def).toEqual(expected)
        }
        const plain = object({
            a: fill(string, 'x'),
        })
        const required = meet(plain, object({ a: optional(string) }))
        expectTypeOf<Decoded<typeof required>>().toEqualTypeOf<{
            readonly a: string
        }>()
        const reversed = meet(object({ a: optional(string) }), plain)
        expectTypeOf<Decoded<typeof reversed>>().toEqualTypeOf<{
            readonly a: string
        }>()
        expect(failed(required.decode({ M: {} }))).toBe(true)
    })

    /**
     * **An open block that narrows a `fill` field makes the field required**: the open key
     * entry is an optional slot at the block, and the absent row has no pair on both sides.
     */
    it('requires a fill name that the open block of the other factor narrows', () => {
        const both: AnyCodec = meet(
            // @ts-expect-error the type refuses an open factor
            object({}, [string, optional(string('x', 'y'))]),
            object({
                a: fill(string, 'x'),
            }),
        )
        expect(failed(both.decode({ M: { a: { S: 'y' } } }))).toBe(false)
        expect(failed(both.decode({ M: { a: { S: 'z' } } }))).toBe(true)
        expect(failed(both.decode({ M: {} }))).toBe(true)
    })

    /**
     * **A meet is below each factor.** The factor `object({ a: fill })` refuses a row with a name that
     * it does not declare, and a name that a factor leaves undeclared is an optional slot at its open
     * block. The fill and that slot share no absent row, so the meet requires the name, as the
     * spelling that declares the open slot does.
     */
    it('refuses a row that a factor refuses, where a fill meets an undeclared name', () => {
        const filled = object({ a: fill(string, 'x') })
        const named = meet(object({ k: string }), filled)
        const declared = meet(
            object({ k: string, a: optional(opaque) }),
            filled,
        )
        const row = { M: { k: { S: '1' } } }
        expect(failed(filled.decode(row))).toBe(true)
        expect(failed(declared.decode(row))).toBe(true)
        expect(failed(named.decode(row))).toBe(true)
        expect(failed(named.decode({ M: { ...row.M, a: { S: 'y' } } }))).toBe(
            false,
        )
        expectTypeOf<Decoded<typeof named>>().toEqualTypeOf<{
            readonly k: string
            readonly a: string
        }>()
        expect(named.def).toEqual(object({ k: string, a: string }).def)
    })

    /**
     * **A fill stays where the meet writes the fill value.** The slice reads a fill as a required
     * slot, so a required slot of the pattern lies above the fill. A pattern that refuses the fill
     * value leaves no pair at the absent row, so the slot is required at the narrower codec. A
     * pattern that admits the fill value keeps the fill.
     */
    it('keeps a fill in the ordered meet only where the met codec writes the fill value', () => {
        const option = object({ petId: fill(string, 'unknown') })
        expect(meetOrdered(option, object({ petId: string('y') })).def).toEqual(
            object({ petId: string('y') }).def,
        )
        expect(
            meetOrdered(option, object({ petId: string('unknown') })).def,
        ).toEqual(object({ petId: fill(string('unknown'), 'unknown') }).def)
    })

    /**
     * **Two fill values share the absent row where they are one value**, and the meet of the two
     * fills is the fill with that fill value over the meet of the two codecs: the absent row decodes
     * to the fill value on both sides, so it decodes to the fill value in the meet. A fill value that is
     * an object is one value at two objects of the same members.
     */
    it('meets two fills of one fill value as that fill value over the meet of the two codecs', () => {
        const both = meet(
            object({
                a: fill(string('x', 'y'), 'x'),
            }),
            object({
                a: fill(string('x', 'z'), 'x'),
            }),
        )
        expectTypeOf<Decoded<typeof both>>().toEqualTypeOf<{
            readonly a: 'x'
        }>()
        expect(both.def).toEqual(
            object({
                a: fill(string('x'), 'x'),
            }).def,
        )
        expect(both.decode({ M: {} })).toEqual({ a: 'x' })
        expect(failed(both.decode({ M: { a: { S: 'y' } } }))).toBe(true)

        const named = (nick: string) =>
            object({
                a: fill(object({ nick: string }), { nick }),
            })
        const objects = meet(named('rex'), named('rex'))
        expect(objects.decode({ M: {} })).toEqual({ a: { nick: 'rex' } })
    })

    /**
     * **The meet of two fills writes the fill value**, because each factor writes it, and the meet of
     * two codecs writes each value that both write. Each current here is wider than the meet.
     */
    it('writes the fill value through a meet that is narrower than each current', () => {
        const both = meet(
            object({
                a: fill(string('x', 'y', 'w'), 'x'),
            }),
            object({
                a: fill(string('x', 'z', 'w'), 'x'),
            }),
        )
        expect(orThrow(both.encode({ a: 'x' }))).toEqual({
            M: { a: { S: 'x' } },
        })
        expect(both.decode({ M: {} })).toEqual({ a: 'x' })
        expect(failed(both.decode({ M: { a: { S: 'y' } } }))).toBe(true)
        expect(failed(both.decode({ M: { a: { S: 'z' } } }))).toBe(true)
    })

    /**
     * Two fill values that are two values share no pair at the absent row, because the two sides
     * decode that row to two values. The meet is total, as the intersection of the two graphs is:
     * the slot is required over the meet of the two codecs, as a fill and `optional` meet.
     */
    it('meets two fills whose fill values differ at a required slot', () => {
        const filledAt = (whenMissing: 'x' | 'y') =>
            object({
                a: fill(string('x', 'y'), whenMissing),
            })
        const met = item(meet(filledAt('x'), filledAt('y')))
        expect(failed(met.decode({}))).toBe(true)
        expect(orThrow(met.decode({ a: { S: 'x' } }))).toEqual({ a: 'x' })
    })

    /**
     * **A fill value that is no `Value` compares by identity.** A `Date`, a `Map` and a class instance
     * are plain objects to `Object.keys` and hold no own key, so a test by keys read two of them as
     * one value. Two fills of two `Date` fill values that hold two instants meet at a required slot. One
     * `Date` object is one value, and the meet keeps the fill.
     */
    it('meets two fills whose Date fill values hold two instants at a required slot', () => {
        const when = held(string, {
            encode: (at: Date) => at.toISOString(),
            decode: (at) => new Date(at),
        })
        const epoch = new Date(0)
        const filledAt = (stand: Date) => object({ a: fill(when, stand) })
        expect(
            failed(
                item(meet(filledAt(epoch), filledAt(new Date(1)))).decode({}),
            ),
        ).toBe(true)
        expect(
            orThrow(item(meet(filledAt(epoch), filledAt(epoch))).decode({})),
        ).toEqual({
            a: epoch,
        })
    })

    /**
     * **An open factor meets on the alignment.** A name that one factor declares meets the open
     * block of the other factor, and the two open blocks meet. The type of `meet` still refuses an
     * open factor, because the type reads no open block.
     */
    it('meets a declared name against the open block of the other factor', () => {
        const both: AnyCodec = meet(
            // @ts-expect-error the type refuses an open factor
            object({ a: string }, [string, optional(string)]),
            object({ b: string }),
        )
        expect(
            failed(
                both.decode({
                    M: { a: { S: 'x' }, b: { S: 'y' }, c: { S: 'z' } },
                }),
            ),
        ).toBe(false)
        expect(
            failed(both.decode({ M: { a: { S: 'x' }, b: { N: '1' } } })),
        ).toBe(true)
        expect(
            failed(
                both.decode({
                    M: { a: { S: 'x' }, b: { S: 'y' }, c: { N: '1' } },
                }),
            ),
        ).toBe(true)
    })

    /**
     * **A required name that the open block of the other factor refuses empties the meet.** The
     * meet held such a name before as the other factor declared it, and the open factor refused the
     * result.
     */
    it('meets at never where a required name meets the open block of the other factor at never', () => {
        const kept: AnyCodec = meet(
            // @ts-expect-error the type refuses an open factor
            object({}, [string, optional(object({ k: string('p') }))]),
            object({ b: string('a') }),
        )
        expect(defOf(kept)).toEqual(never.def)
    })
})

describe('the meet distributes over a union', () => {
    const Kind = union([object({ a: string }), object({ b: boolean })])
    const Tail = object({ n: decimal })

    /**
     * **The distribution law.** A meet over a union of objects is the union of the merges,
     * and nothing is nested: the result is one flat `union`, built through `union` itself so
     * `agrees` runs over the meets rather than over the factors.
     */
    it('is the union of the merges, flat', () => {
        expect(meet(Kind, Tail).def).toEqual(
            union([
                object({ a: string, n: decimal }),
                object({ b: boolean, n: decimal }),
            ]).def,
        )
    })

    /**
     * **The order is the model's `flatMap` order**: outer over the first factor's options, inner
     * over the second. Asserted as a term against a union written out in that order, which is
     * what pins it — a different order is a different term.
     */
    it('takes n·m merges in flatMap order, outer first', () => {
        const Other = union([object({ n: decimal }), object({ m: boolean })])
        expect(meet(Kind, Other).def).toEqual(
            union([
                object({ a: string, n: decimal }),
                object({ a: string, m: boolean }),
                object({ b: boolean, n: decimal }),
                object({ b: boolean, m: boolean }),
            ]).def,
        )
    })

    it('round-trips through whichever merge the names choose', () => {
        const P = meet(Kind, Tail)
        expect(P.unsafeDecode(P.unsafeEncode({ a: 'x', n: '1' }))).toEqual({
            a: 'x',
            n: '1',
        })
        expect(P.unsafeDecode(P.unsafeEncode({ b: true, n: '2' }))).toEqual({
            b: true,
            n: '2',
        })
    })

    /**
     * **(D) is inherited on disjoint names, and it is a theorem rather than a check.**
     *
     * A collision between two merges reduces to a collision inside one factor. Where the names are
     * disjoint across factors, `req(Aᵢ ∪ Cⱼ) ⊆ decl(Aₖ ∪ C_l)` splits into `req(Aᵢ) ⊆ decl(Aₖ)` and
     * `req(Cⱼ) ⊆ decl(C_l)` — and both directions of that are a collision of name intervals at one factor,
     * which that factor's own `union` already refused.
     *
     * So the collision check `meet` hands to {@link union} never fires on valid factors of disjoint
     * names. It is kept because the meets go through `union` rather than around it, which is what
     * makes the claim checkable at all; this test is the claim.
     */
    it('never produces two merges that collide, whatever the factors are', () => {
        const lefts = [
            union([object({ a: string }), object({ b: boolean })]),
            union([
                object({ a: string, p: optional(string) }),
                object({ b: boolean }),
            ]),
            union([object({ a: string }), object({ b: boolean, q: decimal })]),
        ]
        const rights = [
            union([object({ n: decimal }), object({ m: boolean })]),
            union([
                object({ n: decimal, r: optional(string) }),
                object({ m: boolean }),
            ]),
        ]
        for (const left of lefts) {
            for (const right of rights) {
                expect(() => meet(left, right)).not.toThrow()
            }
        }
    })

    /**
     * **A union that wraps a union meets as the flat union does.** A part that is a union takes the
     * distribution, so the nested union meets as the flat union does.
     */
    it('meets a union that wraps a union as the flat union meets', () => {
        const nested = meet(
            union([union([string, number])]),
            union([union([number, boolean])]),
        )
        const flat = meet(union([string, number]), union([number, boolean]))
        expect(defOf(nested)).toEqual(defOf(flat))
        expect(orThrow(nested.encode(7))).toEqual({ N: '7' })
    })

    /**
     * **A union that wraps a union on a cycle meets as that union does.** A union that closes no
     * cycle is spliced where it is built, so only a union on a cycle stays an option that is a union.
     * The shortcut of `meetFactors` tests each side. A side whose one option is a union takes the
     * distribution, whatever the other side is.
     */
    it('meets an object against a union that wraps a union as the flat union meets', () => {
        const { Tree } = scope({
            Tree: union([set(string), object({ m: optional(ref('Tree')) })]),
        })
        const Tagged = object({ k: string('p') })
        const wrapped: AnyCodec = meet(Tagged, union([Tree]))
        const bare: AnyCodec = meet(Tagged, Tree)
        for (const item of [
            { M: { k: { S: 'p' } } },
            { M: { k: { S: 'q' } } },
        ]) {
            expect(failed(wrapped.decode(item))).toBe(failed(bare.decode(item)))
        }
        expect(failed(wrapped.decode({ M: { k: { S: 'p' } } }))).toBe(false)
    })

    it('meets a union that wraps a union against an object as the flat union meets', () => {
        const { Tree } = scope({
            Tree: union([set(string), object({ m: optional(ref('Tree')) })]),
        })
        const Tagged = object({ k: string('p') })
        const wrapped: AnyCodec = meet(union([Tree]), Tagged)
        const bare: AnyCodec = meet(Tree, Tagged)
        for (const item of [
            { M: { k: { S: 'p' } } },
            { M: { k: { S: 'q' } } },
        ]) {
            expect(failed(wrapped.decode(item))).toBe(failed(bare.decode(item)))
        }
        expect(failed(wrapped.decode({ M: { k: { S: 'p' } } }))).toBe(false)
    })
})

describe('a factor that lies below the other is the meet', () => {
    /**
     * **The walk distributes a union only where neither factor lies below the other.** Each option
     * here meets the object at the object itself, read open, and no union holds two overlapping
     * options, so a distribution refused the pair.
     */
    it('meets an object below a union of objects at the object, with no distribution', () => {
        const all = object({ a: string, b: string, c: string })
        const either = union([object({ a: string }), object({ c: string })])
        expect(defOf(meet(all, either))).toEqual(all.def)
        expect(defOf(meet(either, all))).toEqual(all.def)
    })

    /** `never` is the bottom, so it lies below every factor and the meet is `never` itself. */
    it('meets never and any factor at never, in the type and at run time', () => {
        const pets = union([object({ name: string }), object({ age: number })])
        expectTypeOf(meet(never, pets)).toEqualTypeOf(never)
        expectTypeOf(meet(pets, never)).toEqualTypeOf(never)
        expect(defOf(meet(never, pets))).toEqual(never.def)
        expect(defOf(meet(pets, never))).toEqual(never.def)
    })
})

describe('two lists meet on their aligned rows', () => {
    /**
     * **Below the tail, each common length is one fixed row. From the tail up, the ends meet and the
     * spreads meet.** Here the tail starts at two positions, so the one-position row meets alone.
     */
    it('meets a prefix against a suffix at the fixed rows and the tail', () => {
        const both: AnyCodec = meet(
            list(string('a', 'b'), spread(string)),
            list(spread(string), string('b', 'c')),
        )
        const decodes = (...xs: string[]) =>
            !failed(both.decode({ L: xs.map((x) => ({ S: x })) }))
        expect(decodes('b')).toBe(true)
        expect(decodes('a')).toBe(false)
        expect(decodes('a', 'c')).toBe(true)
        expect(decodes('a', 'x', 'c')).toBe(true)
        expect(decodes('c', 'c')).toBe(false)
        expect(decodes('a', 'x')).toBe(false)
    })

    /** A row with a position at `never` holds no value, and a meet with no row is `never`. */
    it('drops a row with a position at never, and meets at never with no row', () => {
        expect(
            defOf(
                meet(
                    list(string('a'), spread(string)),
                    list(string('b'), spread(string)),
                ),
            ),
        ).toEqual(never.def)
    })
})

describe('the variadic meet', () => {
    /**
     * The fold is left. No declaration of the model proves the term of the other nesting equal.
     */
    it('folds left, and both nestings give the same term', () => {
        const a = object({ a: string })
        const b = object({ b: boolean })
        const c = object({ c: decimal })
        expect(meet(a, b, c).def).toEqual(meet(meet(a, b), c).def)
        expect(meet(a, b, c).def).toEqual(meet(a, meet(b, c)).def)
        expect(meet(a, b, c).def).toEqual(
            object({ a: string, b: boolean, c: decimal }).def,
        )
    })
})

describe('the slots that the constructors refuse at never', () => {
    /**
     * **A slot nothing fills makes the term hold no value**, and the constructor refuses it.
     *
     * A slot is a position a value must fill: a fixed element of a tuple, and a `req` or
     * `fill` field. `never` already names the term that holds nothing, so a second spelling
     * for it is a declaration that looks like a schema and refuses every entity.
     */
    it('refuses a slot declared at never, at the constructor that holds it', () => {
        // @ts-expect-error the type refuses it too; this asserts the runtime half
        expect(() => object({ a: string, dead: never })).toThrow(
            /holds no value/,
        )
        // @ts-expect-error a declared position of a list is a slot
        expect(() => list(never, string)).toThrow(/nothing fills it/)
        // …and the spread is NOT one, so it is admitted: a value of exactly the declared length
        // omits every spread position, so this is `list(string)` and that holds a value
        expect(() => list(string, spread(never))).not.toThrow()
    })

    /**
     * **A mark that lets the value be absent makes the name a non-slot**, so the object still
     * holds something and the declaration stands.
     *
     * `optional` and `undefinable` declare a key that can never be present, which is a redundant
     * declaration rather than an impossible one. `nullable(never)` is different and is `null`
     * alone: the field stays `req`, and the one value it holds is the null.
     */
    it('declares a name at never under a mark that admits absence', () => {
        const Opt = item(object({ a: string, gone: optional(never) }))
        expect(Opt.unsafeEncode({ a: 'q' })).toEqual({ a: { S: 'q' } })

        // `undefinable` keeps the key in the entity and lets the value be `undefined`, so over
        // `never` the key is required and `undefined` is the only value it can take
        const Und = item(object({ a: string, gone: undefinable(never) }))
        expect(Und.unsafeEncode({ a: 'q', gone: undefined })).toEqual({
            a: { S: 'q' },
        })

        // `nullable` holds the null and nothing else, and the name stays required
        const Nul = item(object({ a: string, gone: nullable(never) }))
        expect(Nul.unsafeEncode({ a: 'q', gone: null })).toEqual({
            a: { S: 'q' },
            gone: { NULL: true },
        })
        expect(() => Nul.unsafeEncode({ a: 'q' } as never)).toThrow(CodecError)
    })

    /**
     * A name at `never` under a mark that admits absence holds no value, so the generator has
     * nothing to draw for it. `optional` leaves the key out, and `undefinable` keeps the key at
     * `undefined`, which is the one value that the key can take.
     */
    it('generates a name at never as absent under optional, and as undefined under undefinable', () => {
        const Opt = object({ a: string, gone: optional(never) })
        const Und = object({ a: string, gone: undefinable(never) })
        const rng = rngFrom(7)
        for (let i = 0; i < 100; i++) {
            const opt = arbitraryOf(Opt, rng, 4) as Record<string, unknown>
            expect('gone' in opt).toBe(false)
            const und = arbitraryOf(Und, rng, 4) as Record<string, unknown>
            expect('gone' in und).toBe(true)
            expect(und.gone).toBeUndefined()
        }
        checkRoundTrip(item(Opt))
        checkRoundTrip(item(Und))
    })

    /**
     * **`fill` at `never` is refused twice, by two different rules.**
     *
     * The type reaches it through the slot gate: a `fill` name is always written. The runtime
     * never gets that far, because `fill`'s own older rule refuses a fill value that the codec
     * it fills cannot write, and `never` writes nothing.
     */
    it('refuses a fill at never, at the type by the slot and at the runtime by the fill value', () => {
        expect(() =>
            // @ts-expect-error the slot gate refuses it at the type
            object({ a: string, gone: fill(never as never, 'v' as never) }),
        ).toThrow(/The fill value of `fill` must be a value/)
    })

    /** `array` and an open object are not slots: both admit their empty case, and that is a value. */
    it('declares an array of never, which holds the empty list', () => {
        const Empty = array(never)
        expect(Empty.unsafeDecode(Empty.unsafeEncode([]))).toEqual([])
    })

    /**
     * **`never` absorbs.** The meet of a codec with the term that holds no value holds no value, in
     * either position. The result is `never`, and a `never` codec refuses when it is used.
     */
    it('meets at never a factor at never, in either position', () => {
        expect(defOf(meet(never, object({ n: decimal })))).toEqual(never.def)
        expect(defOf(meet(object({ n: decimal }), never))).toEqual(never.def)
    })
})

describe('a meet of lawful factors is lawful', () => {
    // each factor is lawful, and the meet's field tables are a disjoint union, so the meet
    // reads back what it wrote and writes back what it read
    const meets = [
        ['two closed objects', item(meet(Pet, Price))],
        [
            'literals, sets and lists',
            item(
                meet(
                    object({ tag: string('a', 'b'), n: number }),
                    object({ tags: set(string), steps: array(decimal) }),
                ),
            ),
        ],
        [
            'nullable and optional fields',
            item(
                meet(
                    object({ note: nullable(string) }),
                    object({
                        gift: optional(boolean),
                        count: optional(number),
                    }),
                ),
            ),
        ],
        [
            'three factors',
            item(
                meet(
                    object({ a: string }),
                    object({ b: decimal }),
                    object({ c: boolean }),
                ),
            ),
        ],
    ] as const

    for (const [name, codec] of meets) {
        it(`decodes what it encodes, for ${name}`, () => {
            checkRoundTrip(codec as never, {
                count: 60,
                seed: 20260924,
            })
        })
        it(`encodes what it decodes, for ${name}`, () => {
            checkDecodesAreWritable(codec as never, {
                count: 40,
                seed: 20260924,
            })
        })
    }
})

describe('the composition reads each factor open', () => {
    /**
     * **The composition reads both factors open**, as `A & B` reads it. A closed factor holds each
     * undeclared name at `opaque`, so a name that only the other factor declares keeps the slot that
     * the other factor declares. The result closes again where both factors are closed. The type
     * reads two object slots on the union of their names, as the run time does.
     */
    it('keeps an optional name that only the other factor declares, at every depth', () => {
        const met = meet(
            object({ c: string }),
            object({ c: string, v: optional(number) }),
        )
        expect(met.def).toEqual(object({ c: string, v: optional(number) }).def)
        expectTypeOf<Decoded<typeof met>>().toEqualTypeOf<{
            readonly c: string
            readonly v?: number
        }>()
        const nested = meet(
            object({ n: object({ c: string }) }),
            object({ n: object({ c: string, v: optional(number) }) }),
        )
        expect(nested.def).toEqual(
            object({ n: object({ c: string, v: optional(number) }) }).def,
        )
        expectTypeOf<Decoded<typeof nested>>().toEqualTypeOf<{
            readonly n: { readonly c: string; readonly v?: number }
        }>()
    })

    /**
     * **The meet of two recursive factors that differ is recursive.** The walk meets a pair of nodes
     * again below itself, and a `ref` to the meet of the pair closes the cycle. The `ref` names the
     * meet of the two unions, so the option that declares `k` stands below `m` as at the top.
     */
    it('closes the meet of two recursive factors with a ref to the meet', () => {
        const { self: left } = scope({
            self: union([set(string), object({ m: optional(ref('self')) })]),
        })
        const { self: right } = scope({
            self: union([
                object({ k: string('p') }),
                object({ m: optional(ref('self')) }),
            ]),
        })
        const one: AnyCodec = left
        const other: AnyCodec = right
        const both: AnyCodec = meet(one, other)
        expect(failed(both.decode({ M: { k: { S: 'p' } } }))).toBe(false)
        expect(
            failed(both.decode({ M: { m: { M: { k: { S: 'p' } } } } })),
        ).toBe(false)
        expect(failed(both.decode({ M: { m: { M: { m: { M: {} } } } } }))).toBe(
            false,
        )
        expect(
            failed(both.decode({ M: { m: { M: { k: { S: 'q' } } } } })),
        ).toBe(true)
        expect(failed(both.decode({ SS: ['a'] }))).toBe(true)
    })
})

describe('a thunk changes no verdict of the order', () => {
    /** The codec `codec` behind a `ref`: the model reads the term behind the thunk. */
    const thunked = (codec: AnyCodec): AnyCodec =>
        scope({ At: ref('It'), It: codec }).At

    /**
     * **A factor that reads each row as its raw value lies below `opaque`, written plain or behind a
     * `ref`.** A union that lies below is the meet itself. Read at the written node, the thunked `opaque`
     * distributes the union, and the walk builds a second union.
     */
    it('returns the other factor when one factor is opaque behind a ref, and the other reads raw', () => {
        const kind: AnyCodec = union([string, boolean])
        for (const top of [opaque, thunked(opaque)]) {
            expect(meet(kind, top)).toBe(kind)
            expect(meet(top, kind)).toBe(kind)
        }
    })

    /**
     * **A name that the pattern leaves to an `opaque` block is the top of a fill slot at the `value`
     * order, written plain or behind a `ref`.** A pattern has no decode of its own, so the slice
     * reads a fill slot as a required slot. The `meet` reads the `relation` order, where the fill and
     * the open block share no absent row, so the meet refuses the name: see the meet of two objects
     * at a shared name.
     */
    it('reads an opaque block behind a ref as the top of a fill slot in the slice', () => {
        const kind: AnyCodec = union([
            object({
                a: fill(string, 'x'),
            }),
            object({ b: number }),
        ])
        for (const top of [opaque, thunked(opaque)]) {
            const open: AnyCodec = object([string, optional(top)])
            expect(meetOrdered(kind, open)).toBe(kind)
        }
    })
})

describe('two calls of held over one adapter object meet on the pairs that both sides send', () => {
    const same = { encode: (v: 'b') => v, decode: (_: string) => 'b' as const }
    const wide = {
        encode: (_v: 'b' | 'x' | 'y') => 'b' as const,
        decode: (_: string) => 'b' as const,
    }

    it('keeps the common stored literal, and reads and writes it through the adapter', () => {
        const met = meet(
            held(string('a', 'b'), string('b'), same),
            held(string('b', 'c'), string('b'), same),
        )
        expect(met.encode('b')).toEqual({ S: 'b' })
        expect(met.decode({ S: 'b' })).toBe('b')
        expect(failed(met.decode({ S: 'a' }))).toBe(true)
        expect(failed(met.decode({ S: 'c' }))).toBe(true)
    })

    it('writes only the values that both outer parts write, where the adapter sends two values to one literal', () => {
        const met = meet(
            held(string('b'), string('b', 'x'), wide),
            held(string('b'), string('b', 'y'), wide),
        )
        expect(met.encode('b')).toEqual({ S: 'b' })
        expect(failed(met.encode('x' as never))).toBe(true)
        expect(failed(met.encode('y' as never))).toBe(true)
    })

    it('meets at the bottom where the stored parts are apart', () => {
        const toA = {
            encode: (_v: 'b') => 'a' as const,
            decode: (_: string) => 'b' as const,
        }
        const toC = {
            encode: (_v: 'b') => 'c' as const,
            decode: (_: string) => 'b' as const,
        }
        const none = meet(
            held(string('a'), string('b'), toA),
            held(string('c'), string('b'), toC),
        )
        expect(termOf(none)).toEqual({ kind: 'never' })
    })

    it('refuses two calls over one adapter object where the stored parts are two calls of held over two adapter objects, because the meet of the inner parts is then refused', () => {
        const f1 = {
            encode: (v: 'b') => v,
            decode: (_: string) => 'b' as const,
        }
        const f2 = {
            encode: (v: 'b') => v,
            decode: (_: string) => 'b' as const,
        }
        expect(() =>
            meet(
                held(
                    held(string('a', 'b'), string('b'), f1),
                    string('b'),
                    same,
                ),
                held(
                    held(string('b', 'c'), string('b'), f2),
                    string('b'),
                    same,
                ),
            ),
        ).toThrow(/fits neither side/)
    })

    it('refuses two adapter objects of one type, because the run time tells them apart by their functions', () => {
        const one = {
            encode: (v: 'b') => v,
            decode: (_: string) => 'b' as const,
        }
        const two = {
            encode: (v: 'b') => v,
            decode: (_: string) => 'b' as const,
        }
        expect(() =>
            meet(
                held(string('a', 'b'), string('b'), one),
                held(string('b', 'c'), string('b'), two),
            ),
        ).toThrow(/fits neither side/)
    })

    it('refuses two calls over one adapter object where the held side is a refinement on each side, because the meet cannot read which values both predicates admit', () => {
        const notZ = (value: string): value is string => value !== 'z'
        const isB = (value: string): value is string => value === 'b'
        const same = {
            encode: (_: string) => 'b' as const,
            decode: (_: 'a' | 'b' | 'c') => 'b',
        }
        expect(() =>
            meet(
                held(string('a', 'b'), refine(string, notZ), same),
                held(string('b', 'c'), refine(string, isB), same),
            ),
        ).toThrow(/fits neither side/)
    })

    it('refuses two calls over one adapter object where the held side has no codec, because that held side is opaque and names no form', () => {
        const same = {
            encode: (v: 'b') => v,
            decode: (_: string) => 'b' as const,
        }
        expect(() =>
            meet(held(string('a', 'b'), same), held(string('b', 'c'), same)),
        ).toThrow(/fits neither side/)
    })
})

describe('two parts that neither lies below meet by their shape', () => {
    /** Two sets meet at the set of the meet of their elements. */
    it('meets two sets at the set of the common literals', () => {
        const met: AnyCodec = meet(set(string('x', 'y')), set(string('y', 'z')))
        expect(defOf(met)).toEqual({
            kind: 'set',
            elem: { kind: 'prim', base: 'string', v: 'y' },
        })
        expect(failed(met.decode({ SS: ['y'] }))).toBe(false)
        expect(failed(met.decode({ SS: ['x'] }))).toBe(true)
    })

    /** Two sets whose elements are two refinements meet at the set of the meet of the elements. */
    it('meets two sets of refinements at the set of the refinement of the meet', () => {
        const long = (s: string): s is string => s.length > 1
        const short = (s: string): s is string => s.length < 5
        const met: AnyCodec = meet(
            set(refine(string, long)),
            set(refine(string, short)),
        )
        expect(defOf(met).kind).toBe('set')
        expect(failed(met.decode({ SS: ['abc'] }))).toBe(false)
    })

    /** A list with no spread fixes the length, so the meet with a spreading list is the fixed row met by position. */
    it('meets a list of fixed length against a list with a spread at the fixed row', () => {
        const met: AnyCodec = meet(
            list(string, string),
            list(string, spread(string('a'))),
        )
        expect(defOf(met)).toEqual(list(string, string('a')).def)
    })

    it('meets a list with a spread against a list of fixed length at the fixed row, in either order', () => {
        const met: AnyCodec = meet(
            list(string, spread(string('a'))),
            list(string, string),
        )
        expect(defOf(met)).toEqual(list(string, string('a')).def)
    })

    /** Two literal sets that neither lies below the other meet at the union of the literals that both hold. */
    it('meets two literal sets that share two literals at the set of those two', () => {
        const met: AnyCodec = meet(string('a', 'b', 'c'), string('b', 'c', 'd'))
        expect(failed(met.decode({ S: 'b' }))).toBe(false)
        expect(failed(met.decode({ S: 'c' }))).toBe(false)
        expect(failed(met.decode({ S: 'a' }))).toBe(true)
        expect(failed(met.decode({ S: 'd' }))).toBe(true)
        expect(defOf(met).kind).toBe('union')
    })

    it('meets two lists of different fixed lengths at never', () => {
        expect(defOf(meet(list(string, string), list(string)))).toEqual(
            never.def,
        )
    })

    it('meets two lists that spread at one list that spreads over the meet of the spreads', () => {
        const met: AnyCodec = meet(
            list(string('a'), spread(string('a', 'b'))),
            list(string, string('b'), spread(string)),
        )
        const decodes = (...xs: string[]) =>
            !failed(met.decode({ L: xs.map((x) => ({ S: x })) }))
        expect(decodes('a', 'b')).toBe(true)
        expect(decodes('a', 'b', 'a')).toBe(true)
        expect(decodes('a', 'b', 'c')).toBe(false)
        expect(decodes('a')).toBe(false)
    })

    /** The meet of two calls of `held` over one adapter keeps the common literal at each side, and no union of one option. */
    it('meets two calls of held over one adapter at a held part over the common literal', () => {
        const same = {
            encode: (v: 'b') => v,
            decode: (_: string) => 'b' as const,
        }
        const met: AnyCodec = meet(
            held(string('a', 'b'), string('b'), same),
            held(string('b', 'c'), string('b'), same),
        )
        expect(defOf(met)).toMatchObject({
            kind: 'held',
            inner: { kind: 'prim', v: 'b' },
            outer: { kind: 'prim', v: 'b' },
        })
    })

    /** A list and a set share no value, so the meet is the term `never`, whichever side is the list. */
    it('meets a list and a set at the term never, in either order', () => {
        expect(defOf(meet(list(string, string), set(string)))).toEqual(
            never.def,
        )
        expect(defOf(meet(set(string), list(string, string)))).toEqual(
            never.def,
        )
    })

    /** A fixed row with a position at `never` holds no value, so two fixed lists that part at one position meet at `never`. */
    it('meets two fixed lists that part at one position at the term never', () => {
        expect(
            defOf(meet(list(string('a'), string), list(string('b'), string))),
        ).toEqual(never.def)
    })

    it('refuses a held part against a plain part that it lies not below', () => {
        const same = {
            encode: (v: 'b') => v,
            decode: (_: string) => 'b' as const,
        }
        expect(() =>
            // @ts-expect-error the type refuses it too; this asserts the runtime half
            meet(held(string('a', 'b'), string('b'), same), string('b')),
        ).toThrow(/fits neither side/)
        expect(() =>
            // @ts-expect-error the type refuses it too; this asserts the runtime half
            meet(string('b'), held(string('a', 'b'), string('b'), same)),
        ).toThrow(/fits neither side/)
    })
})

describe('the meet reads the unit and the bottom before it reads a factor, and a union by its key set', () => {
    /** The bottom absorbs the meet before the other factor is read, so a free name beside it is no refusal. */
    it('meets the bottom and a free name at the bottom', () => {
        expect(defOf(meet(never, ref('Pet')))).toEqual(never.def)
        expect(defOf(meet(ref('Pet'), never))).toEqual(never.def)
    })

    /** The identity holds only the raw values of the other factor, and no reader knows the codec of a free name. */
    it('refuses a free name beside opaque, because the meet cannot read whether the name reads raw', () => {
        expect(() => meet(opaque, ref('Pet'))).toThrow(CodecError)
        expect(() => meet(ref('Pet'), opaque)).toThrow(CodecError)
        expect(() => meet(list(ref('Pet')), opaque)).toThrow(CodecError)
    })

    /** The open block gives the other factor back unread, so a free name that one object declares is no refusal. */
    it('keeps a free name that the other object does not declare', () => {
        const free = object({ k: ref('Pet') })
        for (const met of [
            meet(free, object({ j: string })),
            meet(object({ j: string }), free),
        ])
            expect(defOf(met).kind).toBe('object')
    })

    /** Two dissections that give one result for each pair of options meet at a dissection on the key set that they share. */
    it('keeps the key set where each option of a dissection meets at most one option of the other', () => {
        const left = discriminatedUnion('kind', [
            object({ kind: string('a'), x: string }),
            object({ kind: string('b'), y: boolean }),
        ])
        const right = discriminatedUnion('kind', [
            object({ kind: string('a') }),
            object({ kind: string('b'), z: optional(string) }),
        ])
        expect(termOf(meet(left, right))).toMatchObject({
            kind: 'union',
            keys: ['kind'],
        })
    })

    /** A pair of options that meets twice at one position is no pair of one result, so a pair met in two positions is met twice. */
    it('meets one pair of codecs at each position that holds the pair, and shares no result between positions', () => {
        const x = string('x', 'y')
        const y = string('y', 'z')
        expect(
            defOf(meet(object({ a: x, b: x }), object({ a: y, b: y }))),
        ).toEqual(object({ a: string('y'), b: string('y') }).def)
    })
})

describe('an optional name that meets at never', () => {
    /** A name that meets at never under `optional` holds only the absent row, so the meet drops a name that one side alone declares, where no open block of the meet remains. */
    it('drops a name that one side declares, where the open blocks meet at never', () => {
        const left = object({ k: optional(string('a')) }, [
            string,
            optional(string('x')),
        ])
        const right = object({}, [string, optional(string('y'))])
        // @ts-expect-error the type refuses an open factor
        expect(defOf(meet(left, right))).toEqual(object({}).def)
    })

    /** A name that both sides declare stays, as an optional name at never. */
    it('keeps a name that both sides declare, at never under optional', () => {
        const met = defOf(
            meet(
                object({ k: optional(string('a')) }),
                object({ k: optional(string('b')) }),
            ),
        )
        expect(met).toMatchObject({
            kind: 'object',
            body: {
                fields: {
                    k: {
                        kind: 'field',
                        mark: 'optional',
                        def: { kind: 'never' },
                    },
                },
            },
        })
    })

    /** Where an open block of the meet remains, the name stays. */
    it('keeps a name that one side declares, where an open block of the meet remains', () => {
        const met = defOf(
            meet(
                // @ts-expect-error the type refuses an open factor
                object({ k: optional(string('a')) }),
                object({}, [string, optional(string('y'))]),
            ),
        )
        expect(met).toMatchObject({
            kind: 'object',
            body: {
                fields: {
                    k: {
                        kind: 'field',
                        mark: 'optional',
                        def: { kind: 'never' },
                    },
                },
                rest: { kind: 'prim', v: 'y' },
            },
        })
    })
})

describe('a cell of the distribution that is a union', () => {
    /**
     * The meet of two lists with a spread is a union of rows. A union has no union among its
     * options, so the union of the meets holds the rows beside the other cell, and the result is one
     * flat join.
     */
    it('is spliced into the union of the meets, so the result holds no union among its options', () => {
        const fixed = object({ k: string('a') })
        const wide = object({ k: string('a'), z: string })
        const met = meet(
            union([list(string('a'), string, spread(string)), fixed]),
            union([list(spread(string), string('b')), wide]),
        )
        const t = termOf(met as AnyCodec)
        expect(t.kind).toBe('union')
        if (t.kind !== 'union') return
        expect(t.options.map((one) => one.kind)).toEqual([
            'list',
            'list',
            'object',
        ])
    })
})
// a scope that the types refuse to bind by name, so the test reads each bound `ref` through an erased call
const bind = scope as unknown as <K extends string>(
    spec: Record<K, unknown>,
) => Record<K, AnyCodec>

describe('a bound ref reads as its target at the meet of two held codecs', () => {
    it('two held codecs whose inner is a bound ref to one held meet as a held', () => {
        const toCat = {
            encode: (_: 'cat') => 'dog' as const,
            decode: (_: 'dog') => 'cat' as const,
        }
        const toDog = {
            encode: (_: 'dog') => 'a' as const,
            decode: (_: 'a') => 'dog' as const,
        }
        const S = bind({
            Inner: held(string('a'), string('dog'), toDog),
            Left: held(
                ref('Inner') as never,
                string('cat') as never,
                toCat as never,
            ),
            Right: held(
                ref('Inner') as never,
                string('cat') as never,
                toCat as never,
            ),
        })
        const met = meet(S.Left as never, S.Right as never) as AnyCodec
        expect(termOf(met).kind).toBe('held')
    })
})

describe('a factor of a product that holds no common value', () => {
    const inner = optional(object({ a: optional(string) }))
    /**
     * A part that the meet refuses: the current form writes the text of `a` to a number, and the
     * other side writes it to a string, so a common read of `a` holds a value that no common pair writes.
     */
    const stored = () =>
        legacy({
            current: object({ a: undefinable(decimal) }),
            older: object({ a: string }),
        })
    const meetAt = (a: AnyCodec, b: AnyCodec): AnyCodec =>
        (meet as (a: AnyCodec, b: AnyCodec) => AnyCodec)(a, b)
    /** The meet is `never` at both orders of the factors. */
    const expectNever = (a: AnyCodec, b: AnyCodec) => {
        expect(defOf(meetAt(a, b))).toEqual(defOf(never))
        expect(defOf(meetAt(b, a))).toEqual(defOf(never))
    }

    /**
     * Two objects hold one map under two orders of the names. The `v` of the left side is required
     * and meets the open block of the right side at no common value, and the `b` of the right side
     * is a `legacy` part that the meet refuses. The meet is `never` at each order of the names and
     * each order of the two factors, and no order reaches the refusal first. The same holds where
     * the open blocks refuse.
     */
    it('meets two objects at never where one required name holds no common value, whatever name the walk reaches first', () => {
        // the part refuses alone, so the answer `never` below comes from the empty factor
        expect(() =>
            meetAt(object({ b: inner }), object({ b: stored() })),
        ).toThrow(CodecError)
        const vFirst: AnyCodec = object({ v: dynamoNumber, b: inner })
        const bFirst: AnyCodec = object({ b: inner, v: dynamoNumber })
        const right: AnyCodec = object({ b: stored() }, [
            string,
            optional(string),
        ])
        expectNever(vFirst, right)
        expectNever(bFirst, right)
        const blockOf = (part: AnyCodec) => optional(object({ b: part }))
        expectNever(
            object({ v: dynamoNumber }, [
                string,
                blockOf(object({ a: optional(string) })),
            ]),
            object({}, [string, blockOf(stored())]),
        )
    })

    /**
     * The row of two fixed lists holds no value where one position meets at `never`. The position
     * that refuses lies before or after that position, and the row drops at each order.
     */
    it('meets two lists at never where one position of the row holds no common value, whatever position refuses', () => {
        const x0 = object({ a: optional(string) })
        expectNever(list(x0, dynamoNumber), list(stored(), string))
        expectNever(list(dynamoNumber, x0), list(string, stored()))
    })

    /**
     * Three factors hold no common value where one pair of them holds none, and the refusal of
     * another pair decides nothing. The meet of the three is the intersection of the three, so each
     * order of the factors gives one answer, also where the first factor refuses against each other
     * factor and the other two meet at `never`.
     */
    it('meets three factors at never where one pair of them holds no common value, whatever order the factors come in', () => {
        const meetAll = (...factors: AnyCodec[]): AnyCodec =>
            (meet as (...factors: AnyCodec[]) => AnyCodec)(...factors)
        const orders = (factors: AnyCodec[]): AnyCodec[][] =>
            factors.length < 2
                ? [factors]
                : factors.flatMap((one, at) =>
                      orders([
                          ...factors.slice(0, at),
                          ...factors.slice(at + 1),
                      ]).map((rest) => [one, ...rest]),
                  )
        const cases: AnyCodec[][] = [
            [
                object({ b: stored() }),
                object({ b: inner }),
                object({ b: string('x') }),
            ],
            [
                object({ b: stored() }),
                object({ v: dynamoNumber, b: inner }),
                object({ b: inner }, [string, optional(string)]),
            ],
        ]
        for (const factors of cases)
            for (const order of orders(factors))
                expect(defOf(meetAll(...order))).toEqual(defOf(never))
    })
})

describe('the meet of an older reading reads each pair that both sides read, and writes each pair that both write', () => {
    /** The type refuses a meet of an older reading that fits neither side, so these calls read through `AnyCodec`. */
    const meetAt = (a: AnyCodec, b: AnyCodec): AnyCodec =>
        (meet as (a: AnyCodec, b: AnyCodec) => AnyCodec)(a, b)
    const older = (current: AnyCodec, from: AnyCodec): AnyCodec =>
        (legacy as (o: { current: AnyCodec; older: AnyCodec }) => AnyCodec)({
            current,
            older: from,
        })
    const refuses = (f: () => AnyCodec) => {
        try {
            f()
            return false
        } catch (error) {
            if (error instanceof CodecError) return true
            throw error
        }
    }

    it('meets two older readings whose current forms write a common value to one attribute at the older reading of the meets of their forms', () => {
        const left = older(string('1', 'x'), decimal)
        const right = older(string('1', 'y'), decimal)
        for (const [a, b] of [
            [left, right],
            [right, left],
        ] as const) {
            const met = meetAt(a, b)
            expect(defOf(met)).toEqual(defOf(older(string('1'), decimal)))
            expect(met.decode({ N: '1' })).toBe('1')
            expect(failed(met.decode({ S: 'x' }))).toBe(true)
        }
    })

    it('meets an older reading and a term that reaches no older reading at the meet of the current form', () => {
        const aged = older(string('1', 'x'), decimal)
        expect(defOf(meetAt(aged, string))).toEqual(defOf(string('1', 'x')))
        expect(defOf(meetAt(string, aged))).toEqual(defOf(string('1', 'x')))
    })

    it('refuses where both sides read a stored value that they write to two attributes', () => {
        // both decode `N 1` to "1", and `decimal` writes "1" to a number where the older reading writes a string
        const aged = older(string, decimal)
        expect(refuses(() => meetAt(decimal, aged))).toBe(true)
        expect(refuses(() => meetAt(aged, decimal))).toBe(true)
    })

    it('reads each pair that both sides read, or refuses, where a side holds an older reading below its node', () => {
        // the older pair `a: N 1` is in both sides, and an object of the meets of the current forms misses it
        const left = older(object({ a: string }), object({ a: decimal }))
        const nested = object({ a: older(string, decimal) })
        for (const right of [nested, older(nested, never)])
            for (const [a, b] of [
                [left, right],
                [right, left],
            ] as const) {
                let met: AnyCodec | undefined
                try {
                    met = meetAt(a, b)
                } catch (error) {
                    if (!(error instanceof CodecError)) throw error
                }
                if (met !== undefined)
                    expect(met.decode({ M: { a: { N: '1' } } })).toEqual({
                        a: '1',
                    })
            }
    })

    /** The two orders of the factors. A meet reads one set of rows in both. */
    const bothOrders = (a: AnyCodec, b: AnyCodec) =>
        [meetAt(a, b), meetAt(b, a)].map((met) =>
            codecOfTerm<unknown, AttributeValue>(termOf(met)),
        )
    const S = (text: string) => ({ S: text })
    const N = (text: string) => ({ N: text })
    const M = (fields: Record<string, AttributeValue>) => ({ M: fields })

    it('meets an older reading of two equal forms as the form, where the other side declares fewer names', () => {
        const form = () => object({ v: string, a: string('1', 'x') })
        const other = object({ a: string('1', 'y') })
        expect(defOf(meetAt(older(form(), form()), other))).toEqual(
            defOf(meetAt(form(), other)),
        )
        expect(defOf(meetAt(other, older(form(), form())))).toEqual(
            defOf(meetAt(other, form())),
        )
    })

    it('reads the older form of a name that the other side does not declare', () => {
        const a = string('1', 'x')
        const aged = older(object({ n: string, a }), object({ n: decimal, a }))
        for (const met of bothOrders(aged, object({ a: string('1', 'y') }))) {
            const value = { n: '1', a: '1' }
            expect(met.decode(M({ n: N('1'), a: S('1') }))).toEqual(value)
            expect(met.encode(value)).toEqual(M({ n: S('1'), a: S('1') }))
            expect(failed(met.decode(M({ n: N('1'), a: S('x') })))).toBe(true)
        }
    })

    it('reads the older form of a name that one option of the current form declares and the option that holds the older form does not', () => {
        const aged = older(string, decimal)
        const one = string('1')
        const left = older(
            union([
                object({ x: one, y: decimal('1'), n: one }),
                object({ y: aged } as never),
            ]),
            object({ x: aged, y: one } as never),
        )
        for (const met of bothOrders(left, object({ n: one }))) {
            const row = M({ x: S('1'), y: S('1'), n: S('1') })
            expect(met.decode(row)).toEqual({ x: '1', y: '1', n: '1' })
        }
    })

    it('reads the absent row that an older form and the other side both fill, and requires the name where the other side does not fill', () => {
        const left = older(
            object({ a: string('1', 'x') }),
            object({ a: fill(string('1', 'x'), '1') }),
        )
        const filled = object({ a: fill(string('1', 'y'), '1') })
        for (const met of bothOrders(left, filled)) {
            expect(met.decode(M({}))).toEqual({ a: '1' })
            expect(met.encode({ a: '1' })).toEqual(M({ a: S('1') }))
            expect(failed(met.decode(M({ a: S('x') })))).toBe(true)
        }
        const required = object({ a: string('1', 'y') })
        for (const met of bothOrders(left, required))
            expect(defOf(met)).toEqual(defOf(object({ a: string('1') })))
    })

    it('reads no row that a side refuses, where one option of a current form fills a name and another option requires it', () => {
        const x = string('1', '2')
        const y = string('1')
        const left = older(
            union([
                object({ x: string('1'), y: fill(y, '1') }),
                object({ x: string('2'), y }),
            ]),
            object({ x: nullable(never) }),
        )
        const right = older(object({ x, y }), object({ x, y: fill(y, '1') }))
        for (const met of bothOrders(left, right)) {
            expect(met.decode(M({ x: S('1') }))).toEqual({ x: '1', y: '1' })
            // the left side reads `x: 2` only beside `y`
            expect(failed(left.decode(M({ x: S('2') })))).toBe(true)
            expect(failed(met.decode(M({ x: S('2') })))).toBe(true)
        }
    })

    it('reads each pair of read forms of a chain of older readings, and the two tiers give one answer', () => {
        const chain = older(older(string('1', 'x'), decimal), boolean)
        const other = older(older(string('1', 'y'), boolean), decimal)
        for (const met of bothOrders(chain, other)) {
            // the shadow of the suite compares the compiled read of an item with the interpreter
            const row = item(object({ k: met }))
            expect(row.encode({ k: '1' })).toEqual({ k: S('1') })
            expect(row.decode({ k: S('1') })).toEqual({ k: '1' })
            expect(row.decode({ k: N('1') })).toEqual({ k: '1' })
            for (const k of [S('x'), S('y'), N('2'), { BOOL: true }])
                expect(failed(row.decode({ k }))).toBe(true)
        }
    })

    it('asks for one attribute only at a value that an older form can read', () => {
        // the two current forms write `{ k: 'a', p: '1' }` to two attributes
        const current = object({ k: string('a', 'b'), p: string('1', 'q') })
        const other = union([
            object({
                k: string('a'),
                p: union([string('q'), decimal('1')]),
            }),
            object({ k: string('b'), p: string('1', 'q') }),
        ])
        const apart = older(
            current,
            object({ k: string('b'), p: decimal('1') }),
        )
        for (const met of bothOrders(apart, other)) {
            const row = M({ k: S('b'), p: N('1') })
            expect(met.decode(M({ k: S('a'), p: S('q') }))).toEqual({
                k: 'a',
                p: 'q',
            })
            expect(failed(met.decode(M({ k: S('a'), p: S('1') })))).toBe(true)
            // the other side reads no number at `k: 'b'`
            expect(failed(met.decode(row))).toBe(true)
        }
        const shared = older(
            current,
            object({ k: string('a'), p: decimal('1') }),
        )
        expect(refuses(() => meetAt(shared, other))).toBe(true)
        expect(refuses(() => meetAt(other, shared))).toBe(true)
    })

    it('meets a caller adapter of an older form that the current form of the other side writes apart from', () => {
        const same = { encode: (v: string) => v, decode: (v: string) => v }
        const p = held(decimal, opaque, same as never) as unknown as AnyCodec
        const a = string('1', 'x')
        const left = older(object({ p: string, a }), object({ p, a } as never))
        const right = object({
            p: union([string, number]),
            a: fill(string('1', 'y'), '1'),
        })
        for (const met of bothOrders(left, right)) {
            const row = M({ p: S('z'), a: S('1') })
            expect(met.decode(row)).toEqual({ p: 'z', a: '1' })
            expect(met.encode({ p: 'z', a: '1' })).toEqual(row)
        }
    })

    it('meets a refinement and an object that declares fewer names', () => {
        const form = object({ v: string, a: string('1', 'x') })
        const other = object({ a: string('1', 'y') })
        const fine = refine(
            form,
            (value): value is Decoded<typeof form> => value.v.length > 0,
        )
        for (const met of bothOrders(fine, other)) {
            const row = M({ v: S('z'), a: S('1') })
            expect(met.decode(row)).toEqual({ v: 'z', a: '1' })
            expect(failed(met.decode(M({ v: S('z'), a: S('x') })))).toBe(true)
        }
    })

    describe('a refinement of an object that declares fewer names', () => {
        const wide = object({ v: string, a: string('1', 'x') })
        const narrow = object({ a: string('1', 'y') })
        const other = object({ a: string('z') })
        const all = (c: AnyCodec): AnyCodec =>
            codecOfTerm({
                kind: 'refine',
                inner: termOf(c),
                q: { is: () => true, what: 'any value' },
            })
        const row = (a: string) => M({ v: S('q'), a: S(a) })
        const cases: [
            string,
            (refined: (c: AnyCodec) => AnyCodec) => [AnyCodec, AnyCodec],
            (at: AttributeValue) => AttributeValue,
        ][] = [
            ['at the root', (r) => [wide, r(narrow)], (at) => at],
            ['at both sides', (r) => [r(wide), r(narrow)], (at) => at],
            [
                'below a field',
                (r) => [object({ f: wide }), object({ f: r(narrow) } as never)],
                (at) => M({ f: at }),
            ],
            [
                'below a list',
                (r) => [list(wide), list(r(narrow))],
                (at) => ({ L: [at] }),
            ],
            [
                'over a union',
                (r) => [wide, r(union([narrow, other]))],
                (at) => at,
            ],
            [
                'over an older reading',
                (r) => [wide, r(older(narrow, other))],
                (at) => at,
            ],
        ]

        it.each(cases)(
            'that refuses no value reads and writes as the meet of its inner term: %s',
            (_name, pair, place) => {
                const plain = bothOrders(...pair((c) => c))
                const refined = bothOrders(...pair(all))
                for (const [at, met] of refined.entries()) {
                    const value = met.decode(place(row('1')))
                    expect(failed(value)).toBe(false)
                    expect(value).toEqual(plain[at]?.decode(place(row('1'))))
                    expect(met.encode(value)).toEqual(place(row('1')))
                    // one side alone reads each of these rows
                    for (const a of ['x', 'y'])
                        expect(failed(met.decode(place(row(a))))).toBe(true)
                }
            },
        )

        it('reads the value of the meet, so a predicate that counts the names counts the names of both sides', () => {
            const names = (count: number): AnyCodec =>
                refine(
                    narrow,
                    (value): value is typeof value =>
                        Object.keys(value).length === count,
                )
            for (const met of bothOrders(wide, names(2)))
                expect(met.decode(row('1'))).toEqual({ v: 'q', a: '1' })
            // the predicate holds at each value of its own inner term, and refuses each value of the meet
            for (const met of bothOrders(wide, names(1))) {
                expect(failed(met.decode(row('1')))).toBe(true)
                expect(failed(met.encode({ v: 'q', a: '1' }))).toBe(true)
            }
        })
    })
})

describe('a held in a meet holds an undeclared name at both sides, where the row is a map', () => {
    const meetAt = (a: AnyCodec, b: AnyCodec): AnyCodec =>
        (meet as (a: AnyCodec, b: AnyCodec) => AnyCodec)(a, b)
    const same = <V>() => ({ encode: (v: V) => v, decode: (v: V) => v })
    const c = object({ c: string })
    const h = held(c, c, same<Decoded<typeof c>>())
    const m = object({ m: string })
    const cases: [string, (one: AnyCodec) => AnyCodec, AnyCodec][] = [
        ['a name of the other side', (x) => x, m],
        ['a shared name', (x) => x, object({ c: string, m: string })],
        ['an optional name', (x) => x, object({ m: optional(string) })],
        ['below a field', (x) => object({ f: x } as never), object({ f: m })],
        ['below a list', (x) => list(x), list(m)],
        ['in a union', (x) => union([x, object({ z: string('9') })]), m],
        [
            'in the current form of an older reading',
            (x) =>
                (
                    legacy as (o: {
                        current: AnyCodec
                        older: AnyCodec
                    }) => AnyCodec
                )({
                    current: x,
                    older: object({ c: decimal }),
                }),
            m,
        ],
        [
            'under a refinement',
            (x) =>
                codecOfTerm({
                    kind: 'refine',
                    inner: termOf(x),
                    q: { is: () => true, what: 'any value' },
                }),
            m,
        ],
    ]

    it.each(cases)(
        'refuses an identity adapter where the plain pair meets, and gives no silent never: %s',
        (_name, put, other) => {
            for (const [a, b] of [
                [put(h), other],
                [other, put(h)],
            ] as const)
                expect(() => meetAt(a, b)).toThrow(CodecError)
            for (const [a, b] of [
                [put(c), other],
                [other, put(c)],
            ] as const)
                expect(defOf(meetAt(a, b)).kind).not.toBe('never')
        },
    )

    it('stays never where the two sides share no value: a literal, a kind, or two rows of one name', () => {
        const k = object({ c: string('1', '2') })
        const hk = held(k, k, same<Decoded<typeof k>>())
        for (const [a, b] of [
            [hk, object({ c: string('3') })],
            [hk, object({ c: string('3'), m: string })],
            [h, string],
            [h, object({ c: decimal, m: string })],
        ] as const) {
            expect(defOf(meetAt(a, b))).toEqual(never.def)
            expect(defOf(meetAt(b, a))).toEqual(never.def)
        }
    })

    it('stays never for two adapters over a string whose closed caller sides share no value, because the row holds no undeclared name', () => {
        const over = (outer: AnyCodec): AnyCodec =>
            held(string, outer as never, {
                encode: (v: unknown) => JSON.stringify(v),
                decode: (v: string) => JSON.parse(v) as never,
            })
        const one = over(object({ c: string('1') }))
        const two = over(object({ m: string('1') }))
        expect(defOf(meetAt(one, two))).toEqual(never.def)
        expect(defOf(meetAt(two, one))).toEqual(never.def)
    })
})

describe('a declared opaque is the identity codec in a meet, and an open block states nothing', () => {
    const meetAt = (a: AnyCodec, b: AnyCodec): AnyCodec =>
        (meet as (a: AnyCodec, b: AnyCodec) => AnyCodec)(a, b)
    /** The meet is `never` at both orders of the factors. */
    const expectNever = (a: AnyCodec, b: AnyCodec) => {
        expect(defOf(meetAt(a, b))).toEqual(defOf(never))
        expect(defOf(meetAt(b, a))).toEqual(defOf(never))
    }
    const both = (a: AnyCodec, b: AnyCodec): AnyCodec[] => [
        meetAt(a, b),
        meetAt(b, a),
    ]
    const tree = (leaf: AnyCodec): AnyCodec =>
        scope({ Tree: object({ v: leaf, n: optional(ref('Tree')) }) })
            .Tree as AnyCodec

    it('returns a factor that reads each row as its raw value', () => {
        const older = legacy({ current: string, older: nullValue as never })
        for (const raw of [string, string('x'), boolean, list(string), older])
            for (const met of both(raw, opaque)) expect(met).toBe(raw)
    })

    it.each<[string, AnyCodec, AnyCodec]>([
        ['alone', decimal, opaque],
        ['at a name', object({ k: decimal }), object({ k: opaque })],
        ['in a list', list(decimal), list(opaque)],
        ['in a set', set(decimal), opaque],
        ['in a list, against the whole', list(decimal), opaque],
        [
            'under a refinement',
            refine(opaque, (_v): _v is unknown => true),
            decimal,
        ],
        ['at a name, against the whole', object({ k: decimal }), opaque],
    ])(
        'meets an adapter whose values are not raw at never: %s',
        (_name, a, b) => {
            expectNever(a, b)
        },
    )

    it('reads no raw value through the older form of a legacy', () => {
        const older = (codec: AnyCodec): AnyCodec =>
            legacy({ current: string, older: codec as never })
        for (const met of both(older(decimal), older(opaque))) {
            expect(orThrow(met.decode({ S: 'x' }))).toBe('x')
            expect(failed(met.decode({ N: '1' }))).toBe(true)
        }
    })

    it('refuses a legacy whose current form writes a value that opaque writes to another attribute, and gives no silent never', () => {
        const numeral = legacy({ current: decimal, older: string })
        const row = { S: '1' }
        expect(orThrow(numeral.decode(row))).toBe('1')
        expect(orThrow(opaque.decode(row))).toBe('1')
        expect(() => meetAt(numeral, opaque)).toThrow(CodecError)
        expect(() => meetAt(opaque, numeral)).toThrow(CodecError)
    })

    it('refuses a caller function that can give the raw value, because the host cannot read the function', () => {
        const id = { encode: (v: string) => v, decode: (v: string) => v }
        for (const one of [number, held(string, string, id)])
            for (const [a, b] of [
                [one, opaque],
                [opaque, one],
                [object({ k: one }), object({ k: opaque })],
            ] as const)
                expect(() => meetAt(a, b)).toThrow(CodecError)
    })

    it('holds an undeclared name as its raw value, because opaque holds each name', () => {
        const row = { M: { a: { S: 'x' }, z: { N: '1' } } }
        for (const met of both(object({ a: string }), opaque))
            expect(orThrow(met.decode(row))).toEqual(
                orThrow(opaque.decode(row)),
            )
    })

    it('keeps an adapter at a name that the other object does not declare, because its open block states nothing', () => {
        for (const met of both(object({ k: decimal }), object({ j: opaque })))
            expect(
                orThrow(met.decode({ M: { k: { N: '1' }, j: { S: 'x' } } })),
            ).toEqual({ k: '1', j: 'x' })
    })

    it('ends on a recursive codec, and reads each level as the identity', () => {
        const row = { M: { v: { S: 'x' }, n: { M: { v: { S: 'y' } } } } }
        for (const met of both(tree(string), opaque))
            expect(orThrow(met.decode(row))).toEqual({ v: 'x', n: { v: 'y' } })
        for (const met of both(tree(decimal), opaque))
            expect(defOf(met)).toEqual(never.def)
    })

    it('keeps the one open block through an opening and a copy, and puts no open block in a result', () => {
        const blocks = (root: unknown): unknown[] => {
            const seen = new Set<unknown>()
            const walk = (t: unknown): unknown[] => {
                if (typeof t !== 'object' || t === null || seen.has(t))
                    return []
                if (t === openBlock) return [t]
                seen.add(t)
                return Object.values(t).flatMap(walk)
            }
            return walk(root)
        }
        const a = object({ a: string })
        const once = opened(termOf(a))
        for (const t of [once, opened(once), mapChildren(once, (x) => x)])
            expect(blocks(t)).toEqual([openBlock])
        for (const other of [object({ b: string }), opaque])
            for (const met of [
                ...both(a, other),
                ...both(object({ f: a }), object({ f: other })),
            ])
                expect(blocks(defOf(met))).toEqual([])
    })
})
