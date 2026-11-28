/**
 * A pattern reaches a position of a fixed list and a field that may be absent, and the type of a slice reads the parts of the normal form of an option.
 *
 * A pattern reaches a position of a fixed list.
 *
 * A fixed list is a product of its positions, as an object is a product of its keys. The kept part and
 * the cover read a position as they read a key. An `array` has no declared position, so a fixed pattern
 * against an array is refused.
 *
 *
 * A field that may be absent, against a pattern that requires its key.
 *
 * A value that omits the field lies outside the pattern, and a value that holds the field may lie
 * inside it. So the option splits into a present part and an absent part. The extraction keeps the
 * present part, with the key required, and the exclusion keeps the absent part. Each value of the
 * original decodes in exactly one of the two slices, and the decoded type of each slice admits what
 * the run time keeps.
 *
 *
 * The type of a slice by a union pattern reads the parts of the normal form of an option, as the run
 * time does.
 *
 * The run time splits an option into the join of its parts before it reads a union pattern. A
 * literal set is the join of its literals, `boolean` is `true` and `false`, an object distributes
 * over a union at a field, and a list distributes at a position. The option stays whole where each
 * part fits one member. Each test assigns a value that the run time produces to the decoded type,
 * and a result that the run time empties has the type `never`.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import type { Decoded } from '../../codec'
import {
    type AnyCodec,
    array,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    exclude,
    extract,
    fill,
    held,
    list,
    meet,
    object,
    optional,
    refine,
    string,
    undefinable,
    union,
} from '../../codec'
import { failed } from '../../result'
import type { Term } from '../../term'
import { arbitraryOf, rngFrom } from '../../testing'

const optionsOf = (codec: { readonly def: Term }): readonly Term[] =>
    codec.def.kind === 'union' ? codec.def.options : []

const categories = union([
    object({ category: string('DOG'), breed: string }),
    object({ category: string('CAT'), coat: string }),
])

const statuses = union([
    object({ status: string('AVAILABLE'), price: decimal }),
    object({ status: string('PENDING'), deposit: decimal }),
    object({ status: string('SOLD'), soldFor: decimal }),
])

const pet = meet(categories, statuses)

type Pet = Decoded<typeof pet>

const plan = union([
    object({ type: string('ONE'), route: list(pet) }),
    object({ type: string('TWO'), route: list(pet, pet), note: string }),
])

const petRow = (category: string, status: string): AttributeValue => ({
    M: {
        category: { S: category },
        ...(category === 'DOG'
            ? { breed: { S: 'beagle' } }
            : { coat: { S: 'tabby' } }),
        status: { S: status },
        [{ AVAILABLE: 'price', PENDING: 'deposit', SOLD: 'soldFor' }[
            status
        ] as string]: { N: '5' },
    },
})

const pets = ['DOG', 'CAT'].flatMap((c) =>
    ['AVAILABLE', 'PENDING', 'SOLD'].map((s) => petRow(c, s)),
)

const valid: AttributeValue[] = [
    ...pets.map((p) => ({ M: { type: { S: 'ONE' }, route: { L: [p] } } })),
    ...pets.flatMap((a) =>
        pets.map((b) => ({
            M: { type: { S: 'TWO' }, route: { L: [a, b] }, note: { S: 'n' } },
        })),
    ),
]

const pool: AttributeValue[] = [
    ...valid,
    ...valid.flatMap((row) => {
        const m = (row as { M: Record<string, AttributeValue> }).M
        const route = (m.route as { L: AttributeValue[] }).L
        return [
            { M: { ...m, route: { L: [...route, route[0]] } } },
            { M: { ...m, route: { L: route.slice(1) } } },
            { M: { ...m, route: { L: [{ S: 'oops' }, ...route.slice(1)] } } },
            { M: { ...m, type: { S: 'THREE' } } },
        ] as AttributeValue[]
    }),
]

const decodes = (
    codec: { readonly decode: (a: AttributeValue) => unknown },
    row: AttributeValue,
) => {
    const out = codec.decode(row)
    return failed(out) ? undefined : out
}

type Equal<A, B> = (<T>() => T extends A ? 1 : 2) extends <T>() => T extends B
    ? 1
    : 2
    ? true
    : false

/** Each value of the pool decodes in exactly one of the two slices, as the original decodes it. */
const complement = (
    original: AnyCodec,
    kept: AnyCodec,
    rejected: AnyCodec,
    n = 2000,
) => {
    let inKept = 0
    let inRejected = 0
    for (let seed = 1; seed <= n; seed++) {
        const value = arbitraryOf(original, rngFrom(seed), 3)
        const row = original.encode(value as never)
        const whole = original.decode(row as never)
        expect(failed(whole)).toBe(false)
        const a = kept.decode(row as never)
        const b = rejected.decode(row as never)
        const okA = !failed(a)
        const okB = !failed(b)
        expect([okA, okB, seed]).toSatisfy(
            ([x, y]: [boolean, boolean]) => x !== y,
        )
        if (okA) {
            inKept++
            expect(a).toEqual(whole)
        }
        if (okB) {
            inRejected++
            expect(b).toEqual(whole)
        }
    }
    return { inKept, inRejected }
}

const single = union([object({ k: string('A'), a: optional(string) })])

const wantA = object({ a: string })

const mixed = union([
    object({ k: string('A'), a: optional(string) }),
    object({ k: string('B') }),
    object({ k: string('C'), a: string }),
    object({ k: string('D'), a: undefinable(string) }),
])

const dog = object({ kind: string('dog'), bark: string })

const cat = object({ kind: string('cat'), meow: string })

const nest = union([
    object({
        k: string('A'),
        pet: optional(union([dog, cat])),
        b: optional(string),
    }),
])

// a product of a supply family and a price family
const TOY = string('TOY')

const KIBBLE = string('KIBBLE')

const supplies = discriminatedUnion('supplyType', [
    object({ supplyType: KIBBLE, brand: string('ACME') }),
    object({
        supplyType: TOY,
        brand: string('ROPE', 'BALL'),
        warrantyId: optional(string),
    }),
])

const kinds = discriminatedUnion('priceType', [
    object({ priceType: string('FIXED'), value: string }),
    object({ priceType: string('BID'), expected: string }),
])

const offers = meet(supplies, kinds)

describe('a pattern reaches a position of a fixed list as it reaches a key', () => {
    const pattern = object({
        route: list(
            object({ category: string('DOG') }),
            object({ status: string('AVAILABLE') }),
        ),
    })
    const kept = extract(plan, pattern)
    const rest = exclude(plan, pattern)

    it('keeps the option of that arity, with a narrower union at each position', () => {
        expect(optionsOf(kept)).toHaveLength(1)
        type Model = {
            readonly type: 'TWO'
            readonly route: readonly [
                Extract<Pet, { readonly category: 'DOG' }>,
                Extract<Pet, { readonly status: 'AVAILABLE' }>,
            ]
            readonly note: string
        }
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<Model>()
    })

    it('rejects with the other arity whole and one option for each split position', () => {
        expect(optionsOf(rest)).toHaveLength(3)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            | { readonly type: 'ONE'; readonly route: readonly [Pet] }
            | {
                  readonly type: 'TWO'
                  readonly route: readonly [
                      Extract<Pet, { readonly category: 'CAT' }>,
                      Pet,
                  ]
                  readonly note: string
              }
            | {
                  readonly type: 'TWO'
                  readonly route: readonly [
                      Extract<Pet, { readonly category: 'DOG' }>,
                      Exclude<Pet, { readonly status: 'AVAILABLE' }>,
                  ]
                  readonly note: string
              }
        >()
    })

    it('splits every valid row between the extraction and the exclusion, as the original reads it', () => {
        for (const row of valid) {
            const inKept = decodes(kept, row)
            const inRest = decodes(rest, row)
            expect(inKept === undefined, JSON.stringify(row)).not.toBe(
                inRest === undefined,
            )
            expect(inKept ?? inRest).toEqual(decodes(plan, row))
        }
    })

    it('reads no pool value that the original does not read, and writes what it reads', () => {
        let read = 0
        for (const row of pool) {
            const was = decodes(plan, row)
            const now = decodes(kept, row) ?? decodes(rest, row)
            expect(now, JSON.stringify(row)).toEqual(was)
            if (now !== undefined) {
                read++
                expect(
                    (decodes(kept, row) ? kept : rest).unsafeEncode(
                        now as never,
                    ),
                ).toEqual(row)
            }
        }
        expect(read).toBe(valid.length)
    })

    it('keeps an option whole where each position fits whole', () => {
        const whole = extract(plan, object({ route: list(pet, pet) }))
        expect(optionsOf(whole)).toHaveLength(1)
        expect(optionsOf(whole)[0]).toBe(optionsOf(plan)[1])
    })

    it('takes a slice of the field as the pattern at a position', () => {
        const dogs = extract(pet, object({ category: string('DOG') }))
        const one = extract(plan, object({ route: list(dogs) }))
        expectTypeOf<Decoded<typeof one>>().toEqualTypeOf<{
            readonly type: 'ONE'
            readonly route: readonly [
                Extract<Pet, { readonly category: 'DOG' }>,
            ]
        }>()
    })
})

describe('a list of free length has no positions to reach', () => {
    const many = union([object({ route: array(pet) })])

    it('extracts never for a fixed pattern, because an array declares no position', () => {
        const fixed = extract(
            many,
            object({ route: list(object({ category: string('DOG') })) }),
        )
        expectTypeOf<Decoded<typeof fixed>>().toEqualTypeOf<never>()
        expect(fixed.def.kind).toBe('never')
    })
})

describe('a pattern at a position that no member fits extracts never, as at a key', () => {
    it('extracts never for a key that no member of the position declares', () => {
        const typo = extract(
            plan,
            object({ route: list(object({ nope: string('x') })) }),
        )
        expectTypeOf<Decoded<typeof typo>>().toEqualTypeOf<never>()
        expect(typo.def.kind).toBe('never')
    })

    it('extracts never for a literal that no member of the position pins at that base', () => {
        const wrongBase = extract(
            plan,
            object({ route: list(object({ category: decimal('1') })) }),
        )
        expectTypeOf<Decoded<typeof wrongBase>>().toEqualTypeOf<never>()
        expect(wrongBase.def.kind).toBe('never')
    })

    it('extracts never for a key that no member declares at a position of a list held at a position', () => {
        const held = union([
            object({
                r: list(
                    list(
                        union([
                            object({ category: string('DOG'), breed: string }),
                            object({ category: string('CAT'), coat: string }),
                        ]),
                    ),
                ),
            }),
        ])
        const typo = extract(
            held,
            object({ r: list(list(object({ nope: string('x') }))) }),
        )
        expectTypeOf<Decoded<typeof typo>>().toEqualTypeOf<never>()
        expect(typo.def.kind).toBe('never')
        const wrongBase = extract(
            held,
            object({ r: list(list(object({ category: decimal('1') }))) }),
        )
        expectTypeOf<Decoded<typeof wrongBase>>().toEqualTypeOf<never>()
        expect(wrongBase.def.kind).toBe('never')
    })
})

describe('a union pattern splits an option at a position as it splits one at a field', () => {
    const Dog = object({ category: string('DOG'), breed: string })
    const Cat = object({ category: string('CAT'), coat: string })
    type Dog = Decoded<typeof Dog>
    type Cat = Decoded<typeof Cat>
    const dog: AttributeValue = {
        M: { category: { S: 'DOG' }, breed: { S: 'beagle' } },
    }
    const cat: AttributeValue = {
        M: { category: { S: 'CAT' }, coat: { S: 'tabby' } },
    }

    it('keeps the option whole where the pattern members cover its field', () => {
        const held = union([object({ x: union([Dog, Cat]) })])
        const kept = extract(
            held,
            union([object({ x: Dog }), object({ x: Cat })]),
        )
        expect(optionsOf(kept)).toHaveLength(1)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly x: Dog | Cat
        }>()
    })

    it('keeps the option whole where the pattern members cover its position', () => {
        const held = union([object({ r: list(union([Dog, Cat])) })])
        const pattern = union([
            object({ r: list(Dog) }),
            object({ r: list(Cat) }),
        ])
        const kept = extract(held, pattern)
        expect(optionsOf(kept)).toHaveLength(1)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly r: readonly [Dog | Cat]
        }>()
        // the members cover the position, so nothing is rejected
        expect(optionsOf(exclude(held, pattern))).toHaveLength(0)
        for (const row of [dog, cat]) {
            const value = { M: { r: { L: [row] } } } as AttributeValue
            expect(decodes(kept, value)).toEqual(decodes(held, value))
        }
    })

    it('keeps the one pattern member of the arity of each option', () => {
        const held = union([
            object({ r: list(union([Dog, Cat])) }),
            object({ r: list(union([Dog, Cat]), union([Dog, Cat])) }),
        ])
        const pattern = union([
            object({ r: list(Dog) }),
            object({ r: list(Dog, Cat) }),
        ])
        const kept = extract(held, pattern)
        const rest = exclude(held, pattern)
        expect(optionsOf(kept)).toHaveLength(2)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            { readonly r: readonly [Dog] } | { readonly r: readonly [Dog, Cat] }
        >()
        const rows = [
            [dog],
            [cat],
            [dog, dog],
            [dog, cat],
            [cat, dog],
            [cat, cat],
        ].map((r) => ({ M: { r: { L: r } } }) as AttributeValue)
        for (const row of rows) {
            const inKept = decodes(kept, row)
            const inRest = decodes(rest, row)
            expect(inKept === undefined, JSON.stringify(row)).not.toBe(
                inRest === undefined,
            )
            expect(inKept ?? inRest).toEqual(decodes(held, row))
        }
        // only the rows that the pattern names are kept
        expect(
            rows.filter((row) => decodes(kept, row) !== undefined),
        ).toHaveLength(2)
    })

    it('splits one option at a field and at a position by one union pattern', () => {
        const held = union([
            object({ x: union([Dog, Cat]), r: list(union([Dog, Cat])) }),
        ])
        const pattern = union([
            object({ x: Dog, r: list(Cat) }),
            object({ x: Cat, r: list(Dog) }),
        ])
        const kept = extract(held, pattern)
        const rest = exclude(held, pattern)
        expect(optionsOf(kept)).toHaveLength(2)
        expect(optionsOf(rest)).toHaveLength(2)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            | { readonly x: Dog; readonly r: readonly [Cat] }
            | { readonly x: Cat; readonly r: readonly [Dog] }
        >()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            | { readonly x: Dog; readonly r: readonly [Dog] }
            | { readonly x: Cat; readonly r: readonly [Cat] }
        >()
        for (const x of [dog, cat]) {
            for (const r of [dog, cat]) {
                const row = { M: { x, r: { L: [r] } } } as AttributeValue
                const inKept = decodes(kept, row)
                const inRest = decodes(rest, row)
                expect(inKept === undefined, JSON.stringify(row)).not.toBe(
                    inRest === undefined,
                )
                expect(inKept ?? inRest).toEqual(decodes(held, row))
            }
        }
    })

    it('keeps a list held at a position of a list whole, as a position of a list', () => {
        const held = union([object({ r: list(list(union([Dog, Cat]))) })])
        const pattern = union([
            object({ r: list(list(Dog)) }),
            object({ r: list(list(Cat)) }),
        ])
        const kept = extract(held, pattern)
        expect(optionsOf(kept)).toHaveLength(1)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly r: readonly [readonly [Dog | Cat]]
        }>()
        expect(optionsOf(exclude(held, pattern))).toHaveLength(0)
        for (const row of [dog, cat]) {
            const value = {
                M: { r: { L: [{ L: [row] }] } },
            } as AttributeValue
            expect(decodes(kept, value)).toEqual(decodes(held, value))
        }
    })
})

describe('the extraction keeps the present part with the key required, and the exclusion keeps the absent part', () => {
    const kept = extract(single, wantA)
    const rejected = exclude(single, wantA)
    it('types each slice by what the run time keeps', () => {
        expectTypeOf<
            Equal<Decoded<typeof kept>, { readonly k: 'A'; readonly a: string }>
        >().toEqualTypeOf<true>()
        expectTypeOf<
            Equal<
                Decoded<typeof rejected>,
                { readonly k: 'A'; readonly a?: never }
            >
        >().toEqualTypeOf<true>()
    })
    it('decodes a row with the field into the extraction and a row without it into the exclusion', () => {
        expect(
            kept.decode({ M: { k: { S: 'A' }, a: { S: 'x' } } } as never),
        ).toEqual({
            k: 'A',
            a: 'x',
        })
        expect(failed(kept.decode({ M: { k: { S: 'A' } } } as never))).toBe(
            true,
        )
        expect(rejected.decode({ M: { k: { S: 'A' } } } as never)).toEqual({
            k: 'A',
        })
        expect(
            failed(
                rejected.decode({
                    M: { k: { S: 'A' }, a: { S: 'x' } },
                } as never),
            ),
        ).toBe(true)
    })
    it('decodes each value of the original in exactly one slice', () => {
        const got = complement(single, kept, rejected)
        expect(got.inKept).toBeGreaterThan(0)
        expect(got.inRejected).toBeGreaterThan(0)
    })
})

describe('an option without the key, an option that requires it, and an option that may hold undefined', () => {
    const kept = extract(mixed, wantA)
    const rejected = exclude(mixed, wantA)
    it('types each slice by what the run time keeps', () => {
        expectTypeOf<
            Equal<
                Decoded<typeof kept>,
                | { readonly k: 'A'; readonly a: string }
                | { readonly k: 'C'; readonly a: string }
                | { readonly k: 'D'; readonly a: string }
            >
        >().toEqualTypeOf<true>()
        expectTypeOf<
            Equal<
                Decoded<typeof rejected>,
                | { readonly k: 'A'; readonly a?: never }
                | { readonly k: 'B' }
                | { readonly k: 'D'; readonly a: undefined }
            >
        >().toEqualTypeOf<true>()
    })
    it('decodes each value of the original in exactly one slice', () => {
        const got = complement(mixed, kept, rejected)
        expect(got.inKept).toBeGreaterThan(0)
        expect(got.inRejected).toBeGreaterThan(0)
    })
    it('extracts never for a key that no option declares', () => {
        expect(extract(mixed, object({ zz: string })).def.kind).toBe('never')
        expect(extract(single, object({ zz: string })).def.kind).toBe('never')
    })
})

describe('the present part is sliced again, and two keys that may be absent split', () => {
    const p = object({ pet: object({ kind: string('dog') }), b: string })
    const kept = extract(nest, p)
    const rejected = exclude(nest, p)
    it('types each slice by what the run time keeps', () => {
        expectTypeOf<
            Equal<
                Decoded<typeof kept>,
                {
                    readonly k: 'A'
                    readonly pet: {
                        readonly kind: 'dog'
                        readonly bark: string
                    }
                    readonly b: string
                }
            >
        >().toEqualTypeOf<true>()
    })
    it('decodes each value of the original in exactly one slice', () => {
        const got = complement(nest, kept, rejected)
        expect(got.inKept).toBeGreaterThan(0)
        expect(got.inRejected).toBeGreaterThan(0)
    })
})

describe('a product of a supply family and a price family, where one supply option may omit a key', () => {
    const p = object({ supplyType: TOY, warrantyId: string })
    it('extract and exclude', () => {
        const kept = extract(offers, p)
        const rejected = exclude(offers, p)
        expectTypeOf<
            Equal<
                Decoded<typeof kept>,
                | {
                      readonly supplyType: 'TOY'
                      readonly brand: 'ROPE' | 'BALL'
                      readonly warrantyId: string
                      readonly priceType: 'FIXED'
                      readonly value: string
                  }
                | {
                      readonly supplyType: 'TOY'
                      readonly brand: 'ROPE' | 'BALL'
                      readonly warrantyId: string
                      readonly priceType: 'BID'
                      readonly expected: string
                  }
            >
        >().toEqualTypeOf<true>()
        const got = complement(offers, kept, rejected)
        expect(got.inKept).toBeGreaterThan(0)
    })
})

describe('a union pattern splits an option at a field that may be absent', () => {
    const p = union([
        object({ supplyType: KIBBLE }),
        object({ supplyType: TOY, warrantyId: string }),
    ])
    const kept = extract(offers, p)
    const rejected = exclude(offers, p)
    it('types each slice by what the run time keeps', () => {
        type Committed =
            | {
                  readonly supplyType: 'KIBBLE'
                  readonly brand: 'ACME'
                  readonly priceType: 'FIXED'
                  readonly value: string
              }
            | {
                  readonly supplyType: 'KIBBLE'
                  readonly brand: 'ACME'
                  readonly priceType: 'BID'
                  readonly expected: string
              }
            | {
                  readonly supplyType: 'TOY'
                  readonly brand: 'ROPE' | 'BALL'
                  readonly warrantyId: string
                  readonly priceType: 'FIXED'
                  readonly value: string
              }
            | {
                  readonly supplyType: 'TOY'
                  readonly brand: 'ROPE' | 'BALL'
                  readonly warrantyId: string
                  readonly priceType: 'BID'
                  readonly expected: string
              }
        expectTypeOf<
            Equal<Decoded<typeof kept>, Committed>
        >().toEqualTypeOf<true>()
        type Absent =
            | {
                  readonly supplyType: 'TOY'
                  readonly brand: 'ROPE' | 'BALL'
                  readonly warrantyId?: never
                  readonly priceType: 'FIXED'
                  readonly value: string
              }
            | {
                  readonly supplyType: 'TOY'
                  readonly brand: 'ROPE' | 'BALL'
                  readonly warrantyId?: never
                  readonly priceType: 'BID'
                  readonly expected: string
              }
        expectTypeOf<
            Equal<Decoded<typeof rejected>, Absent>
        >().toEqualTypeOf<true>()
    })
    it('decodes each value of the original in exactly one slice', () => {
        const got = complement(offers, kept, rejected)
        expect(got.inKept).toBeGreaterThan(0)
        expect(got.inRejected).toBeGreaterThan(0)
    })
})

describe('a dissection keeps its members whole, so no member splits at presence', () => {
    const rows = {
        withId: {
            M: {
                supplyType: { S: 'TOY' },
                brand: { S: 'ROPE' },
                warrantyId: { S: 'x' },
            },
        },
        withoutId: { M: { supplyType: { S: 'TOY' }, brand: { S: 'ROPE' } } },
        kibble: {
            M: { supplyType: { S: 'KIBBLE' }, brand: { S: 'ACME' } },
        },
    }
    const decoded = (codec: AnyCodec) =>
        Object.values(rows).map((row) => !failed(codec.decode(row as never)))
    const pattern = object({ supplyType: TOY, warrantyId: string })

    it('keeps in the extraction no member that does not fit whole', () => {
        expect(decoded(extract(supplies, pattern))).toEqual([
            false,
            false,
            false,
        ])
    })
    it('keeps in the exclusion each member whole', () => {
        expect(decoded(exclude(supplies, pattern))).toEqual([true, true, true])
    })
})

describe('a pattern key that no option declares extracts never in the type', () => {
    it('extracts never at the top and at depth, and keeps an option that declares the key as optional', () => {
        const top = extract(mixed, object({ zz: string }))
        const deep = extract(nest, object({ pet: object({ zz: string }) }))
        expectTypeOf<Decoded<typeof top>>().toEqualTypeOf<never>()
        expectTypeOf<Decoded<typeof deep>>().toEqualTypeOf<never>()
        expect(top.def.kind).toBe('never')
        expect(deep.def.kind).toBe('never')
        expect(extract(single, object({ a: string })).def.kind).not.toBe(
            'never',
        )
    })
})

describe('an option stays whole where each part of its normal form fits a member', () => {
    const wide = union([object({ x: string('a', 'b') })])
    const split = union([
        object({ x: string('a') }),
        object({ x: string('b') }),
    ])

    it('keeps an option whose literal set the members cover, as the run time keeps it', () => {
        const kept = extract(wide, split)
        expect(optionsOf(kept)).toHaveLength(1)
        const both: Decoded<typeof kept> = { x: 'a' }
        const other: Decoded<typeof kept> = { x: 'b' }
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly x: 'a' | 'b'
        }>()
        expect([both, other]).toHaveLength(2)
    })

    it('drops the covered option from the exclusion', () => {
        const rest = exclude(wide, split)
        expect(optionsOf(rest)).toHaveLength(0)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
    })

    it('keeps the option of three literals where three members cover it', () => {
        const three = union([object({ x: string('a', 'b', 'c') })])
        const members = union([
            object({ x: string('a') }),
            object({ x: string('b') }),
            object({ x: string('c') }),
        ])
        const kept = extract(three, members)
        expect(optionsOf(kept)).toHaveLength(1)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly x: 'a' | 'b' | 'c'
        }>()
        const rest = exclude(three, members)
        expect(optionsOf(rest)).toHaveLength(0)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
    })

    it('drops an option whose literal set the members leave a literal of', () => {
        const three = union([object({ x: string('a', 'b', 'c') })])
        const kept = extract(three, split)
        expect(optionsOf(kept)).toHaveLength(0)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        // the exclusion keeps the option whole: the run time splits a literal set into no part
        const rest = exclude(three, split)
        expect(optionsOf(rest)).toHaveLength(1)
        const value: Decoded<typeof rest> = { x: 'a' }
        expect(value).toEqual({ x: 'a' })
    })

    it('reads the product of two fields: a part of the product that no member covers drops the option', () => {
        const two = union([
            object({ x: string('a', 'b'), y: string('c', 'd') }),
        ])
        const members = union([
            object({ x: string('a') }),
            object({ y: string('c') }),
        ])
        const kept = extract(two, members)
        expect(optionsOf(kept)).toHaveLength(0)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        const rest = exclude(two, members)
        expect(optionsOf(rest)).toHaveLength(1)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<{
            readonly x: 'a' | 'b'
            readonly y: 'c' | 'd'
        }>()
    })

    it('reads boolean as the join of true and false', () => {
        const flag = union([object({ x: boolean, y: string })])
        const members = union([
            object({ x: boolean(true) }),
            object({ x: boolean(false) }),
        ])
        const kept = extract(flag, members)
        expect(optionsOf(kept)).toHaveLength(1)
        const row: Decoded<typeof kept> = { x: true, y: 'k' }
        expect(row.y).toBe('k')
        expect(optionsOf(exclude(flag, members))).toHaveLength(0)
    })

    it('reads a literal set below an object that the pattern members name', () => {
        const nested = union([object({ o: object({ x: string('a', 'b') }) })])
        const members = union([
            object({ o: object({ x: string('a') }) }),
            object({ o: object({ x: string('b') }) }),
        ])
        const kept = extract(nested, members)
        expect(optionsOf(kept)).toHaveLength(1)
        const row: Decoded<typeof kept> = { o: { x: 'b' } }
        expect(row.o.x).toBe('b')
    })

    it('reads a literal set at a position of a list', () => {
        const pair = union([object({ r: list(string('a', 'b')) })])
        const members = union([
            object({ r: list(string('a')) }),
            object({ r: list(string('b')) }),
        ])
        const kept = extract(pair, members)
        expect(optionsOf(kept)).toHaveLength(1)
        const row: Decoded<typeof kept> = { r: ['b'] }
        expect(row.r).toEqual(['b'])
    })

    it('keeps an object union at a field whole beside another key', () => {
        const A = object({ t: string('a') })
        const B = object({ t: string('b') })
        const held2 = union([object({ k: string('k'), x: union([A, B]) })])
        const kept = extract(held2, union([object({ x: A }), object({ x: B })]))
        expect(optionsOf(kept)).toHaveLength(1)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly k: 'k'
            readonly x: { readonly t: 'a' } | { readonly t: 'b' }
        }>()
    })
})

describe('a refinement and an adapter are one part', () => {
    const isA = (value: 'a' | 'b'): value is 'a' | 'b' => value === 'a'
    const split = union([
        object({ x: string('a') }),
        object({ x: string('b') }),
    ])

    /**
     * The run time reads a refinement as one part. A refinement of a literal set is no join of the
     * literals, so the option is no member of the pattern, and the extraction drops it.
     */
    it('drops an option whose field is a refinement that the members do not cover', () => {
        const refined = union([object({ x: refine(string('a', 'b'), isA) })])
        const kept = extract(refined, split)
        expect(optionsOf(kept)).toHaveLength(0)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
    })

    /**
     * The run time reads an adapter as one part, and a plain clause never meets an adapter, so the
     * adapter option fits no member. The type reads the adapter by its library inner term and keeps
     * the option where it cannot decide, which is wider than the run time and sound.
     */
    it('drops an option whose field is an adapter over a literal set, as the run time drops it', () => {
        const tag = held(string, string('a', 'b'), {
            encode: (value: 'a' | 'b') => value,
            decode: (value: string) =>
                value === 'a' || value === 'b'
                    ? value
                    : new CodecError(`'${value}' is not a literal`),
        })
        const adapted = union([object({ x: tag })])
        const kept = extract(adapted, split)
        expect(optionsOf(kept)).toHaveLength(0)
        const probe: Decoded<typeof kept> = null as never
        expect(probe).toBeNull()
    })
})

describe('a split of 64 parts or more keeps the option', () => {
    /**
     * The type reads at most 63 parts of one option. At 64 parts the fit is unknown, so the slice
     * keeps the option, which is wider than the run time and sound. The extraction keeps the option
     * where the run time keeps it. The exclusion keeps the option where the run time drops it.
     */
    const low = [
        'l00',
        'l01',
        'l02',
        'l03',
        'l04',
        'l05',
        'l06',
        'l07',
        'l08',
        'l09',
        'l10',
        'l11',
        'l12',
        'l13',
        'l14',
        'l15',
        'l16',
        'l17',
        'l18',
        'l19',
        'l20',
        'l21',
        'l22',
        'l23',
        'l24',
        'l25',
        'l26',
        'l27',
        'l28',
        'l29',
        'l30',
        'l31',
    ] as const
    const mid = [
        'l32',
        'l33',
        'l34',
        'l35',
        'l36',
        'l37',
        'l38',
        'l39',
        'l40',
        'l41',
        'l42',
        'l43',
        'l44',
        'l45',
        'l46',
        'l47',
        'l48',
        'l49',
        'l50',
        'l51',
        'l52',
        'l53',
        'l54',
        'l55',
        'l56',
        'l57',
        'l58',
        'l59',
        'l60',
        'l61',
        'l62',
    ] as const
    const top = ['l63', 'l64'] as const

    describe('a split of 63 parts is read in full', () => {
        const whole = union([object({ x: string(...low, ...mid) })])
        const members = union([
            object({ x: string(...low) }),
            object({ x: string(...mid) }),
        ])

        it('keeps the extraction, as the run time keeps it', () => {
            const kept = extract(whole, members)
            expect(optionsOf(kept)).toHaveLength(1)
            const row: Decoded<typeof kept> = { x: 'l62' }
            expect(row.x).toBe('l62')
        })

        it('empties the exclusion, as the run time empties it', () => {
            const left = exclude(whole, members)
            expect(optionsOf(left)).toHaveLength(0)
            expectTypeOf<Decoded<typeof left>>().toEqualTypeOf<never>()
        })
    })

    describe('a split of 65 parts passes the bound', () => {
        const whole = union([object({ x: string(...low, ...mid, ...top) })])
        const members = union([
            object({ x: string(...low) }),
            object({ x: string(...mid, ...top) }),
        ])

        it('keeps the extraction, as the run time keeps it', () => {
            const kept = extract(whole, members)
            expect(optionsOf(kept)).toHaveLength(1)
            const row: Decoded<typeof kept> = { x: 'l64' }
            expect(row.x).toBe('l64')
        })

        it('keeps the exclusion where the run time drops the option', () => {
            const left = exclude(whole, members)
            expect(optionsOf(left)).toHaveLength(0)
            const row: Decoded<typeof left> = { x: 'l00' }
            expect(row.x).toBe('l00')
        })
    })
})

describe('a dissection reads a union pattern by the parts of each option, as a plain union does', () => {
    const o0 = object({ k: string('a'), x: string('a', 'b') })
    const o1 = object({ k: string('b'), y: string })
    const pattern = union([
        object({ x: string('a') }),
        object({ x: string('b') }),
    ])

    it('keeps a dissection option whose parts each fit the union pattern, as the run time keeps it', () => {
        const kept = extract(discriminatedUnion('k', [o0, o1]), pattern)
        expect(optionsOf(kept)).toHaveLength(1)
        const row: Decoded<typeof kept> = { k: 'a', x: 'b' }
        expect(row.x).toBe('b')
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<Decoded<typeof o0>>()
    })

    it('drops that option from the exclusion of a dissection, as the run time drops it', () => {
        const rest = exclude(discriminatedUnion('k', [o0, o1]), pattern)
        expect(optionsOf(rest)).toHaveLength(1)
        const row: Decoded<typeof rest> = { k: 'b', y: 'q' }
        expect(row.y).toBe('q')
        // @ts-expect-error the covered option is no longer in the exclusion
        const covered: Decoded<typeof rest> = { k: 'a', x: 'a' }
        expect(covered.k).toBe('a')
    })
})

describe('a fill field splits at its literals, as the plain field does', () => {
    const filled = object({
        status: fill(string('AVAILABLE', 'ADOPTED'), 'AVAILABLE'),
    })
    const unknownPet = object({ chip: string })
    const pets = union([filled, unknownPet])
    const pattern = union([
        object({ status: string('AVAILABLE') }),
        object({ status: string('ADOPTED') }),
    ])

    it('keeps in the extraction the member whose literals the pattern covers, as the run time keeps it', () => {
        const kept = extract(pets, pattern)
        expect(optionsOf(kept)).toHaveLength(1)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof filled>
        >()
        expect(kept.decode({ M: {} })).toEqual({ status: 'AVAILABLE' })
        expect(kept.decode({ M: { status: { S: 'ADOPTED' } } })).toEqual({
            status: 'ADOPTED',
        })
    })

    it('drops from the exclusion the member whose literals the pattern covers, as the run time drops it', () => {
        const rest = exclude(pets, pattern)
        expect(optionsOf(rest)).toHaveLength(1)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof unknownPet>
        >()
        expect(rest.decode({ M: { chip: { S: 'c1' } } })).toEqual({
            chip: 'c1',
        })
    })
})
