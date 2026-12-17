/**
 * The argument of `extract` and `exclude` is a codec, the pattern that says which options to keep: an older encoding reads as its current form, and a literal that is not one value pins nothing.
 *
 * The argument of `extract` and `exclude` is a codec: the pattern that says which options to keep.
 *
 * An option fits a pattern where every value that it holds lies inside what the pattern holds, and
 * an object pattern names the keys that it needs. The slice goes into a field that holds a union and
 * the result stays compact, as TypeScript's `Extract` reads it: `{ k, pet: U }` against `{ pet: P }`
 * is `{ k, pet: Extract<U, P> }`. So the extraction has no option that the original lacks. Every
 * test that compares a slice with the original does so on a pool of rows, valid and damaged.
 *
 *
 * A pattern that reads an older encoding names the keys of its current form, and no other key.
 *
 * The opening of a pattern is open at every object, so an option with more keys fits the pattern
 * `object({ kind: string('dog') })`. A `legacy` around that object holds each pair of the
 * current form, so the pattern reads through it. The type and the run time read the pattern as the
 * plain pattern, and each row states both.
 *
 *
 * A literal that is not one value pins nothing that the type can decide, so the slice keeps the
 * member in the extraction and in the exclusion.
 *
 * `string(kind)` where `kind: 'DOG' | 'CAT'` is one value at run time, and the type names two. The
 * constructor keeps the argument as it is. The slice cannot say which value the pattern pins, and
 * a result type that names one value drops a member that the run time keeps. The fit of such a
 * pattern is undecided, so each result type is wider than the value and never narrower. A union,
 * a template literal, a whole base and a spread that is no tuple are the four kinds. Each test
 * assigns a value that the run time keeps to the decoded type.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import { DynamoNumber } from '../../attribute'
import type { AnyCodec, Decoded, SetOver } from '../../codec'
import {
    array,
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    exclude,
    extract,
    held,
    legacy,
    list,
    meet,
    never,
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
    union,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import { failed, orThrow } from '../../result'
import { disjoint } from '../../scoped'
import { slotRefusal } from '../../scopeSlice'
import { fits } from '../../separation'
import type { Term } from '../../term'
import { clauseForm, kindName, sameTerm } from '../../term'

type Dec = Decoded<typeof decimal>

const defOf = (codec: AnyCodec) => codec.def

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

const order = union([
    object({ kind: string('ADOPT'), pet }),
    object({ kind: string('RETURN'), pet, note: string }),
])

const petRow = (category: string, status: string): AttributeValue => ({
    M: {
        category: { S: category },
        ...(category === 'DOG'
            ? { breed: { S: 'beagle' } }
            : { coat: { S: 'tabby' } }),
        status: { S: status },
        ...{
            [{ AVAILABLE: 'price', PENDING: 'deposit', SOLD: 'soldFor' }[
                status
            ] as string]: { N: '5' },
        },
    },
})

const orderRow = (
    kind: string,
    category: string,
    status: string,
): AttributeValue => ({
    M: {
        kind: { S: kind },
        pet: petRow(category, status),
        ...(kind === 'RETURN' ? { note: { S: 'scratched' } } : {}),
    },
})

const valid = ['ADOPT', 'RETURN'].flatMap((kind) =>
    ['DOG', 'CAT'].flatMap((category) =>
        ['AVAILABLE', 'PENDING', 'SOLD'].map((status) =>
            orderRow(kind, category, status),
        ),
    ),
)

const decodes = (
    codec: { readonly decode: (a: AttributeValue) => unknown },
    row: AttributeValue,
) => {
    const out = codec.decode(row)
    return failed(out) ? undefined : out
}

const older = held(binary, {
    encode: () => new Uint8Array(),
    decode: () => ({ kind: 'dog' as const }),
})

const olderKind = held(binary, {
    encode: () => new Uint8Array(),
    decode: () => 'dog' as const,
})

const dog = object({ kind: string('dog'), age: number })

const cat = object({ kind: string('cat'), age: number })

const dogKey = object({ kind: string('dog') })

const catKey = object({ kind: string('cat') })

/** Options with one key more than the pattern names. */
const wider = union([dog, cat])

/** Options that name the key of the pattern and no other. */
const equal = union([dogKey, catKey])

const plain = dogKey

const aroundObject = legacy({ current: dogKey, older })

const aroundSlot = object({
    kind: legacy({ current: string('dog'), older: olderKind }),
})

const same = (a: AnyCodec, b: AnyCodec) =>
    expect(sameTerm(termOf(a), termOf(b))).toBe(true)

describe('a slice goes into a field that holds a union and stays compact', () => {
    const dogs = object({
        pet: extract(pet, object({ category: string('DOG') })),
    })
    const kept = extract(order, dogs)
    const rest = exclude(order, dogs)

    it('keeps each option in place with a narrower union, and each slice is a certified union', () => {
        expect(optionsOf(kept)).toHaveLength(2)
        expect(optionsOf(rest)).toHaveLength(2)
        for (const slice of [kept, rest]) {
            const options = optionsOf(slice)
            for (const [at, one] of options.entries()) {
                for (const other of options.slice(at + 1)) {
                    expect(disjoint(one, other)).toBe(true)
                }
            }
        }
    })

    it('keeps an option whole where the option fits the pattern whole', () => {
        const whole = extract(order, object({ pet }))
        expect(optionsOf(whole)).toHaveLength(2)
        expect(exclude(order, object({ pet })).def.kind).toBe('never')
    })
})

describe('a pattern that nests keeps the members of the field that it keeps', () => {
    const pattern = object({
        kind: string('ADOPT'),
        pet: extract(pet, object({ status: string('AVAILABLE') })),
    })
    const kept = extract(order, pattern)
    const rest = exclude(order, pattern)

    it('keeps one option, and rejects the other members of its field and the option of another kind', () => {
        expect(optionsOf(kept)).toHaveLength(1)
        expect(optionsOf(rest)).toHaveLength(2)
    })

    it('types the kept option with the union at the field', () => {
        type Dog = {
            readonly category: 'DOG'
            readonly breed: string
            readonly status: 'AVAILABLE'
            readonly price: Dec
        }
        type Cat = {
            readonly category: 'CAT'
            readonly coat: string
            readonly status: 'AVAILABLE'
            readonly price: Dec
        }
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly kind: 'ADOPT'
            readonly pet: Dog | Cat
        }>()
        expectTypeOf<
            Extract<Decoded<typeof rest>, { kind: 'ADOPT' }>['pet']['status']
        >().toEqualTypeOf<'PENDING' | 'SOLD'>()
    })

    it('takes a pattern without a literal at the root', () => {
        const dogs = extract(
            order,
            object({
                pet: extract(pet, object({ category: string('DOG') })),
            }),
        )
        expectTypeOf<
            Decoded<typeof dogs>['pet']['category']
        >().toEqualTypeOf<'DOG'>()
    })

    it('reaches a choice two levels down', () => {
        const visit = union([
            object({
                kind: string('BOOKED'),
                appointment: object({ id: string, pet }),
            }),
            object({ kind: string('WALKIN'), id: string }),
        ])
        const available = extract(
            visit,
            object({
                appointment: object({
                    pet: extract(pet, object({ status: string('AVAILABLE') })),
                }),
            }),
        )
        expect(optionsOf(available)).toHaveLength(1)
        expectTypeOf<
            Decoded<typeof available>['kind']
        >().toEqualTypeOf<'BOOKED'>()
        expectTypeOf<
            Decoded<typeof available>['appointment']['pet']['status']
        >().toEqualTypeOf<'AVAILABLE'>()
    })

    it('crosses the members of two nested keys', () => {
        const swap = extract(
            union([object({ give: pet, take: pet })]),
            object({
                give: extract(pet, object({ category: string('DOG') })),
                take: extract(pet, object({ status: string('AVAILABLE') })),
            }),
        )
        expect(optionsOf(swap)).toHaveLength(1)
    })
})

describe('the slice is the Extract of TypeScript, applied inside the field', () => {
    type Pet = Decoded<typeof pet>
    type Dogs = Extract<Pet, { readonly category: 'DOG' }>
    type Model =
        | { readonly kind: 'ADOPT'; readonly pet: Dogs }
        | { readonly kind: 'RETURN'; readonly pet: Dogs; readonly note: string }
    const dogs = object({
        pet: extract(pet, object({ category: string('DOG') })),
    })
    const kept = extract(order, dogs)

    it('types the extraction as the form that a model writes', () => {
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<Model>()
    })

    it('lets a value of the model form stand for a value of the slice', () => {
        const model = {} as Model
        const decoded: Decoded<typeof kept> = model
        expect(decoded).toBe(model)
    })

    it('keeps no option that the original lacks, and each option its own tag', () => {
        const tagsOf = (codec: { readonly def: Term }) =>
            optionsOf(codec).map((one) => {
                const field =
                    one.kind === 'object' ? one.body.fields.kind : undefined
                return field && clauseForm(field.def)?.alts.ls[0]
            })
        const patterns = [
            dogs,
            object({ kind: string('ADOPT'), pet }),
            object({
                kind: string('RETURN'),
                pet: extract(pet, object({ status: string('SOLD') })),
            }),
            object({
                pet: extract(
                    pet,
                    object({
                        category: string('CAT'),
                        status: string('PENDING'),
                    }),
                ),
            }),
        ]
        for (const pattern of patterns) {
            const slice = extract(order, pattern)
            expect(optionsOf(slice).length).toBeLessThanOrEqual(
                optionsOf(order).length,
            )
            expect(
                tagsOf(slice).every((tag) => tagsOf(order).includes(tag)),
            ).toBe(true)
        }
    })

    it('rejects with one option for each split key, because the complement of a product is no product', () => {
        const swap = union([object({ give: pet, take: pet })])
        const both = object({
            give: extract(pet, object({ category: string('DOG') })),
            take: extract(pet, object({ status: string('AVAILABLE') })),
        })
        expect(optionsOf(extract(swap, both))).toHaveLength(1)
        expect(optionsOf(exclude(swap, both))).toHaveLength(2)
        const single = object({
            take: extract(pet, object({ status: string('AVAILABLE') })),
        })
        expect(optionsOf(exclude(swap, single))).toHaveLength(1)
    })

    it('splits an option at a union pattern, and the parts still partition the values', () => {
        const eitherPet = union([
            object({ pet: extract(pet, object({ category: string('DOG') })) }),
            object({ pet: extract(pet, object({ status: string('SOLD') })) }),
        ])
        const kept = extract(order, eitherPet)
        const rest = exclude(order, eitherPet)
        for (const row of valid) {
            const inKept = decodes(kept, row)
            const inRest = decodes(rest, row)
            expect(inKept === undefined, JSON.stringify(row)).not.toBe(
                inRest === undefined,
            )
            expect(inKept ?? inRest).toEqual(decodes(order, row))
        }
    })
})

describe('a union that holds other kinds beside objects slices by any codec', () => {
    const mixed = union([
        string,
        object({ kind: string('DOG'), age: decimal }),
        object({ kind: string('CAT') }),
        number,
    ])

    it('keeps the members that fit a base', () => {
        const strings = extract(mixed, string)
        expect(optionsOf(strings)).toHaveLength(1)
        expectTypeOf<Decoded<typeof strings>>().toEqualTypeOf<string>()
        expect(strings.decode({ S: 'x' })).toBe('x')
        expect(failed(strings.decode({ N: '1' }))).toBe(true)
    })

    it('keeps the objects that fit an object pattern, and the rest in the exclusion', () => {
        const dogs = extract(mixed, object({ kind: string('DOG') }))
        expectTypeOf<Decoded<typeof dogs>>().toEqualTypeOf<{
            readonly kind: 'DOG'
            readonly age: Dec
        }>()
        expect(optionsOf(exclude(mixed, string))).toHaveLength(3)
    })

    it('slices a union of literals that no union former built, as the Extract of its literals', () => {
        const ab = string('A', 'B')
        const a = extract(ab, string('A'))
        expectTypeOf<Decoded<typeof a>>().toEqualTypeOf<'A'>()
        expect(a.decode({ S: 'A' })).toBe('A')
        expect(failed(a.decode({ S: 'B' }))).toBe(true)
        const b = exclude(ab, string('A'))
        expectTypeOf<Decoded<typeof b>>().toEqualTypeOf<'B'>()
        expect(b.decode({ S: 'B' })).toBe('B')
    })
})

describe('a pattern that no member fits extracts never and excludes all', () => {
    it('extracts never for a key that no member declares, at a nested level too', () => {
        const atRoot = extract(order, object({ nope: string('x') }))
        const nested = extract(
            order,
            object({ pet: object({ nope: string('x') }) }),
        )
        expectTypeOf<Decoded<typeof atRoot>>().toEqualTypeOf<never>()
        expectTypeOf<Decoded<typeof nested>>().toEqualTypeOf<never>()
        expect(atRoot.def.kind).toBe('never')
        expect(nested.def.kind).toBe('never')
    })

    it('excludes all for a key that no member declares, at a nested level too', () => {
        const atRoot = exclude(order, object({ nope: string('x') }))
        const nested = exclude(
            order,
            object({ pet: object({ nope: string('x') }) }),
        )
        expectTypeOf<Decoded<typeof atRoot>>().toEqualTypeOf<
            Decoded<typeof order>
        >()
        expectTypeOf<Decoded<typeof nested>>().toEqualTypeOf<
            Decoded<typeof order>
        >()
        expect(atRoot.def).toEqual(order.def)
        expect(nested.def).toEqual(order.def)
    })

    it('extracts never for a literal at a base that no member pins at the key', () => {
        const wrongBase = extract(order, object({ kind: decimal('1') }))
        expectTypeOf<Decoded<typeof wrongBase>>().toEqualTypeOf<never>()
        expect(wrongBase.def.kind).toBe('never')
    })

    it('keeps no option for a literal at the right base that no member pins', () => {
        const none = extract(order, object({ kind: string('UNKNOWN') }))
        expect(none.def.kind).toBe('never')
    })

    it('extracts never from never, and excludes never from never', () => {
        const kept = extract(never, object({ kind: string('ADOPT') }))
        const rest = exclude(never, object({ kind: string('ADOPT') }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
        expect(rest.def.kind).toBe('never')
    })

    /**
     * A pattern that no part of a member fits changes no member, so the dissection keeps each
     * member whole in the exclusion and keeps nothing in the extraction.
     */
    it('excludes each member of a dissection whole for a pattern that no member fits', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('ADOPT'), pet }),
            object({ kind: string('RETURN'), pet }),
        ])
        const unfit = object({ pet: object({ category: decimal('1') }) })
        const rest = exclude(byKind, unfit)
        const kept = extract(byKind, unfit)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof byKind>
        >()
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(optionsOf(rest)).toEqual(optionsOf(byKind))
        expect(kept.def.kind).toBe('never')
    })
})

describe('a pattern that the host cannot read is refused', () => {
    /**
     * A refinement narrows a literal by a predicate, and no function decides whether a member lies
     * inside a closure. The type and the run time each refuse the pattern at the call, so no empty
     * slice stands for an answer.
     */
    it('refuses a pattern field that holds a refinement', () => {
        const refined = refine(
            string('ADOPT', 'RETURN'),
            (v): v is 'ADOPT' => v === 'ADOPT',
        )
        // @ts-expect-error a pattern key that holds a refinement is refused
        const byPredicate = () => extract(order, object({ kind: refined }))
        expect(byPredicate).toThrow(/holds a refinement/)
    })

    describe('a refinement at a position of a list', () => {
        const short = refine(string, (v): v is string => v.length < 4)
        const litters = union([
            object({ tags: list(string, spread(string)) }),
            object({ owner: string }),
        ])
        const fixed = union([
            object({ tags: list(string, string) }),
            object({ owner: string }),
        ])

        /**
         * The run time reads the leading positions of a list, the ones before a spread. The type
         * reads the same positions, so a list with a spread is refused as a list without one.
         */
        it('refuses a leading position of a list that has a spread', () => {
            const byLength = () =>
                // @ts-expect-error a leading position that holds a refinement is refused
                extract(litters, object({ tags: list(short, spread(string)) }))
            expect(byLength).toThrow(/holds a refinement/)
        })

        it('refuses a position of a list that has no spread', () => {
            const byLength = () =>
                // @ts-expect-error a position that holds a refinement is refused
                extract(fixed, object({ tags: list(short, string) }))
            expect(byLength).toThrow(/holds a refinement/)
        })

        it('refuses a later position of a list that has no spread', () => {
            const byLength = () =>
                // @ts-expect-error a position that holds a refinement is refused
                extract(fixed, object({ tags: list(string, short) }))
            expect(byLength).toThrow(/holds a refinement/)
        })

        it('refuses a pattern that holds the refinement in one option of a union', () => {
            const byLength = () =>
                extract(
                    litters,
                    // @ts-expect-error one option of the pattern holds a refinement
                    union([
                        object({ tags: list(string, spread(string)) }),
                        object({ tags: list(short, spread(string)) }),
                    ]),
                )
            expect(byLength).toThrow(/holds a refinement/)
        })

        it('refuses a refinement in an option of a union pattern that the other options lack the key of', () => {
            const byLength = () =>
                extract(
                    litters,
                    // @ts-expect-error the option that holds `tags` holds the refinement
                    union([
                        object({ tags: list(short, spread(string)) }),
                        object({ owner: string }),
                    ]),
                )
            expect(byLength).toThrow(/holds a refinement/)
        })

        it('refuses a refinement below a union pattern in a union pattern', () => {
            const byLength = () =>
                extract(
                    litters,
                    // @ts-expect-error the inner union holds an option with the refinement
                    union([
                        union([object({ tags: list(short, spread(string)) })]),
                        object({ owner: string }),
                    ]),
                )
            expect(byLength).toThrow(/holds a refinement/)
        })

        /**
         * Neither side walks the spread, the suffix or the element of an array. A refinement there
         * is no refusal, because the pattern at that position is one that no option fits: the
         * extraction keeps nothing and the exclusion keeps each option. The type and the run time
         * give the same answer.
         */
        it('reads a refinement at a spread, a suffix or an array element as a pattern that no option fits', () => {
            const spreadPattern = object({ tags: list(string, spread(short)) })
            const suffixPattern = object({
                tags: list(string, spread(string), short),
            })
            const arrayed = union([
                object({ tags: array(string) }),
                object({ owner: string }),
            ])
            const arrayPattern = object({ tags: array(short) })
            for (const kept of [
                extract(litters, spreadPattern),
                extract(litters, suffixPattern),
                extract(arrayed, arrayPattern),
            ]) {
                expect(kept.def.kind).toBe('never')
                expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
            }
            for (const rest of [
                exclude(litters, spreadPattern),
                exclude(litters, suffixPattern),
            ]) {
                expect(optionsOf(rest)).toHaveLength(2)
                expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
                    Decoded<typeof litters>
                >()
            }
            const left = exclude(arrayed, arrayPattern)
            expect(optionsOf(left)).toHaveLength(2)
            expectTypeOf<Decoded<typeof left>>().toEqualTypeOf<
                Decoded<typeof arrayed>
            >()
        })
    })

    it('refuses a split of an object that has an open key entry', () => {
        const open = union([
            object({
                kind: string('LISTED'),
                tags: union([
                    object({ id: string('tag-1') }, [string, optional(string)]),
                    object({ id: string('tag-2') }, [string, optional(string)]),
                ]),
            }),
            object({ kind: string('UNLISTED'), tags: object({ id: string }) }),
        ])
        const split = () =>
            extract(open, object({ tags: object({ id: string('tag-1') }) }))
        expect(split).toThrow(/open key entry/)
    })

    /**
     * **A name that the pattern holds at its open key entry splits nowhere.** The option declares
     * `pet`, and the pattern declares no `pet`: the pattern reads the field at its open entry, so the
     * field fits whole or not. A union at the field is not sliced by the entry, so the extraction
     * keeps nothing and the exclusion keeps the option.
     */
    it('keeps a field whole that the pattern reads at its open key entry, and splits no part of the field', () => {
        const pets = union([
            object({ s: string('p') }),
            object({ s: string('q') }),
        ])
        const whole = union([object({ kind: string('A'), pet: pets })])
        const pattern = object({ kind: string('A') }, [
            string,
            optional(object({ s: string('p') })),
        ])
        expect(extract(whole, pattern).def.kind).toBe('never')
        expect(optionsOf(exclude(whole, pattern))).toEqual(optionsOf(whole))
    })

    it('refuses a split of a dissection, whose table is keyed by literals', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('ADOPT'), pet }),
            object({ kind: string('RETURN'), pet }),
        ])
        const split = () =>
            extract(
                byKind,
                // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
                object({
                    pet: extract(pet, object({ status: string('AVAILABLE') })),
                }),
            )
        expect(split).toThrow(/keeps its members whole/)
        expect(optionsOf(extract(byKind, object({ pet })))).toHaveLength(2)
    })

    /**
     * **A member with an open key entry is split on declared names only.** The two halves of a split
     * member would each lose the open entry, and a half that drops it reads fewer values than the
     * member. Each test below uses a pattern that splits the member, so the refusal is the only
     * statement of the fact: a codec that dropped the entry would answer with no error.
     */
    const open = (spec: Parameters<typeof object>[0]) =>
        object(spec, [string, optional(string)])
    const owner = union([
        object({ type: string('PERSON'), name: string }),
        object({ type: string('SHELTER'), id: string }),
    ])
    const person = object({ type: string('PERSON') })
    const shelter = object({ type: string('SHELTER') })
    const adopt = open({ kind: string('ADOPT'), owner })
    // the type of the slice reads an open member to its limit of depth, so the table holds a plain signature
    type Slice = (member: AnyCodec, pattern: AnyCodec) => unknown
    const slices: readonly (readonly [string, Slice])[] = [
        ['extract', extract as never],
        ['exclude', exclude as never],
    ]

    it.each(slices)(
        'refuses %s of a member with an open key entry by a field pattern, because the split drops the entry',
        (_, slice) => {
            const run = () => slice(adopt, object({ owner: person }))
            expect(run).toThrow(CodecError)
            expect(run).toThrow(
                'a member has an open key entry, and a pattern splits declared names only',
            )
        },
    )

    it.each(slices)(
        'refuses %s of a member with an open key entry by a union pattern, because each arm splits the member',
        (_, slice) => {
            const arms = union([
                object({ kind: string('ADOPT'), owner: person }),
                object({ kind: string('RETURN'), owner: shelter }),
            ])
            const run = () =>
                slice(
                    union([adopt, object({ kind: string('RETURN'), owner })]),
                    arms,
                )
            expect(run).toThrow(CodecError)
            expect(run).toThrow(
                'a member has an open key entry, and a pattern splits declared names only',
            )
        },
    )

    it('refuses in the type a union pattern whose later arm changes a member with an open key entry', () => {
        // the member is written in full: the helper `open` widens the spec, and the type then reads no field
        const members = union([
            object({ kind: string('ADOPT'), owner }, [
                string,
                optional(string),
            ]),
            object({ kind: string('RETURN'), owner }),
        ])
        const arms = union([
            object({ owner: shelter }),
            object({ kind: string('RETURN'), owner: person }),
        ])
        // @ts-expect-error the type refuses the split of a member with an open key entry, as the run time does
        expect(() => extract(members, arms)).toThrow(
            'a member has an open key entry, and a pattern splits declared names only',
        )
    })

    it('refuses in the type the exclusion where a later arm splits a part that an earlier arm changed', () => {
        const members = union([
            object({ kind: string('ADOPT'), owner }, [
                string,
                optional(string),
            ]),
            object({ kind: string('RETURN'), owner }),
        ])
        const arms = union([
            object({ owner: person }),
            object({ kind: string('ADOPT'), owner: person }),
        ])
        // @ts-expect-error the type refuses the split of a member with an open key entry, as the run time does
        expect(() => exclude(members, arms)).toThrow(
            'a member has an open key entry, and a pattern splits declared names only',
        )
    })

    it('refuses the exclusion of a field where one rejected option has an open key entry and the others have none', () => {
        const wrapper = object({
            kind: string('X'),
            tags: union([
                object({ id: string('tag-1') }),
                object({ id: string('tag-2') }),
                open({ id: string('tag-3') }),
            ]),
        })
        const run = () =>
            exclude(wrapper, object({ tags: object({ id: string('tag-1') }) }))
        expect(run).toThrow(
            "'tags' holds an object with an open key entry, and a pattern splits declared names only",
        )
    })

    it.each(slices)(
        'refuses %s of a field that holds an object with an open key entry by a union pattern, and names the field',
        (_, slice) => {
            const wrapper = object({ kind: string('X'), wrap: open({ owner }) })
            const arms = union([
                object({ kind: string('X'), wrap: object({ owner: person }) }),
                object({ kind: string('Y'), wrap: object({ owner: shelter }) }),
            ])
            const run = () => slice(wrapper, arms)
            expect(run).toThrow(CodecError)
            expect(run).toThrow(
                "'wrap' holds an object with an open key entry, and a pattern splits declared names only",
            )
        },
    )

    /**
     * **A pattern that splits nothing keeps a member with an open key entry whole.** The member
     * changes in no part, so no half drops the entry. The pattern below names no kind that the
     * owner holds, so `exclude` returns the member and `extract` returns no value.
     */
    it('keeps a member with an open key entry whole where the pattern splits nothing', () => {
        const stranger = object({
            owner: object({ type: string('VET') }),
        })
        expect(optionsOf(exclude(adopt, stranger))).toEqual([adopt.def])
        expect(optionsOf(extract(adopt, stranger))).toEqual([])
    })

    it('keeps no member whose open key entry lies outside the open key entry of the pattern', () => {
        const strings = object({ k: string('A') }, [string, optional(string)])
        const numbers = object({ k: string('A') }, [string, optional(number)])
        expect(optionsOf(extract(strings, numbers))).toEqual([])
        expect(optionsOf(exclude(strings, numbers))).toEqual([strings.def])
    })
})

/**
 * **The order of the slice is the order of the meet.** `opaque` holds every value, so every member
 * fits it. A set fits a set whose element holds its element. The type of the slice states the same
 * order.
 */
describe('fits is the order of the meet, at the top and at a set', () => {
    it('extracts every member by opaque, the top of the order, and excludes none', () => {
        const members = union([object({ a: string }), object({ b: string })])
        const kept = extract(members, opaque)
        const rest = exclude(members, opaque)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            { readonly a: string } | { readonly b: string }
        >()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
        expect(optionsOf(kept)).toEqual(optionsOf(members))
        expect(rest.def.kind).toBe('never')
    })

    it('extracts a set by a set pattern whose element holds the element of the set', () => {
        const mixed = union([set(binary), string])
        const kept = extract(mixed, set(binary))
        const rest = exclude(mixed, set(binary))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<SetOver<typeof binary>>
        >()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<string>()
        expect(optionsOf(kept).map((one) => one.kind)).toEqual(['set'])
        expect(optionsOf(rest).map(kindName)).toEqual(['string'])
    })
})

/**
 * **A union pattern covers a part of the option, and the option fits where each part fits.** The
 * parts of the option are the join-prime terms of its normal form: a finite base splits into its
 * literals, and an object or a list splits at a union that sits at a field or at a position. A list
 * of a union is one part, because the list holds mixed lists. A refinement is one part, because
 * the host cannot read the predicate.
 */
describe('fits splits the option into its parts before it reads a union pattern', () => {
    const both = union([boolean(true), boolean(false)])
    const cell = (a: boolean, b: boolean) =>
        object({ a: boolean(a), b: boolean(b) })

    it('keeps the member whose base a union of every literal of the base covers', () => {
        const members = union([object({ k: boolean }), object({ n: number })])
        const kept = extract(members, object({ k: both }))
        expect(optionsOf(kept).map((one) => one.kind)).toEqual(['object'])
    })

    it('fits a base to the union of its literals', () => {
        expect(fits(termOf(boolean), termOf(both))).toBe(true)
    })

    it('fits an object at a field to the union of its literals at that field', () => {
        expect(
            fits(termOf(object({ k: boolean })), termOf(object({ k: both }))),
        ).toBe(true)
    })

    it('fits two boolean fields to the four combinations', () => {
        const four = union([
            cell(true, true),
            cell(true, false),
            cell(false, true),
            cell(false, false),
        ])
        expect(
            fits(termOf(object({ a: boolean, b: boolean })), termOf(four)),
        ).toBe(true)
        const three = union([
            cell(true, true),
            cell(true, false),
            cell(false, true),
        ])
        expect(
            fits(termOf(object({ a: boolean, b: boolean })), termOf(three)),
        ).toBe(false)
    })

    it('fits a tuple position to the union of its literals at that position', () => {
        const split = union([
            list(boolean(true), string),
            list(boolean(false), string),
        ])
        expect(fits(termOf(list(boolean, string)), termOf(split))).toBe(true)
    })

    it('fits an optional field to a union that holds its absent row in one option and its values in another', () => {
        const pet = object({ k: optional(string) })
        const split = union([
            object({ k: string }),
            object({ k: optional(number) }),
        ])
        expect(fits(termOf(pet), termOf(split))).toBe(true)
        // the absent row is a part, and no option here admits it
        const present = union([object({ k: string }), object({ k: number })])
        expect(fits(termOf(pet), termOf(present))).toBe(false)
    })

    it('does not fit a list of a base to the union of the lists of its literals, because the list holds mixed lists', () => {
        const split = union([array(boolean(true)), array(boolean(false))])
        expect(fits(termOf(array(boolean)), termOf(split))).toBe(false)
    })

    it('stops the split at 1024 parts and answers no fit past the limit, because the parts of an object are a product of its fields', () => {
        const fields = (n: number) =>
            Object.fromEntries(
                Array.from({ length: n }, (_, at) => [`f${at}`, boolean]),
            )
        const halves = union([
            object({ f0: boolean(true) }),
            object({ f0: boolean(false) }),
        ])
        // ten boolean fields are 2^10 = 1024 parts, which is the limit
        expect(fits(termOf(object(fields(10))), termOf(halves))).toBe(true)
        expect(fits(termOf(object(fields(11))), termOf(halves))).toBe(false)
    })

    it('fits a refinement of a base to the union of the literals of the base, because the refinement holds a part of the base', () => {
        const refined = refine(boolean, (v): v is boolean => v === true)
        expect(fits(termOf(refined), termOf(both))).toBe(true)
    })

    it('does not fit a refinement of a base to a literal of the base, because the predicate is opaque', () => {
        const refined = refine(boolean, (v): v is boolean => v === true)
        expect(fits(termOf(refined), termOf(boolean(true)))).toBe(false)
    })
})

/**
 * **A `held` part fits a pattern only where the two terms are one term.** The run time reads the
 * adapter, which is an opaque function, and the decoded type of the part says nothing about the
 * stored rows that the function relates. So the type answers no fit against a base, and keeps the
 * option in both slices where it cannot see the adapter.
 */
describe('the slice of a union that holds a caller adapter', () => {
    const tag = held(string, string, {
        encode: (v: string) => v,
        decode: (v: string) => v,
    })
    const mixed = union([object({ x: tag }), object({ x: number })])

    it('keeps the adapter option in the exclusion of a base, because the part fits no base', () => {
        const rest = exclude(mixed, object({ x: string }))
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof mixed>
        >()
        const kept: Decoded<typeof rest> = { x: 's' }
        expect(kept).toEqual({ x: 's' })
        expect(failed(rest.decode({ M: { x: { S: 's' } } }))).toBe(false)
        expect(failed(rest.decode({ M: { x: { N: '1' } } }))).toBe(false)
    })

    it('extracts no adapter option for a base pattern, and the type holds no value', () => {
        const kept = extract(mixed, object({ x: string }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(defOf(kept)).toEqual(never.def)
        expect(
            fits(termOf(object({ x: tag })), termOf(object({ x: string }))),
        ).toBe(false)
    })
})

describe('a pattern around an older reading is read as the plain pattern', () => {
    it('extracts the option with more keys, in the type and at run time', () => {
        const kept = extract(wider, aroundObject)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof dog>
        >()
        same(kept, extract(wider, plain))
        same(kept, union([dog]))
    })

    it('excludes the option with more keys, in the type and at run time', () => {
        const rest = exclude(wider, aroundObject)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof cat>
        >()
        same(rest, exclude(wider, plain))
        same(rest, union([cat]))
    })

    it('extracts and excludes the option that names the key and no other', () => {
        const kept = extract(equal, aroundObject)
        const rest = exclude(equal, aroundObject)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof dogKey>
        >()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof catKey>
        >()
        same(kept, union([dogKey]))
        same(rest, union([catKey]))
    })

    it('reads an older reading around a literal slot as it reads the plain slot', () => {
        const kept = extract(wider, aroundSlot)
        const rest = exclude(wider, aroundSlot)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof dog>
        >()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof cat>
        >()
        same(kept, union([dog]))
        same(rest, union([cat]))
    })

    it('fits an option with more keys, as the plain pattern does', () => {
        expect(fits(termOf(dog), termOf(aroundObject))).toBe(true)
        expect(fits(termOf(cat), termOf(aroundObject))).toBe(false)
        expect(fits(termOf(dog), termOf(plain))).toBe(true)
    })

    it('fits an older reading of one reader at its current form', () => {
        const wide = legacy({
            current: dog,
            older: held(binary, {
                encode: () => new Uint8Array(),
                decode: () => ({ kind: 'dog' as const, age: 1 }),
            }),
        })
        expect(fits(termOf(wide), termOf(wide))).toBe(true)
    })

    it('keeps an option that reads older forms through the same older reading, in the type and at run time', () => {
        const reader = held(binary, {
            encode: () => new Uint8Array(),
            decode: () => ({ kind: 'dog' as const, age: 1 }),
        })
        const wide = legacy({ current: dog, older: reader })
        const adopted = object({ tag: string('adopted'), pet: wide })
        const options = union([adopted, object({ tag: string('stray') })])
        const named = legacy({ current: dogKey, older: reader })
        const kept = extract(options, object({ pet: named }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof adopted>
        >()
        same(kept, union([adopted]))
    })
})

describe('A literal that is not one value pins nothing that the type can decide, so the slice keeps the member in the extraction and in the exclusion', () => {
    const dog = object({ kind: string('DOG') })

    const cat = object({ kind: string('CAT') })

    const pets = union([dog, cat])

    const either = 'DOG' as 'DOG' | 'CAT'

    const startsWithD = 'DUCK' as `D${string}`

    const spread = ['DOG'] as string[]

    const dogStored = { M: { kind: { S: 'DOG' } } }

    const catStored = { M: { kind: { S: 'CAT' } } }

    describe('a literal pattern that is not one value pins nothing that the type can decide', () => {
        it('keeps the member in the exclusion at a union of literals', () => {
            const rest = exclude(pets, object({ kind: string(either) }))
            expectTypeOf<Decoded<typeof cat>>().toMatchTypeOf<
                Decoded<typeof rest>
            >()
            expect(rest.decode(catStored)).toEqual({ kind: 'CAT' })
        })

        it('keeps the member in the exclusion at a template literal', () => {
            const rest = exclude(pets, object({ kind: string(startsWithD) }))
            expectTypeOf<Decoded<typeof dog>>().toMatchTypeOf<
                Decoded<typeof rest>
            >()
            expect(rest.decode(dogStored)).toEqual({ kind: 'DOG' })
        })

        it('keeps the member in the exclusion at a spread that is no tuple', () => {
            const rest = exclude(pets, object({ kind: string(...spread) }))
            expectTypeOf<Decoded<typeof cat>>().toMatchTypeOf<
                Decoded<typeof rest>
            >()
            expect(rest.decode(catStored)).toEqual({ kind: 'CAT' })
        })

        it('keeps the member in the exclusion at a union of numbers', () => {
            const one = object({ legs: number(4) })
            const two = object({ legs: number(2) })
            const legs = 4 as 4 | 2
            const rest = exclude(
                union([one, two]),
                object({ legs: number(legs) }),
            )
            expectTypeOf<Decoded<typeof two>>().toMatchTypeOf<
                Decoded<typeof rest>
            >()
            expect(rest.decode({ M: { legs: { N: '2' } } })).toEqual({
                legs: 2,
            })
        })

        it('keeps the member in the exclusion at a boolean', () => {
            const yes = object({ vaccinated: boolean(true) })
            const no = object({ vaccinated: boolean(false) })
            const flag = true as boolean
            const rest = exclude(
                union([yes, no]),
                object({ vaccinated: boolean(flag) }),
            )
            expectTypeOf<Decoded<typeof no>>().toMatchTypeOf<
                Decoded<typeof rest>
            >()
            expect(rest.decode({ M: { vaccinated: { BOOL: false } } })).toEqual(
                {
                    vaccinated: false,
                },
            )
        })

        it('keeps the member in the extraction, as the run time keeps it', () => {
            const kept = extract(pets, object({ kind: string(either) }))
            expectTypeOf<Decoded<typeof dog>>().toMatchTypeOf<
                Decoded<typeof kept>
            >()
            expect(kept.decode(dogStored)).toEqual({ kind: 'DOG' })
        })

        it('keeps in the extraction a member whose literal is not one value', () => {
            const wideDog = object({ kind: string(either) })
            const kept = extract(
                union([wideDog, cat]),
                object({ kind: string('DOG') }),
            )
            expectTypeOf<Decoded<typeof wideDog>>().toMatchTypeOf<
                Decoded<typeof kept>
            >()
            expect(kept.decode(dogStored)).toEqual({ kind: 'DOG' })
        })

        it('reads a literal that is one value exactly', () => {
            const rest = exclude(pets, object({ kind: string('DOG') }))
            const kept = extract(pets, object({ kind: string('DOG') }))
            expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
                Decoded<typeof cat>
            >()
            expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
                Decoded<typeof dog>
            >()
        })

        it('reads a boolean literal that is one value exactly', () => {
            const yes = object({ vaccinated: boolean(true) })
            const no = object({ vaccinated: boolean(false) })
            const rest = exclude(
                union([yes, no]),
                object({ vaccinated: boolean(true) }),
            )
            expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
                Decoded<typeof no>
            >()
        })

        it('meets a wide literal at the value that the other side pins', () => {
            const left = meet(string(either), string('DOG'))
            const right = meet(string('DOG'), string(either))
            expectTypeOf<Decoded<typeof left>>().toEqualTypeOf<'DOG'>()
            expectTypeOf<Decoded<typeof right>>().toEqualTypeOf<'DOG'>()
            expect(left.decode({ S: 'DOG' })).toBe('DOG')
            expect(right.decode({ S: 'DOG' })).toBe('DOG')
        })

        it('drops in the extraction a member that lies outside every value of the pattern', () => {
            const fish = object({ kind: string('FISH') })
            const kept = extract(
                union([fish, dog]),
                object({ kind: string(either) }),
            )
            expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
                Decoded<typeof dog>
            >()
            expect(kept.decode(dogStored)).toEqual({ kind: 'DOG' })
        })

        it('meets a wide literal and a literal that is not shared as never, in both orders', () => {
            const left = meet(string(either), string('FISH'))
            const right = meet(string('FISH'), string(either))
            expectTypeOf<Decoded<typeof left>>().toEqualTypeOf<never>()
            expectTypeOf<Decoded<typeof right>>().toEqualTypeOf<never>()
        })

        it('keeps in the extraction a member at a binary literal, as the run time keeps it', () => {
            const bytes = new Uint8Array([1])
            const chip = object({ chip: binary(bytes) })
            const legs = object({ chip: number(4) })
            const kept = extract(
                union([legs, chip]),
                object({ chip: binary(bytes) }),
            )
            expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
                Decoded<typeof chip>
            >()
        })

        it('keeps in the extraction a member at a numeral whose text is free', () => {
            const free = orThrow(DynamoNumber.from('1' as string))
            const one = object({
                legs: dynamoNumber(orThrow(DynamoNumber.from('1'))),
            })
            const two = object({
                legs: dynamoNumber(orThrow(DynamoNumber.from('2'))),
            })
            const kept = extract(
                union([one, two]),
                object({ legs: dynamoNumber(free) }),
            )
            expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
                Decoded<typeof one> | Decoded<typeof two>
            >()
        })

        it('refuses a member whose slot holds a value that a binary literal pattern lacks', () => {
            const bytes = new Uint8Array([1])
            const chipped = object({ chip: union([binary(bytes), nullValue]) })
            const named = object({ chip: string('none') })
            const kept = extract(
                union([chipped, named]),
                object({ chip: binary(bytes) }),
            )
            expectTypeOf<Decoded<typeof chipped>>().not.toMatchTypeOf<
                Decoded<typeof kept>
            >()
        })
    })
})
// a scope that the types refuse to bind by name, so the test reads each bound `ref` through an erased call
const bind = scope as unknown as <K extends string>(
    spec: Record<K, unknown>,
) => Record<K, AnyCodec>

describe('a bound ref reads as its target at the check of a slot', () => {
    it('a refinement behind a bound ref is the refusal of the refinement at the slot', () => {
        const S = bind({
            G: refine(
                string('a') as never,
                ((v: string): v is 'a' => v === 'a') as never,
            ),
            RG: ref('G'),
        })
        expect(slotRefusal('k', S.RG.def, new Set())).toBeDefined()
        expect(slotRefusal('k', S.RG.def, new Set())).toBe(
            slotRefusal('k', S.G.def, new Set()),
        )
    })
})
