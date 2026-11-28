/**
 * The type of a partial key ends where a component can be absent, and a key is optional in the codec exactly where it is optional in the entity.
 *
 * The type of a partial key ends where a component can be absent.
 *
 * With `allowPartial` the builder stops at the first component whose value is `undefined`, `null`
 * or `''`, and prints the components before it. A template literal prints `${undefined}` as
 * `"undefined"`, so a type that prints the absent value lists a key that no row holds. The type of a
 * partial key is the set of prefixes that the builder prints: the prefix before an absent component
 * is a member, and the continuation reads the value without the absent members. A transform with a
 * default never ends the prefix, because the default fills the absent value. A full key throws at an
 * absent value, and its type does not change.
 *
 * The type counts segments as the run time does. A key of no component has no text, so the type of that
 * print is `never`. A component that prints one empty segment is no prefix of no segment. A name that the call lacks has
 * the value `undefined`, so it ends the print as an absent component does. A component that is
 * never absent leaves no prefix before it.
 *
 *
 * A key is optional in the codec exactly where it is optional in the entity.
 *
 * `optional` reads a row with no attribute as a value with no key. `undefinable` reads it as a
 * value whose key holds `undefined`. Under `exactOptionalPropertyTypes` the two are two types, and
 * a value of one is no value of the other, so the short codec of an entry refuses a pair that
 * differs.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { CodecError, tableEntry } from '../../../Rotorise'
import { fill, item, object, optional, string, undefinable } from '../../codec'

type Species = 'CAT' | 'DOG'

type Breed = 'PUG' | 'LAB'

type Pet = {
    petId: string
    species: Species
    breed: Breed
    age: number
}

const Pets = tableEntry<Pet>()({ GSI1SK: ['species', 'breed', 'age'] })

const partial = { allowPartial: true } as const

/** The untyped builder: the run time builds the keys that the type must hold. */
const build = Pets.unsafeKey as unknown as (
    name: 'GSI1SK',
    item: object,
    config?: object,
) => unknown

it('gives the whole key where no component can be absent, because no prefix is a result', () => {
    type Plain = { id: string; species: Species; age: number }
    const E = tableEntry<Plain>()({ SK: ['species', 'age'] })
    const key = E.unsafeKey('SK', { species: 'CAT', age: 3 }, partial)
    expectTypeOf(key).toEqualTypeOf<'SPECIES#CAT#AGE#3'>()
    expect(key).toBe('SPECIES#CAT#AGE#3')
})

describe('the type of a partial key', () => {
    it('refuses a hole where a component that can be absent is absent and a later one is given, and the type states each prefix', () => {
        const call = () =>
            Pets.unsafeKey(
                'GSI1SK',
                {
                    species: 'CAT',
                    breed: undefined as Breed | undefined,
                    age: 3,
                },
                partial,
            )
        expectTypeOf(call).returns.toEqualTypeOf<
            | 'SPECIES#CAT'
            | 'SPECIES#CAT#BREED#PUG#AGE#3'
            | 'SPECIES#CAT#BREED#LAB#AGE#3'
        >()
        expect(call).toThrow(/would drop 'age'/)
    })

    it('holds each key that the run time builds, so the type is never narrower than the run time', () => {
        type Keys = ReturnType<
            typeof Pets.key<
                'GSI1SK',
                typeof partial,
                { species: 'CAT'; breed: Breed | undefined; age: 3 | undefined }
            >
        >
        const built: readonly (readonly [object, Keys])[] = [
            [{ species: 'CAT' }, 'SPECIES#CAT'],
            [{ species: 'CAT', breed: null }, 'SPECIES#CAT'],
            [{ species: 'CAT', breed: '' }, 'SPECIES#CAT'],
            [
                { species: 'CAT', breed: 'PUG', age: 3 },
                'SPECIES#CAT#BREED#PUG#AGE#3',
            ],
            [{ species: 'CAT', breed: 'LAB' }, 'SPECIES#CAT#BREED#LAB'],
        ]
        for (const [item, expected] of built) {
            expect(build('GSI1SK', item, partial)).toBe(expected)
        }
    })

    it("ends at a component of the type `null` or `''` as it ends at `undefined`", () => {
        type Nullable = { id: string; breed: Breed; size: 'S' | 'L' | '' }
        const Kennels = tableEntry<Nullable>()({ SK: ['breed', 'size'] })
        const key = Kennels.unsafeKey(
            'SK',
            { breed: 'PUG', size: 'S' as 'S' | 'L' | '' },
            partial,
        )
        expectTypeOf(key).toEqualTypeOf<
            'BREED#PUG' | 'BREED#PUG#SIZE#S' | 'BREED#PUG#SIZE#L'
        >()
        expect(
            Kennels.unsafeKey('SK', { breed: 'PUG', size: '' }, partial),
        ).toBe('BREED#PUG')
        expect(
            Kennels.unsafeKey(
                'SK',
                { breed: 'PUG', size: null as never },
                partial,
            ),
        ).toBe('BREED#PUG')
    })

    it('keeps the type of a full key, which throws at an absent value', () => {
        const key = Pets.unsafeKey('GSI1SK', {
            species: 'CAT',
            breed: 'PUG',
            age: 3,
        })
        expectTypeOf(key).toEqualTypeOf<'SPECIES#CAT#BREED#PUG#AGE#3'>()
        expect(() => build('GSI1SK', { species: 'CAT', age: 3 })).toThrow(
            /not found/,
        )
    })
})

describe('the type of a partial key, where a component has a default or a transform', () => {
    type Stay = {
        petId: string
        species: Species
        nickname?: string
        owner: string
    }
    const Stays = tableEntry<Stay>()({
        WITH_DEFAULT: [
            'species',
            {
                at: 'nickname',
                value: (x: string | undefined) => (x ?? '').toUpperCase(),
                default: 'NONE',
            },
        ],
        NO_DEFAULT: ['species', { at: 'owner', value: (x: string) => `o${x}` }],
    })

    it('never ends the prefix at a component with a default, because the default fills the absent value', () => {
        const key = Stays.unsafeKey('WITH_DEFAULT', { species: 'CAT' }, partial)
        expect(key).toBe('SPECIES#CAT#NICKNAME#NONE')
        const member: typeof key = 'SPECIES#CAT#NICKNAME#NONE'
        expect(member).toBe(key)
    })

    it('ends the prefix at a transform with no default where the input is absent, and the type holds the prefix', () => {
        const key = Stays.unsafeKey(
            'NO_DEFAULT',
            { species: 'CAT', owner: undefined as string | undefined },
            partial,
        )
        expect(key).toBe('SPECIES#CAT')
        const member: typeof key = 'SPECIES#CAT'
        expect(member).toBe(key)
    })

    it('ends the prefix at a transform with no default where the call lacks the name', () => {
        const key = Stays.unsafeKey('NO_DEFAULT', { species: 'CAT' }, partial)
        expectTypeOf(key).toEqualTypeOf<'SPECIES#CAT'>()
        expect(key).toBe('SPECIES#CAT')
    })
})

describe('the type of a partial key, where a component reads a path or sits in an arm of a match', () => {
    type Visit = {
        petId: string
        species: Species
        vaccine: { vet: 'ALICE' | 'BOB'; dose: number }
    }
    const Visits = tableEntry<Visit>()({
        SK: [
            'species',
            { at: ['vaccine', 'vet'] },
            { at: ['vaccine', 'dose'] },
        ],
    })

    it('ends at a path component that can be absent', () => {
        const call = () =>
            Visits.unsafeKey(
                'SK',
                {
                    species: 'CAT',
                    vaccine: {
                        dose: 2,
                        vet: undefined as 'ALICE' | 'BOB' | undefined,
                    },
                },
                partial,
            )
        expectTypeOf(call).returns.toEqualTypeOf<
            | 'SPECIES#CAT'
            | 'SPECIES#CAT#VET#ALICE#DOSE#2'
            | 'SPECIES#CAT#VET#BOB#DOSE#2'
        >()
        expect(call).toThrow(/would drop 'vaccine.dose'/)
    })

    it('ends the print at a path component that the call lacks', () => {
        const given: { species: 'CAT' } = { species: 'CAT' }
        const key = Visits.unsafeKey('SK', given, partial)
        expectTypeOf(key).toEqualTypeOf<'SPECIES#CAT'>()
        expect(key).toBe('SPECIES#CAT')
    })

    type Listing =
        | { kind: 'KENNEL'; id: string; breed: Breed; age: number }
        | { kind: 'FOSTER'; id: string; age: number }
    const Listings = tableEntry<Listing>()({
        PK: ['id'],
        SK: {
            discriminator: 'kind',
            spec: { KENNEL: ['age', 'breed'], FOSTER: ['age'] },
        },
    })

    it('ends at a component of an arm of a nested match', () => {
        const key = Listings.unsafeKey(
            'SK',
            { kind: 'KENNEL', age: 3, breed: undefined as Breed | undefined },
            partial,
        )
        expectTypeOf(key).toEqualTypeOf<
            'AGE#3' | 'AGE#3#BREED#PUG' | 'AGE#3#BREED#LAB'
        >()
        expect(key).toBe('AGE#3')
    })
})

describe('the components that a call of key must give', () => {
    const full = { species: 'CAT', breed: 'PUG', age: 3 } as const
    const shallow = { species: 'CAT', breed: 'PUG' } as const

    it('refuses a call that lacks a component with no default, in the type and at run time', () => {
        {
            const refused: unknown = // @ts-expect-error the component `age` has no default, so a full key needs it
                Pets.key('GSI1SK', { species: 'CAT', breed: 'PUG' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Attribute age not found/)
        }
        {
            const refused: unknown = Pets.key(
                'GSI1SK',
                // @ts-expect-error a depth of three keeps the component `age`, which has no default
                { species: 'CAT', breed: 'PUG' },
                { depth: 3 },
            )
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Attribute age not found/)
        }
        expect(Pets.unsafeKey('GSI1SK', full)).toBe(
            'SPECIES#CAT#BREED#PUG#AGE#3',
        )
    })

    it('keeps the requirement of a full key with `enforceBoundary` alone', () => {
        {
            const refused: unknown = // @ts-expect-error `enforceBoundary` does not remove the component `age`
                Pets.key('GSI1SK', shallow, { enforceBoundary: true })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Attribute age not found/)
        }
        expect(Pets.unsafeKey('GSI1SK', full, { enforceBoundary: true })).toBe(
            'SPECIES#CAT#BREED#PUG#AGE#3',
        )
    })

    type Stay = {
        petId: string
        species: Species
        nickname?: string
        age: number
    }
    const Stays = tableEntry<Stay>()({
        SK: [
            'species',
            {
                at: 'nickname',
                value: (x: string | undefined) => (x ?? '').toUpperCase(),
                default: 'NONE',
            },
            'age',
        ],
    })

    it('makes a component with a default optional, with no depth and inside a depth, and the key prints the default', () => {
        expect(Stays.unsafeKey('SK', { species: 'CAT', age: 3 })).toBe(
            'SPECIES#CAT#NICKNAME#NONE#AGE#3',
        )
        expect(
            Stays.unsafeKey('SK', { species: 'CAT', age: 3 }, { depth: 3 }),
        ).toBe('SPECIES#CAT#NICKNAME#NONE#AGE#3')
        {
            const refused: unknown = // @ts-expect-error the component `age` has no default, even beside a component with one
                Stays.key('SK', { species: 'CAT' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Attribute age not found/)
        }
    })

    type Shelter =
        | { kind: 'KENNEL'; age: number; nickname?: string }
        | { kind: 'CATTERY'; id: string }
    const Shelters = tableEntry<Shelter>()({
        SK: {
            discriminator: 'kind',
            spec: {
                KENNEL: [
                    'age',
                    {
                        at: 'nickname',
                        value: (x: string | undefined) =>
                            (x ?? '').toUpperCase(),
                        default: 'NONE',
                    },
                ],
                CATTERY: ['id'],
            },
        },
    })

    it('gives an arm of a match the same two facts: a component with no default is required, and a component with a default is optional', () => {
        expect(Shelters.unsafeKey('SK', { kind: 'KENNEL', age: 3 })).toBe(
            'AGE#3#NICKNAME#NONE',
        )
        {
            const refused: unknown = // @ts-expect-error the component `age` of the arm KENNEL has no default
                Shelters.key('SK', { kind: 'KENNEL' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Attribute age not found/)
        }
    })

    type Visit = {
        species: Species
        vaccine: { vet: 'ALICE' | 'BOB'; dose?: number }
    }
    const Visits = tableEntry<Visit>()({
        SK: [
            'species',
            { at: ['vaccine', 'vet'] },
            {
                at: ['vaccine', 'dose'],
                value: (x: number | undefined) => String(x ?? 0),
                default: 0,
            },
        ],
    })

    it('gives a component at a path the same two facts', () => {
        expect(
            Visits.unsafeKey('SK', {
                species: 'CAT',
                vaccine: { vet: 'ALICE' },
            }),
        ).toBe('SPECIES#CAT#VET#ALICE#DOSE#0')
        {
            const refused: unknown = // @ts-expect-error the component `vaccine.vet` has no default
                Visits.key('SK', { species: 'CAT' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /Attribute vaccine\.vet not found/,
                )
        }
    })
})

describe('the type of a partial key reads the components that the call lacks', () => {
    it('ends the print at the first component that the call lacks, and holds no later slot', () => {
        const given: { species: 'CAT' } = { species: 'CAT' }
        const key = Pets.unsafeKey('GSI1SK', given, partial)
        expectTypeOf(key).toEqualTypeOf<'SPECIES#CAT'>()
        expect(key).toBe('SPECIES#CAT')
    })

    it('ends the print at the component after the last that the call gives', () => {
        const given: { species: 'CAT'; breed: 'PUG' } = {
            species: 'CAT',
            breed: 'PUG',
        }
        const key = Pets.unsafeKey('GSI1SK', given, partial)
        expectTypeOf(key).toEqualTypeOf<'SPECIES#CAT#BREED#PUG'>()
        expect(key).toBe('SPECIES#CAT#BREED#PUG')
    })

    it('adds the tag of the component that the call lacks and the boundary after the print that stops at it', () => {
        const given: { species: 'CAT' } = { species: 'CAT' }
        const key = Pets.unsafeKey('GSI1SK', given, {
            allowPartial: true,
            enforceBoundary: true,
        })
        expectTypeOf(key).toEqualTypeOf<'SPECIES#CAT#BREED#'>()
        expect(key).toBe('SPECIES#CAT#BREED#')
    })
})

describe('the type of a partial key holds no empty text where the first component can be absent', () => {
    type Placed = { shelterId: string; petId: string }
    const Shelters = tableEntry<Placed>()({ SK: ['shelterId', 'petId'] })
    const unnamed: Placed = { shelterId: '', petId: 'p1' }
    const named: Placed = { shelterId: 's', petId: 'p1' }

    it('holds no empty text in the type, and the run time refuses a hole where the first value is empty and the second is given', () => {
        const call = () => Shelters.unsafeKey('SK', unnamed, partial)
        expectTypeOf(call).returns.toEqualTypeOf<
            `SHELTERID#${string}` | `SHELTERID#${string}#PETID#${string}`
        >()
        expect(call).toThrow(/would drop 'petId'/)
        expect(Shelters.unsafeKey('SK', named, partial)).toBe(
            'SHELTERID#s#PETID#p1',
        )
    })

    it('refuses the same hole with the boundary, and the type states the closed prefixes', () => {
        const call = () =>
            Shelters.unsafeKey('SK', unnamed, {
                allowPartial: true,
                enforceBoundary: true,
            })
        expectTypeOf(call).returns.toEqualTypeOf<
            | 'SHELTERID#'
            | `SHELTERID#${string}#PETID#`
            | `SHELTERID#${string}#PETID#${string}`
        >()
        expect(call).toThrow(/would drop 'petId'/)
    })

    it('refuses a hole where the first value is the literal empty text, and the type has no success value', () => {
        type Blank = { shelterId: ''; petId: string }
        const Blanks = tableEntry<Blank>()({ SK: ['shelterId', 'petId'] })
        const blank: Blank = { shelterId: '', petId: 'p1' }
        const call = () => Blanks.unsafeKey('SK', blank, partial)
        expectTypeOf(call).returns.toEqualTypeOf<never>()
        expect(call).toThrow(/would drop 'petId'/)
    })
})

describe('the type of a partial key, where a component is in the case that it can be absent', () => {
    it('states each prefix for a component in the middle that can be absent, and the run time refuses the hole and gives the full key', () => {
        type Held = { species: 'CAT'; breed: 'PUG'; age: 3 }
        const Helds = tableEntry<Held>()({
            GSI1SK: ['species', 'breed', 'age'],
        })
        type Given = { species: 'CAT'; breed: 'PUG' | undefined; age: 3 }
        const without: Given = { species: 'CAT', breed: undefined, age: 3 }
        const withBreed: Given = { species: 'CAT', breed: 'PUG', age: 3 }
        const first = () => Helds.unsafeKey('GSI1SK', without, partial)
        const second = Helds.unsafeKey('GSI1SK', withBreed, partial)
        expectTypeOf(first).returns.toEqualTypeOf<
            'SPECIES#CAT' | 'SPECIES#CAT#BREED#PUG#AGE#3'
        >()
        expectTypeOf(second).toEqualTypeOf<ReturnType<typeof first>>()
        expect(first).toThrow(/would drop 'age'/)
        expect(second).toBe('SPECIES#CAT#BREED#PUG#AGE#3')
    })

    it('ends the print before a plain component of the type `S | empty`, because the empty text is absent', () => {
        type Either = { shelterId: 'S' | ''; petId: 'p' }
        const Eithers = tableEntry<Either>()({ SK: ['shelterId', 'petId'] })
        const empty: Either = { shelterId: '', petId: 'p' }
        const present: Either = { shelterId: 'S', petId: 'p' }
        const first = () => Eithers.unsafeKey('SK', empty, partial)
        expectTypeOf(first).returns.toEqualTypeOf<'SHELTERID#S#PETID#p'>()
        expect(first).toThrow(/would drop 'petId'/)
        expect(Eithers.unsafeKey('SK', present, partial)).toBe(
            'SHELTERID#S#PETID#p',
        )
    })

    it('never ends the print before a transform of the type `S | empty`, because the transform prints the empty text', () => {
        type Either = { shelterId: 'S' | ''; petId: 'p' }
        const Eithers = tableEntry<Either>()({
            SK: [
                { at: 'shelterId', value: (value: 'S' | '') => value },
                'petId',
            ],
        })
        const empty: Either = { shelterId: '', petId: 'p' }
        const present: Either = { shelterId: 'S', petId: 'p' }
        const first = Eithers.unsafeKey('SK', empty, partial)
        expectTypeOf(first).toEqualTypeOf<
            'SHELTERID#S#PETID#p' | 'SHELTERID##PETID#p'
        >()
        expect(first).toBe('SHELTERID##PETID#p')
        expect(Eithers.unsafeKey('SK', present, partial)).toBe(
            'SHELTERID#S#PETID#p',
        )
    })

    it('never ends the print before a transform with a default on an optional attribute, because the default fills the value', () => {
        type Named = { species: 'CAT'; nickname?: string }
        const Names = tableEntry<Named>()({
            SK: [
                'species',
                {
                    at: 'nickname',
                    value: (x: string | undefined) => (x ?? '').toUpperCase(),
                    default: 'NONE',
                },
            ],
        })
        const absent: Named = { species: 'CAT' }
        const present: Named = { species: 'CAT', nickname: 'rex' }
        const first = Names.unsafeKey('SK', absent, partial)
        expectTypeOf(first).toEqualTypeOf<`SPECIES#CAT#NICKNAME#${string}`>()
        expect(first).toBe('SPECIES#CAT#NICKNAME#NONE')
        expect(Names.unsafeKey('SK', present, partial)).toBe(
            'SPECIES#CAT#NICKNAME#REX',
        )
    })

    it('ends the print before a path component of the type `S | empty`, because the empty text is absent', () => {
        type Placed = { shelter: { code: 'S' | '' }; petId: 'p' }
        const Places = tableEntry<Placed>()({
            SK: [{ at: ['shelter', 'code'] }, 'petId'],
        })
        const empty: Placed = { shelter: { code: '' }, petId: 'p' }
        const present: Placed = { shelter: { code: 'S' }, petId: 'p' }
        const first = () => Places.unsafeKey('SK', empty, partial)
        expectTypeOf(first).returns.toEqualTypeOf<'CODE#S#PETID#p'>()
        expect(first).toThrow(/would drop 'petId'/)
        expect(Places.unsafeKey('SK', present, partial)).toBe('CODE#S#PETID#p')
    })

    it('ends the print before a path component with a tag of the type `S | empty`, because the empty text is absent', () => {
        type Placed = { shelter: { code: 'S' | '' }; petId: 'p' }
        const Places = tableEntry<Placed>()({
            SK: [{ at: ['shelter', 'code'], tag: 'AT' }, 'petId'],
        })
        const empty: Placed = { shelter: { code: '' }, petId: 'p' }
        const present: Placed = { shelter: { code: 'S' }, petId: 'p' }
        const first = () => Places.unsafeKey('SK', empty, partial)
        expectTypeOf(first).returns.toEqualTypeOf<'AT#S#PETID#p'>()
        expect(first).toThrow(/would drop 'petId'/)
        expect(Places.unsafeKey('SK', present, partial)).toBe('AT#S#PETID#p')
    })

    it('never ends the print before a transform of a path of the type `S | empty`, because the transform prints the empty text', () => {
        type Placed = { shelter: { code: 'S' | '' }; petId: 'p' }
        const Places = tableEntry<Placed>()({
            SK: [
                { at: ['shelter', 'code'], value: (value: 'S' | '') => value },
                'petId',
            ],
        })
        const empty: Placed = { shelter: { code: '' }, petId: 'p' }
        const present: Placed = { shelter: { code: 'S' }, petId: 'p' }
        const first = Places.unsafeKey('SK', empty, partial)
        expectTypeOf(first).toEqualTypeOf<'CODE#S#PETID#p' | 'CODE##PETID#p'>()
        expect(first).toBe('CODE##PETID#p')
        expect(Places.unsafeKey('SK', present, partial)).toBe('CODE#S#PETID#p')
    })
})

describe('the type of a partial key after a component that is present', () => {
    const species = 'CAT' as const

    it('ends the print at a last component of the literal empty text, because the empty text is absent', () => {
        type Held = { shelterId: 'S'; petId: '' }
        const Helds = tableEntry<Held>()({ SK: ['shelterId', 'petId'] })
        const held: Held = { shelterId: 'S', petId: '' }
        const call = Helds.unsafeKey('SK', held, partial)
        expectTypeOf(call).toEqualTypeOf<'SHELTERID#S'>()
        expect(call).toBe('SHELTERID#S')
    })

    it('keeps the prefix before a plain path component of the type `S | empty`, and the run time refuses the hole', () => {
        type Placed = {
            species: 'CAT'
            shelter: { code: 'S' | '' }
            petId: 'p'
        }
        const Places = tableEntry<Placed>()({
            SK: ['species', { at: ['shelter', 'code'] }, 'petId'],
        })
        const empty: Placed = { species, shelter: { code: '' }, petId: 'p' }
        const first = () => Places.unsafeKey('SK', empty, partial)
        expectTypeOf(first).returns.toEqualTypeOf<
            'SPECIES#CAT' | 'SPECIES#CAT#CODE#S#PETID#p'
        >()
        expect(first).toThrow(/would drop 'petId'/)
    })

    it('keeps the prefix before a tagged path component of the type `S | empty`, and the run time refuses the hole', () => {
        type Placed = {
            species: 'CAT'
            shelter: { code: 'S' | '' }
            petId: 'p'
        }
        const Places = tableEntry<Placed>()({
            SK: ['species', { at: ['shelter', 'code'], tag: 'AT' }, 'petId'],
        })
        const empty: Placed = { species, shelter: { code: '' }, petId: 'p' }
        const first = () => Places.unsafeKey('SK', empty, partial)
        expectTypeOf(first).returns.toEqualTypeOf<
            'SPECIES#CAT' | 'SPECIES#CAT#AT#S#PETID#p'
        >()
        expect(first).toThrow(/would drop 'petId'/)
    })

    it('prints the empty text of a transform of a path after a component that is present', () => {
        type Placed = {
            species: 'CAT'
            shelter: { code: 'S' | '' }
            petId: 'p'
        }
        const Places = tableEntry<Placed>()({
            SK: [
                'species',
                { at: ['shelter', 'code'], value: (value: 'S' | '') => value },
                'petId',
            ],
        })
        const empty: Placed = { species, shelter: { code: '' }, petId: 'p' }
        const first = Places.unsafeKey('SK', empty, partial)
        expectTypeOf(first).toEqualTypeOf<
            'SPECIES#CAT#CODE#S#PETID#p' | 'SPECIES#CAT#CODE##PETID#p'
        >()
        expect(first).toBe('SPECIES#CAT#CODE##PETID#p')
    })
})

describe('the optionality of a key in a short codec', () => {
    it('refuses undefinable where the entity key is optional, because the read holds the key', () => {
        type Owner = { petId: string; nick?: string }
        const Owners = tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                // @ts-expect-error the entity may lack `nick`, and the codec always holds the key
                codec: item(
                    object({
                        petId: string,
                        nick: undefinable(string),
                    }),
                ),
            },
        )
        const read = Owners.unsafeFromItem({ petId: { S: 'p1' } } as never)
        expect(Object.hasOwn(read, 'nick')).toBe(true)
    })

    it('refuses optional where the entity key is required, because the read lacks the key', () => {
        type Owner = { petId: string; nick: string | undefined }
        const Owners = tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                // @ts-expect-error the entity holds `nick`, and the codec may lack the key
                codec: item(
                    object({
                        petId: string,
                        nick: optional(string),
                    }),
                ),
            },
        )
        const read = Owners.unsafeFromItem({ petId: { S: 'p1' } } as never)
        expect(Object.hasOwn(read, 'nick')).toBe(false)
    })

    it('admits each mark where the entity states the same optionality', () => {
        type Optional = { petId: string; nick?: string }
        type Undefinable = { petId: string; nick: string | undefined }
        const Optionals = tableEntry<Optional>()(
            { PK: ['petId'] },
            { codec: item(object({ petId: string, nick: optional(string) })) },
        )
        const Undefinables = tableEntry<Undefinable>()(
            { PK: ['petId'] },
            {
                codec: item(
                    object({ petId: string, nick: undefinable(string) }),
                ),
            },
        )
        const row = { petId: { S: 'p1' } } as never
        // each mark reads a row with no attribute as the entity states it
        expect(Object.hasOwn(Optionals.unsafeFromItem(row), 'nick')).toBe(false)
        expect(Object.hasOwn(Undefinables.unsafeFromItem(row), 'nick')).toBe(
            true,
        )
    })
})

describe('a row written before a field existed', () => {
    const row = { petId: { S: 'p1' } } as never

    it('round-trips where the field is optional, because encode writes no attribute for it', () => {
        const Pet = item(object({ petId: string, name: optional(string) }))
        expect(Pet.unsafeEncode(Pet.unsafeDecode(row))).toEqual(row)
    })

    it('is refused where the field is required', () => {
        const Pet = item(object({ petId: string, name: string }))
        expect(Pet.decode(row)).toBeInstanceOf(CodecError)
    })

    it('decodes to the default where the field is fill, so encode writes the default and is not the identity', () => {
        const Pet = item(object({ petId: string, name: fill(string, 'none') }))
        expect(Pet.unsafeEncode(Pet.unsafeDecode(row))).toEqual({
            petId: { S: 'p1' },
            name: { S: 'none' },
        })
    })
})
