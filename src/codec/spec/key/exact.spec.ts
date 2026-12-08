/**
 * The type of an item and of a change compares the names and the values of the input against the member that the value chooses.
 *
 * `toEntry` and `keyUpdates` check the names and the values of the input, and the type refuses the
 * input that is wrong.
 *
 * `toEntry` reads each attribute of the entity, so a text where the entity holds a number prints a
 * key that `toItem` never writes. `keyUpdates` reads a change by the names of the entity, and a
 * name that the entity does not hold is read as a dotted path by one reader and as an attribute by
 * another. The refusal lands on the input, so the wrong call does not compile.
 *
 * `Exact` compares the names at the top level only. A name in excess below an object compiles, and
 * no test here pins that case.
 *
 *
 * A candidate is compared with the members of a union that it can be, and a name of another member is refused.
 *
 * The members that the candidate can be are found by the intersection of each member with the
 * candidate. An intersection of two objects with disjoint unit types at one property reduces to
 * `never`, so a member whose literal no literal of the candidate shares is not a member of the
 * candidate. The name that only that member holds is refused. A literal that the member holds as an
 * optional name, a number, a boolean, a union of literals, `null` and a name below an object follow
 * the same rule.
 *
 *
 * The type of an item and of a change compares the names of an element of a list.
 *
 * `toEntry` and `keyUpdates` refuse an extra name in an element of a list at run time, because the
 * codec refuses the element. The type states the same rule: an element of a list, of a readonly list,
 * of a tuple and of a list in a list holds the names of the shape, and no other. A list of a
 * primitive holds no name, so it stays accepted.
 *
 *
 * The type compares an object of a union against the member that the value chooses.
 *
 * The codec of a union writes a member that admits the value, and such a member holds the literal of
 * the value at each name where the member holds a literal. So `toEntry` and `keyUpdates` refuse at run
 * time a name that only another member holds. The type states the same rule: a member that the value
 * contradicts at a literal name is no candidate. A union that holds no literal name chooses every member.
 */

import { describe, expect, it } from 'vitest'
import { tableEntry } from '../../../Rotorise'
import {
    array,
    CodecError,
    discriminatedUnion,
    item,
    item as itemOf,
    number,
    object,
    optional,
    string,
    union,
} from '../../codec'

type Pet = { petId: string; age: number; nick?: string }

const Pets = tableEntry<Pet>()({ PK: ['petId'], GSI1SK: 'age' })

type Visit = {
    id: string
    owner: { name: string; age: number }
}

const Visits = tableEntry<Visit>()({ PK: ['id'] })

const Coded = tableEntry<Pet>()(
    { PK: ['petId'] },
    {
        codec: itemOf(
            object({ petId: string, age: number, nick: optional(string) }),
        ),
    },
)

type Dog = { kind: 'dog'; petId: string; bark: string }

type Cat = { kind: 'cat'; petId: string; lives: number }

const Animals = tableEntry<Dog | Cat>()({ PK: ['petId'] })

type Owned = {
    petId: string
    note: string
    owner: { name: string; nick: string }
}

const Owned = tableEntry<Owned>()({
    PK: ['petId'],
    GSI1PK: [{ at: ['owner', 'name'] }],
})

// `ExactDeep` keeps the members of a union that the candidate can be. A name of another member is
// refused where an intersection of the two objects, with disjoint unit types at one property,
// reduces to `never`. Each compiler of the matrix must give each refusal.
type ChosenA = { k: 'a'; x?: number } | { k: 'b'; y?: number }

const chosenA = tableEntry<ChosenA>()({})

const chosenAKept = chosenA.unsafeToEntry({ k: 'a', x: 1 })

// @ts-expect-error y belongs to the other member
const chosenARefused = chosenA.unsafeToEntry({ k: 'a', y: 1 })

type ChosenB = { t?: 'x'; p: string } | { t?: 'y'; q: string }

const chosenB = tableEntry<ChosenB>()({})

const chosenBKept = chosenB.unsafeToEntry({ t: 'y', q: 'q' })

// @ts-expect-error p belongs to the member whose optional literal contradicts
const chosenBRefused = chosenB.unsafeToEntry({ t: 'y', p: 'p', q: 'q' })

// @ts-expect-error p belongs to the member whose optional literal contradicts
const chosenBOnly = chosenB.unsafeToEntry({ t: 'y', p: 'p' })

type ChosenC = { n: 1; p: string } | { n: 2; q: string }

const chosenC = tableEntry<ChosenC>()({})

// @ts-expect-error p belongs to the member of the other number
const chosenCRefused = chosenC.unsafeToEntry({ n: 2, p: 'p' })

type ChosenD = { f: true; p: string } | { f: false; q: string }

const chosenD = tableEntry<ChosenD>()({})

// @ts-expect-error p belongs to the member of the other boolean
const chosenDRefused = chosenD.unsafeToEntry({ f: false, p: 'p' })

type ChosenE = { m: 'a' | 'b'; p: string } | { m: 'c'; q: string }

const chosenE = tableEntry<ChosenE>()({})

const chosenEKept = chosenE.unsafeToEntry({ m: 'a', p: 'p' })

// @ts-expect-error p belongs to the member of the other literal
const chosenERefused = chosenE.unsafeToEntry({ m: 'c', p: 'p' })

type ChosenF = { z: null; p: string } | { z: 'x'; q: string }

const chosenF = tableEntry<ChosenF>()({})

// @ts-expect-error p belongs to the member that holds null
const chosenFRefused = chosenF.unsafeToEntry({ z: 'x', p: 'p' })

type ChosenG = { r: { s: 'a'; p: string } | { s: 'b'; q: string } }

const chosenG = tableEntry<ChosenG>()({})

const chosenGKept = chosenG.unsafeToEntry({ r: { s: 'a', p: 'p' } })

// @ts-expect-error q belongs to the member of the other literal, below a name
const chosenGRefused = chosenG.unsafeToEntry({ r: { s: 'a', q: 'q' } })

describe('toEntry refuses an item whose value or name is wrong', () => {
    it('accepts an item that holds each name with the type of the entity', () => {
        expect(Pets.unsafeToEntry({ petId: 'p', age: 3 }).PK).toBe('PETID#p')
        expect(
            Animals.unsafeToEntry({ kind: 'cat', petId: 'p', lives: 9 }).PK,
        ).toBe('PETID#p')
    })

    it('refuses a text where the entity holds a number', () => {
        const refused = () =>
            // @ts-expect-error the type of the value is wrong
            Pets.unsafeToEntry({ petId: 'p', age: '3' })
        void refused
    })

    it('refuses an item that lacks a name of the entity', () => {
        const refused = () =>
            // @ts-expect-error the name age is missing
            Pets.unsafeToEntry({ petId: 'p' })
        void refused
    })

    it('refuses a wrong value below an object', () => {
        const refused = () =>
            Visits.unsafeToEntry({
                id: 'v',
                // @ts-expect-error the type of the value below the object is wrong
                owner: { name: 'a', age: '1' },
            })
        void refused
    })

    it('refuses a missing name below an object', () => {
        const refused = () =>
            Visits.unsafeToEntry({
                id: 'v',
                // @ts-expect-error the name age is missing below the object
                owner: { name: 'a' },
            })
        void refused
    })

    it('refuses a name in excess below an object that a union with a text admits', () => {
        type Tagged = { id: string; tag: string | { label: string } }
        const Tags = tableEntry<Tagged>()({ PK: ['id'] })
        expect(Tags.unsafeToEntry({ id: 't', tag: { label: 'l' } }).PK).toBe(
            'ID#t',
        )
        const refused = () =>
            Tags.unsafeToEntry({
                id: 't',
                // @ts-expect-error the object of the union holds label only
                tag: { label: 'l', other: 2 },
            })
        void refused
    })

    it('accepts any object at a name that the entity types as unknown', () => {
        type Note = { id: string; meta: unknown }
        const Notes = tableEntry<Note>()({ PK: ['id'] })
        expect(Notes.unsafeToEntry({ id: 'n', meta: { any: 1 } }).PK).toBe(
            'ID#n',
        )
    })

    it('refuses a wrong value at an entry with a codec', () => {
        const refused = () =>
            // @ts-expect-error the type of the value is wrong
            Coded.unsafeToEntry({ petId: 'p', age: '3' })
        void refused
    })

    it('refuses a missing name at an entry with a codec', () => {
        const refused = () =>
            // @ts-expect-error the name age is missing
            Coded.unsafeToEntry({ petId: 'p' })
        void refused
    })

    it('refuses a member of a union entity that lacks a name of that member', () => {
        const refused = () =>
            // @ts-expect-error the name bark is missing from the dog
            Animals.unsafeToEntry({ kind: 'dog', petId: 'p' })
        void refused
    })
})

describe('keyUpdates refuses a change with a name that the entity does not hold', () => {
    it('accepts a change that holds the names of the entity', () => {
        expect(Owned.unsafeKeyUpdates({ note: 'n' }).set).toEqual({})
    })

    it('refuses a dotted name that the entity does not hold, alone, as the weak type of the change already refuses', () => {
        const refused = () =>
            // @ts-expect-error the entity holds owner, and owner.nick is no attribute
            Owned.unsafeKeyUpdates({ 'owner.nick': 'bob' })
        void refused
    })

    it('accepts the object that holds the path of a key, beside a name that the entity holds', () => {
        expect(
            Owned.unsafeKeyUpdates({
                note: 'n',
                owner: { name: 'bob', nick: 'b' },
            }),
        ).toEqual({ set: { GSI1PK: { S: 'NAME#bob' } }, remove: [] })
    })

    it('refuses a name that no member of a union entity holds', () => {
        const refused = () =>
            // @ts-expect-error no member of the union holds the name legs
            Animals.unsafeKeyUpdates({ kind: 'dog', legs: 4 })
        void refused
    })
})

describe('a name of another member of a union is refused where the member cannot be the candidate', () => {
    it('keeps each call that a member admits', () => {
        expect(chosenAKept).toEqual({ k: 'a', x: 1 })
        expect(chosenBKept).toEqual({ t: 'y', q: 'q' })
        expect(chosenEKept).toEqual({ m: 'a', p: 'p' })
        expect(chosenGKept).toEqual({ r: { s: 'a', p: 'p' } })
    })

    it('refuses a name of the other member, in each kind of literal', () => {
        const refused = [
            chosenARefused,
            chosenBRefused,
            chosenBOnly,
            chosenCRefused,
            chosenDRefused,
            chosenERefused,
            chosenFRefused,
            chosenGRefused,
        ]
        expect(refused).toHaveLength(8)
    })
})

describe('The type of an item and of a change compares the names of an element of a list', () => {
    type Pet = {
        petId: string
        legs: readonly { readonly id: number }[]
        grid: readonly { readonly cell: readonly { readonly v: number }[] }[]
        tags: readonly string[]
    }

    const Coded = tableEntry<Pet>()(
        { PK: ['petId'] },
        {
            codec: itemOf(
                object({
                    petId: string,
                    legs: array(object({ id: number })),
                    grid: array(object({ cell: array(object({ v: number })) })),
                    tags: array(string),
                }),
            ),
        },
    )

    const pet: Pet = {
        petId: 'p',
        legs: [{ id: 1 }],
        grid: [{ cell: [{ v: 1 }] }],
        tags: ['t'],
    }

    type Shapes = {
        petId: string
        ro: readonly { readonly id: number }[]
        pair: readonly [{ readonly id: number }, { readonly name: string }]
    }

    const Shaped = tableEntry<Shapes>()({ PK: ['petId'] })

    const refusalOf = (given: unknown): CodecError => {
        expect(given).toBeInstanceOf(CodecError)
        return given as CodecError
    }

    describe('an extra name in an element of a list is refused at run time, as the type refuses it', () => {
        it('toEntry refuses an extra name in an element of a list, with the reason of the codec', () => {
            const refusal = refusalOf(
                Coded.toEntry({ ...pet, legs: [{ id: 1, ghost: 1 }] } as never),
            )
            expect(refusal.reason).toBe(
                "'ghost' is not an attribute this codec declares",
            )
            expect(refusal.message).toContain('legs[0]')
        })

        it('keyUpdates refuses an extra name in an element of a list, with the reason of the codec', () => {
            const refusal = refusalOf(
                Coded.keyUpdates({ legs: [{ id: 1, ghost: 1 }] } as never),
            )
            expect(refusal.reason).toBe(
                "'ghost' is not an attribute this codec declares",
            )
            expect(refusal.message).toContain('legs[0]')
        })

        it('refuses an extra name in an element of a list in a list, with the reason of the codec', () => {
            const refusal = refusalOf(
                Coded.keyUpdates({
                    grid: [{ cell: [{ v: 1, ghost: 1 }] }],
                } as never),
            )
            expect(refusal.reason).toBe(
                "'ghost' is not an attribute this codec declares",
            )
        })

        it('accepts a list of a primitive, which holds no name to compare', () => {
            expect(
                Coded.unsafeToEntry({ ...pet, tags: ['a', 'b'] }).tags,
            ).toEqual(['a', 'b'])
            expect(Coded.unsafeKeyUpdates({ tags: ['a'] })).toEqual({
                set: {},
                remove: [],
            })
        })
    })

    describe('the type refuses an extra name in an element of a list', () => {
        it('refuses the name in a fresh literal, in a variable, in a list in a list, and in a readonly list', () => {
            const extra = { ...pet, legs: [{ id: 1, ghost: 1 }] }
            const refused = () => {
                Coded.toEntry({
                    ...pet,
                    // @ts-expect-error the element holds no name ghost
                    legs: [{ id: 1, ghost: 1 }],
                })
                // @ts-expect-error the same name, read from a variable
                Coded.toEntry(extra)
                Coded.keyUpdates({
                    // @ts-expect-error the element of the change holds no name ghost
                    legs: [{ id: 1, ghost: 1 }],
                })
                Coded.keyUpdates({
                    // @ts-expect-error the element of the list in the list holds no name ghost
                    grid: [{ cell: [{ v: 1, ghost: 1 }] }],
                })
                Shaped.keyUpdates({
                    // @ts-expect-error the element of a readonly list holds no name ghost
                    ro: [{ id: 1, ghost: 1 }],
                })
            }
            void refused
        })

        it('refuses the name in an element of a tuple', () => {
            const refused = () => {
                Shaped.keyUpdates({
                    pair: [
                        { id: 1 },
                        // @ts-expect-error the second element of the tuple holds no name ghost
                        { name: 'n', ghost: 1 },
                    ],
                })
            }
            void refused
        })

        it('accepts a valid list, an empty list, a tuple, a list of a primitive and a list in a variable typed as the entity', () => {
            const typed: Pet['legs'] = [{ id: 1 }]
            const accepted = () => {
                Coded.toEntry(pet)
                Coded.toEntry({ ...pet, legs: [], grid: [], tags: [] })
                Coded.toEntry({ ...pet, legs: typed })
                Coded.keyUpdates({ legs: [{ id: 1 }], tags: ['a'] })
                Shaped.keyUpdates({ pair: [{ id: 1 }, { name: 'n' }] })
            }
            void accepted
        })
    })
})

describe('The type compares an object of a union against the member that the value chooses', () => {
    const refusalOf = (given: unknown): CodecError => {
        expect(given).toBeInstanceOf(CodecError)
        return given as CodecError
    }

    type A = { kind: 'a'; x: number }

    type B = { kind: 'b'; y: string }

    type Pet = {
        petId: string
        pet: A | B
        mix: readonly (A | B)[]
        deep: { in: A | B }
    }

    const AB = discriminatedUnion('kind', [
        object({ kind: string('a'), x: number }),
        object({ kind: string('b'), y: string }),
    ])

    const Pets = tableEntry<Pet>()(
        { PK: ['petId'] },
        {
            codec: item(
                object({
                    petId: string,
                    pet: AB,
                    mix: array(AB),
                    deep: object({ in: AB }),
                }),
            ),
        },
    )

    const base: Pet = {
        petId: 'p',
        pet: { kind: 'a', x: 1 },
        mix: [],
        deep: { in: { kind: 'a', x: 1 } },
    }

    type Dog = { kind: 'dog'; petId: string; bark: string }

    type Cat = { kind: 'cat'; petId: string; lives: number }

    const Animals = tableEntry<Dog | Cat>()(
        { PK: ['petId'] },
        {
            codec: item(
                discriminatedUnion('kind', [
                    object({
                        kind: string('dog'),
                        petId: string,
                        bark: string,
                    }),
                    object({
                        kind: string('cat'),
                        petId: string,
                        lives: number,
                    }),
                ]),
            ),
        },
    )

    describe('a name of another member is refused where the value chooses a member', () => {
        it('toEntry refuses a name of the other member in an object of a union', () => {
            const refusal = refusalOf(
                Pets.toEntry({
                    ...base,
                    pet: {
                        kind: 'a',
                        x: 1,
                        // @ts-expect-error the value chooses the member with kind 'a', and the member has no 'y'
                        y: 's',
                    },
                }),
            )
            expect(refusal.reason).toContain(
                "no option admits this value with attributes 'kind', 'x', 'y'",
            )
            expect(refusal.message).toContain('at pet')
        })

        it('toEntry refuses a name of the other member in an element of a list of a union', () => {
            const refusal = refusalOf(
                Pets.toEntry({
                    ...base,
                    mix: [
                        {
                            kind: 'a',
                            x: 1,
                            // @ts-expect-error the element chooses the member with kind 'a', and the member has no 'y'
                            y: 's',
                        },
                    ],
                }),
            )
            expect(refusal.reason).toContain(
                "no option admits this value with attributes 'kind', 'x', 'y'",
            )
            expect(refusal.message).toContain('mix[0]')
        })

        it('toEntry refuses a name of the other variant in an entity that is a union', () => {
            const refusal = refusalOf(
                Animals.toEntry({
                    kind: 'dog',
                    petId: 'p',
                    bark: 'x',
                    // @ts-expect-error the entity chooses the member with kind 'dog', and the member has no 'lives'
                    lives: 1,
                }),
            )
            expect(refusal.reason).toBe(
                "'lives' is not an attribute this codec declares",
            )
        })

        it('toEntry refuses a name of the other member in a union below an object', () => {
            const refusal = refusalOf(
                Pets.toEntry({
                    ...base,
                    deep: {
                        in: {
                            kind: 'b',
                            y: 's',
                            // @ts-expect-error the value chooses the member with kind 'b', and the member has no 'x'
                            x: 1,
                        },
                    },
                }),
            )
            expect(refusal.reason).toContain(
                "no option admits this value with attributes 'kind', 'y', 'x'",
            )
            expect(refusal.message).toContain('deep.in')
        })

        it('keyUpdates refuses a name of the other member in an object of a union', () => {
            const refusal = refusalOf(
                Pets.keyUpdates({
                    pet: {
                        kind: 'a',
                        x: 1,
                        // @ts-expect-error the value chooses the member with kind 'a', and the member has no 'y'
                        y: 's',
                    },
                }),
            )
            expect(refusal.reason).toContain(
                "no option admits this value with attributes 'kind', 'x', 'y'",
            )
            expect(refusal.message).toContain('at pet')
        })

        it('keyUpdates refuses a name of the other member in an element of a list of a union', () => {
            const refusal = refusalOf(
                Pets.keyUpdates({
                    mix: [
                        {
                            kind: 'a',
                            x: 1,
                            // @ts-expect-error the element chooses the member with kind 'a', and the member has no 'y'
                            y: 's',
                        },
                    ],
                }),
            )
            expect(refusal.reason).toContain(
                "no option admits this value with attributes 'kind', 'x', 'y'",
            )
            expect(refusal.message).toContain('mix[0]')
        })

        it('keyUpdates refuses a name of the other variant in an entity that is a union', () => {
            const refusal = refusalOf(
                Animals.keyUpdates({
                    kind: 'dog',
                    bark: 'x',
                    // @ts-expect-error the change chooses the member with kind 'dog', and the member has no 'lives'
                    lives: 1,
                }),
            )
            expect(refusal.reason).toBe("no attribute is declared at 'lives'")
        })

        it('keyUpdates refuses a name of the other member in a union below an object', () => {
            const refusal = refusalOf(
                Pets.keyUpdates({
                    deep: {
                        in: {
                            kind: 'b',
                            y: 's',
                            // @ts-expect-error the value chooses the member with kind 'b', and the member has no 'x'
                            x: 1,
                        },
                    },
                }),
            )
            expect(refusal.reason).toContain(
                "no option admits this value with attributes 'kind', 'y', 'x'",
            )
            expect(refusal.message).toContain('deep.in')
        })
    })

    describe('a valid value of each member is accepted', () => {
        it('toEntry builds a value of each member of a union, in an object, in a list and below an object', () => {
            for (const given of [
                base,
                { ...base, pet: { kind: 'b', y: 's' } },
                {
                    ...base,
                    mix: [
                        { kind: 'a', x: 1 },
                        { kind: 'b', y: 's' },
                    ],
                },
                { ...base, deep: { in: { kind: 'b', y: 's' } } },
            ] satisfies Pet[]) {
                expect(Pets.toEntry(given)).not.toBeInstanceOf(CodecError)
            }
        })

        it('toEntry builds a value of each variant of an entity that is a union, in a fresh literal and in a variable', () => {
            const cat: Cat = { kind: 'cat', petId: 'p', lives: 9 }
            const dog = { kind: 'dog', petId: 'p', bark: 'x' } as const
            expect(Animals.toEntry(cat)).not.toBeInstanceOf(CodecError)
            expect(Animals.toEntry(dog)).not.toBeInstanceOf(CodecError)
            expect(
                Animals.toEntry({ kind: 'cat', petId: 'p', lives: 1 }),
            ).not.toBeInstanceOf(CodecError)
        })

        it('keyUpdates builds a change of each member of a union', () => {
            for (const given of [
                { pet: { kind: 'a', x: 1 } },
                { pet: { kind: 'b', y: 's' } },
                { mix: [{ kind: 'b', y: 's' }] },
                { deep: { in: { kind: 'b', y: 's' } } },
            ] satisfies Partial<Pet>[]) {
                expect(Pets.keyUpdates(given)).not.toBeInstanceOf(CodecError)
            }
            expect(
                Animals.keyUpdates({ kind: 'cat', lives: 1 }),
            ).not.toBeInstanceOf(CodecError)
            expect(
                Animals.keyUpdates({ kind: 'dog', bark: 'x' }),
            ).not.toBeInstanceOf(CodecError)
        })
    })

    describe('a union that holds no literal name chooses every member', () => {
        type Plain = { petId: string; plain: { x: number } | { y: string } }
        const Plains = tableEntry<Plain>()(
            { PK: ['petId'] },
            {
                codec: item(
                    object({
                        petId: string,
                        plain: union([
                            object({ x: number }),
                            object({ y: string }),
                        ]),
                    }),
                ),
            },
        )

        it('toEntry builds a value of each member, and the type accepts a name of any member', () => {
            expect(
                Plains.toEntry({ petId: 'p', plain: { x: 1 } }),
            ).not.toBeInstanceOf(CodecError)
            expect(
                Plains.toEntry({ petId: 'p', plain: { y: 's' } }),
            ).not.toBeInstanceOf(CodecError)
            // The value holds no literal, so no member drops, and the type accepts the names of both members.
            const both = Plains.toEntry({ petId: 'p', plain: { x: 1, y: 's' } })
            expect(refusalOf(both).reason).toContain(
                'no option admits this value',
            )
        })
    })

    describe('a union of members that hold the same literal drops no member', () => {
        type Same = {
            petId: string
            same: { kind: 'a'; x: number } | { kind: 'a'; y: string }
        }
        const Sames = tableEntry<Same>()(
            { PK: ['petId'] },
            {
                codec: item(
                    object({
                        petId: string,
                        same: union([
                            object({ kind: string('a'), x: number }),
                            object({ kind: string('a'), y: string }),
                        ]),
                    }),
                ),
            },
        )

        it('toEntry builds a value of the second member, at run time and in the type', () => {
            expect(
                Sames.toEntry({ petId: 'p', same: { kind: 'a', y: 's' } }),
            ).not.toBeInstanceOf(CodecError)
            expect(
                Sames.toEntry({ petId: 'p', same: { kind: 'a', x: 1 } }),
            ).not.toBeInstanceOf(CodecError)
        })

        it('keyUpdates builds a change of the second member, at run time and in the type', () => {
            expect(
                Sames.keyUpdates({ same: { kind: 'a', y: 's' } }),
            ).not.toBeInstanceOf(CodecError)
        })
    })

    describe('a candidate that holds a union of literals keeps each member that holds one of them', () => {
        type Tri =
            | { petId: string; kind: 'a'; x: number }
            | { petId: string; kind: 'b'; y: string }
            | { petId: string; z: number }
        const Tris = tableEntry<Tri>()({ PK: ['petId'] })

        it('keyUpdates builds a change whose kind is one of two literals, beside a member with no kind', () => {
            const either = { kind: 'a', x: 1 } as {
                kind: 'a' | 'b'
                x?: number
                y?: string
            }
            expect(Tris.keyUpdates(either)).toEqual({ set: {}, remove: [] })
        })
    })

    describe('only a literal name drops a member, because an object type is open', () => {
        type Meta =
            | { id: string; meta: { a: string } }
            | { id: string; meta: { b: number } }
        const Metas = tableEntry<Meta>()({ PK: ['id'] })

        it('keyUpdates builds a change whose object holds a name of the other member as an optional name', () => {
            const open = { a: 'x' } as { a: string; b?: number }
            expect(Metas.keyUpdates({ meta: open })).toEqual({
                set: {},
                remove: [],
            })
        })
    })
})
