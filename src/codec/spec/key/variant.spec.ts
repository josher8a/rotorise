/**
 * A key reads its attribute through the variant that the stored tag selects, and an item of the entity is a call of `key`.
 *
 * A key reads its attribute through the variant that the stored tag selects, and through the codec
 * at the path.
 *
 * A tag under the adapter of a caller is stored as a literal that is not the decoded value, so the
 * variant of an item is the one that the stored literal names. A component of a key prints the text
 * that the row holds at that variant. A key on the discriminator writes the stored literal, and each
 * variant states its own. A key of one attribute at a path is the attribute that the codec writes at
 * the path, as a key of one top-level attribute is. The type refuses that key where it stands
 * alone, so the specs reach it through an entry that the type does not check.
 *
 *
 * A union codec that names no variant is refused at the codec, where a key reads a held attribute.
 *
 * An entity that is a union takes a codec that says which variant an item is. A `union` with no
 * discriminator cannot say so, and the run time refuses the codec. The call has two failing
 * arguments, and the compiler reports the first. A key of one attribute that reads a held codec
 * fails first, with a text about the member of the attribute. The cause is the codec, so the type
 * refuses the codec. A tagged codec keeps the refusal of the key, because the key is then the cause.
 *
 *
 * An item of the entity is a call of `key`.
 *
 * The run time reads the value of a key at a path with one own property for each name, and an object
 * that is absent, or an option that lacks the name, gives `undefined`. The parameter of `key` states
 * the same read: it keeps the marks and the unions of the entity on the path. So an item of the
 * declared type fits, where the parameter does not state a name that the item may lack. A value of
 * another type at the path, and an argument with no component, stay refused.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { CodecError, RotoriseError, tableEntry } from '../../../Rotorise'
import {
    array,
    binary,
    discriminatedUnion,
    held,
    item,
    number,
    object,
    optional,
    ref,
    scope,
    string,
    union,
} from '../../codec'
import { native } from '../../native'
import type { StandardSchemaV1 } from '../../standard'

type Route = {
    readonly unsafeToItem: (entity: never) => Record<string, unknown>
    readonly keys: (
        names: readonly string[],
        attributes: never,
    ) => Record<string, unknown>
    readonly unsafeKeys: (
        names: readonly string[],
        attributes: never,
    ) => Record<string, unknown>
    readonly key: (name: string, attributes: never) => unknown
    readonly unsafeKey: (name: string, attributes: never) => unknown
    readonly unsafeKeyUpdates: (changed: never) => {
        readonly set: Record<string, unknown>
    }
    readonly unsafeToEntry: (entity: never) => Record<string, unknown>
}

/** An entry over a schema and a codec, which the type of a held tag need not admit. */
const route = (schema: unknown, codec?: unknown): Route =>
    tableEntry<Record<string, unknown>>()(
        schema as never,
        (codec === undefined ? undefined : { codec }) as never,
    ) as unknown as Route

const schemaOf = <T>(
    guard: (value: unknown) => value is T,
): StandardSchemaV1<T> => ({
    '~standard': {
        version: 1,
        vendor: 'handwritten',
        validate: (value) =>
            guard(value) ? { value } : { issues: [{ message: 'no' }] },
    },
})

const dateSchema = schemaOf((v): v is Date => v instanceof Date)

const numberSchema = schemaOf((v): v is number => typeof v === 'number')

const isoAt = held(string, dateSchema, {
    encode: (day: Date) => day.toISOString(),
    decode: (text: string) => new Date(text),
})

const hex = held(string, numberSchema, {
    encode: (n: number) => n.toString(16),
    decode: (text: string) => Number.parseInt(text, 16),
})

const Dog = held(string('D'), string('dog'), {
    encode: (_: 'dog') => 'D' as const,
    decode: (_: 'D') => 'dog' as const,
})

const unionOf = (dog: unknown) =>
    item(
        discriminatedUnion('kind', [
            object({ kind: dog as never, petId: string, chip: hex, at: isoAt }),
            object({
                kind: string('cat'),
                petId: string,
                chip: hex,
                at: isoAt,
            }),
        ] as never),
    )

const { Pets: refUnion } = scope({
    Pets: discriminatedUnion('kind', [
        object({ kind: ref('DogTag'), petId: string, chip: hex, at: isoAt }),
        object({ kind: string('cat'), petId: string, chip: hex, at: isoAt }),
    ] as never),
    DogTag: Dog,
} as never) as { Pets: never }

const dog = { kind: 'dog', petId: 'p1', chip: 255, at: new Date(0) }

const cat = { kind: 'cat', petId: 'p1', chip: 255, at: new Date(0) }

const iso = '1970-01-01T00:00:00.000Z'

describe.each([
    ['a held tag', () => unionOf(Dog)],
    ['a ref to a held tag', () => item(refUnion)],
])('a key of a variant under %s is the key that the row holds', (_, codec) => {
    it('writes the attribute of the variant on each route, where the key is one attribute', () => {
        const Visits = route({ PK: ['petId'], GSI1SK: 'at' }, codec())
        const row = Visits.unsafeToItem(dog as never)
        expect(row.GSI1SK).toEqual({ S: iso })
        expect(Visits.unsafeKeys(['GSI1SK'], dog as never)).toEqual({
            GSI1SK: { S: iso },
        })
        expect(Visits.unsafeKey('GSI1SK', dog as never)).toBe(iso)
        expect(Visits.unsafeToEntry(dog as never).GSI1SK).toBe(iso)
        expect(Visits.unsafeKeyUpdates(dog as never).set.GSI1SK).toEqual({
            S: iso,
        })
    })

    it('prints the stored text of each component, as the row holds it', () => {
        const Chips = route({ PK: ['petId'], SK: ['kind', 'chip'] }, codec())
        expect(Chips.unsafeToItem(dog as never).SK).toEqual({
            S: 'KIND#D#CHIP#ff',
        })
        expect(Chips.unsafeToItem(cat as never).SK).toEqual({
            S: 'KIND#cat#CHIP#ff',
        })
        expect(Chips.unsafeKeys(['SK'], dog as never)).toEqual({
            SK: { S: 'KIND#D#CHIP#ff' },
        })
        expect(Chips.unsafeKey('SK', dog as never)).toBe('KIND#D#CHIP#ff')
        expect(Chips.unsafeToEntry(dog as never).SK).toBe('KIND#D#CHIP#ff')
    })

    it('writes the stored literal of the variant, where the key is the discriminator', () => {
        const Kinds = route({ PK: ['petId'], GSI1PK: 'kind' }, codec())
        expect(Kinds.unsafeToItem(dog as never).GSI1PK).toEqual({ S: 'D' })
        expect(Kinds.unsafeKeys(['GSI1PK'], dog as never)).toEqual({
            GSI1PK: { S: 'D' },
        })
        expect(Kinds.unsafeKeys(['GSI1PK'], cat as never)).toEqual({
            GSI1PK: { S: 'cat' },
        })
    })
})

type Cat = { petId: string; species: 'CAT'; adopted: boolean }

type Dog = { petId: string; species: 'DOG'; adopted: boolean }

type CatTags = { petId: string; species: 'CAT'; tags: string[] }

type DogTags = { petId: string; species: 'DOG'; tags: string[] }

const flag: StandardSchemaV1<boolean> = {
    '~standard': {
        version: 1,
        vendor: 'spec',
        validate: (value) =>
            typeof value === 'boolean'
                ? { value }
                : { issues: [{ message: 'not a boolean' }] },
    },
}

const Adopted = held(string('Y', 'N'), flag, {
    encode: (value: boolean) => (value ? 'Y' : 'N'),
    decode: (text: string) => text === 'Y',
})

const listSchema: StandardSchemaV1<readonly string[]> = {
    '~standard': {
        version: 1,
        vendor: 'spec',
        validate: (value) => ({ value: value as readonly string[] }),
    },
}

const Tags = held(array(string), listSchema, {
    encode: (value: readonly string[]) => value,
    decode: (value: readonly string[]) => value,
})

describe('a key of a variant that holds its field in a rest, under a held tag', () => {
    it('prints the stored text that the rest writes', () => {
        const Chips = route(
            { PK: ['petId'], SK: ['kind', 'chip'] },
            item(
                discriminatedUnion('kind', [
                    object({ kind: Dog, petId: string }, [
                        string,
                        optional(hex),
                    ]),
                    object({ kind: string('cat'), petId: string }, [
                        string,
                        optional(hex),
                    ]),
                ] as never),
            ),
        )
        expect(
            Chips.unsafeToItem({ kind: 'dog', petId: 'p1', chip: 255 } as never)
                .SK,
        ).toEqual({
            S: 'KIND#D#CHIP#ff',
        })
        expect(
            Chips.unsafeKeys(['SK'], { kind: 'dog', chip: 255 } as never),
        ).toEqual({
            SK: { S: 'KIND#D#CHIP#ff' },
        })
    })
})

describe('a key on the discriminator of a tagged entry', () => {
    it('is built, and writes the literal of each variant', () => {
        const Kinds = route(
            { PK: ['petId'], GSI1PK: 'kind' },
            item(
                discriminatedUnion('kind', [
                    object({ kind: string('DOG'), petId: string }),
                    object({ kind: string('CAT'), petId: string }),
                ]),
            ),
        )
        expect(Kinds.unsafeKeys(['GSI1PK'], { kind: 'DOG' } as never)).toEqual({
            GSI1PK: { S: 'DOG' },
        })
        expect(
            Kinds.unsafeToItem({ kind: 'CAT', petId: 'p1' } as never).GSI1PK,
        ).toEqual({ S: 'CAT' })
    })
})

describe('a key of one attribute at a path is the attribute that the codec writes at the path', () => {
    const entity = (v: unknown) => ({ litterId: 'l1', body: { v } })
    const entryOf = (v: unknown) =>
        route(
            { PK: ['litterId'], GSI1SK: { at: ['body', 'v'] } },
            item(object({ litterId: string, body: object({ v: v as never }) })),
        )

    it('is N for a number, on each route, as the entry with no codec writes it', () => {
        const Numbers = entryOf(number)
        expect(Numbers.unsafeToItem(entity(90) as never).GSI1SK).toEqual({
            N: '90',
        })
        expect(Numbers.unsafeKeys(['GSI1SK'], entity(90) as never)).toEqual({
            GSI1SK: { N: '90' },
        })
        expect(Numbers.unsafeKey('GSI1SK', entity(90) as never)).toBe(90)
        expect(
            native.encode(
                Numbers.unsafeToEntry(entity(90) as never).GSI1SK as never,
            ),
        ).toEqual({ N: '90' })
        expect(
            Numbers.unsafeKeyUpdates(entity(90) as never).set.GSI1SK,
        ).toEqual({
            N: '90',
        })
    })

    it('is S for a string, and S for a number that a caller writes as a string', () => {
        const Names = entryOf(string)
        expect(Names.unsafeKeys(['GSI1SK'], entity('abc') as never)).toEqual({
            GSI1SK: { S: 'abc' },
        })
        const Chips = entryOf(hex)
        expect(Chips.unsafeToItem(entity(255) as never).GSI1SK).toEqual({
            S: 'ff',
        })
        expect(Chips.unsafeKeys(['GSI1SK'], entity(255) as never)).toEqual({
            GSI1SK: { S: 'ff' },
        })
        expect(Chips.unsafeKey('GSI1SK', entity(255) as never)).toBe('ff')
    })

    it('is B for a binary, on each route', () => {
        const Chips = entryOf(binary)
        const bytes = new Uint8Array([1, 2])
        expect(Chips.unsafeToItem(entity(bytes) as never).GSI1SK).toEqual({
            B: bytes,
        })
        expect(Chips.unsafeKeys(['GSI1SK'], entity(bytes) as never)).toEqual({
            GSI1SK: { B: bytes },
        })
        expect(Chips.unsafeToEntry(entity(bytes) as never).GSI1SK).toBe(bytes)
    })

    it('is the member of the value, where the entry has no codec', () => {
        const Bare = route({ PK: ['litterId'], GSI1SK: { at: ['body', 'v'] } })
        expect(Bare.unsafeKeys(['GSI1SK'], entity(90) as never)).toEqual({
            GSI1SK: { N: '90' },
        })
        expect(
            native.encode(
                Bare.unsafeToEntry(entity(90) as never).GSI1SK as never,
            ),
        ).toEqual({ N: '90' })
    })
})

describe('a path that variants declare differently refuses on use with the reason of the path', () => {
    it('names the path and the reason of at, and not a missing text', () => {
        const Notes = route(
            { PK: ['petId'], SK: [{ at: ['meta', 'note'] }] },
            item(
                discriminatedUnion('kind', [
                    object({
                        kind: string('DOG'),
                        petId: string,
                        meta: object({ note: string }),
                    }),
                    object({
                        kind: string('CAT'),
                        petId: string,
                        meta: object({ note: isoAt }),
                    }),
                ]),
            ),
        )
        const dogNote = { kind: 'DOG', meta: { note: 'a' } } as never
        {
            const refused = Notes.keys(['SK'], dogNote)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
        {
            const refused = Notes.keys(['SK'], dogNote)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /declared differently in different variants/,
                )
        }
        {
            const refused = Notes.keys(['SK'], dogNote)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /^'meta\.note' is a component of a key, and the codec cannot address that path/,
                )
        }
    })

    it('names the path and the reason of at for a key of one attribute at that path', () => {
        const Notes = route(
            { PK: ['petId'], SK: { at: ['meta', 'note'] } },
            item(
                discriminatedUnion('kind', [
                    object({
                        kind: string('DOG'),
                        petId: string,
                        meta: object({ note: string }),
                    }),
                    object({
                        kind: string('CAT'),
                        petId: string,
                        meta: object({ note: isoAt }),
                    }),
                ]),
            ),
        )
        const refused = Notes.key('SK', {
            kind: 'DOG',
            petId: 'p1',
            meta: { note: 'a' },
        } as never)
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.message).toMatch(
                /declared differently in different variants/,
            )
    })
})

describe('an untagged union codec is refused at the codec, where the key reads a held attribute', () => {
    it('refuses the codec, and the run time throws for the same codec', () => {
        const build = () =>
            tableEntry<Cat | Dog>()(
                { PK: ['petId'], SK: 'adopted' },
                {
                    // @ts-expect-error the codec names no variant, so the codec is the cause
                    codec: item(
                        union([
                            object({
                                petId: string,
                                species: string('CAT'),
                                adopted: Adopted,
                            }),
                            object({
                                petId: string,
                                species: string('DOG'),
                                adopted: Adopted,
                            }),
                        ]),
                    ),
                },
            )
        expect(build).toThrow(RotoriseError)
        expect(build).toThrow(/neither an item codec nor a tagged one/)
    })

    it('keeps the refusal of the key for a tagged union that holds a list at the key', () => {
        const build = () =>
            tableEntry<CatTags | DogTags>()(
                // @ts-expect-error the key reads a list, which is none of S, N and B
                { PK: ['petId'], SK: 'tags' },
                {
                    codec: item(
                        discriminatedUnion('species', [
                            object({
                                petId: string,
                                species: string('CAT'),
                                tags: Tags,
                            }),
                            object({
                                petId: string,
                                species: string('DOG'),
                                tags: Tags,
                            }),
                        ]),
                    ),
                },
            )
        // the run time reads the key at the write, so the type is the refusal at the call
        expect(typeof build).toBe('function')
    })

    it('accepts a tagged union that holds an attribute stored as S at the key', () => {
        const Adopteds = tableEntry<Cat | Dog>()(
            { PK: ['petId'], SK: 'adopted' },
            {
                codec: item(
                    discriminatedUnion('species', [
                        object({
                            petId: string,
                            species: string('CAT'),
                            adopted: Adopted,
                        }),
                        object({
                            petId: string,
                            species: string('DOG'),
                            adopted: Adopted,
                        }),
                    ]),
                ),
            },
        )
        expect(
            Adopteds.unsafeToEntry({
                petId: 'p',
                species: 'CAT',
                adopted: true,
            }).SK,
        ).toBe('Y')
    })
})

describe('an item of the entity is a call of key', () => {
    describe('a key of one path below an optional object', () => {
        type Owned = { petId: string; owner?: { id: string } }
        const Owners = tableEntry<Owned>()({
            PK: ['petId'],
            SK: { at: ['owner', 'id'] },
        })

        it('takes an item whose object is absent, because the run time gives undefined there', () => {
            const owned: Owned = { petId: 'p1', owner: { id: 'o1' } }
            const unowned: Owned = { petId: 'p2' }
            expect(Owners.unsafeKey('SK', owned)).toBe('o1')
            expect(Owners.unsafeKey('SK', unowned)).toBeUndefined()
            expect(Owners.unsafeKey('SK', {})).toBeUndefined()
        })

        it('refuses a value of another type at the path', () => {
            // @ts-expect-error `owner.id` is a string
            expect(Owners.unsafeKey('SK', { owner: { id: 5 } })).toBe(5)
        })

        it('keeps the type of the key for a given object', () => {
            expectTypeOf(
                Owners.unsafeKey('SK', { owner: { id: 'o' } }),
            ).toEqualTypeOf<'o'>()
            expectTypeOf(
                Owners.unsafeKey('SK', { petId: 'p', owner: { id: 'o' } }),
            ).toEqualTypeOf<'o'>()
        })
    })

    describe('a key of one path through a union where one option lacks the name', () => {
        type Doc = {
            id: string
            meta: { kind: 'a'; a: string } | { kind: 'b'; b: string }
        }
        const Docs = tableEntry<Doc>()({
            PK: ['id'],
            SK: { at: ['meta', 'a'] },
        })
        const doc = Docs.key
        const first: Doc = { id: 'd1', meta: { kind: 'a', a: 'x' } }
        const second: Doc = { id: 'd2', meta: { kind: 'b', b: 'y' } }

        it('takes an item of each option, because the run time gives undefined for the option that lacks the name', () => {
            expect(Docs.unsafeKey('SK', first)).toBe('x')
            expect(Docs.unsafeKey('SK', second)).toBeUndefined()
            expect(
                Docs.unsafeKey('SK', { id: 'd', meta: { kind: 'a', a: 'x' } }),
            ).toBe('x')
        })

        it('takes an item of each option where the option lacks a name above the last name', () => {
            type Nested = {
                id: string
                meta:
                    | { kind: 'a'; a: { id: string } }
                    | { kind: 'b'; b: string }
            }
            const Nests = tableEntry<Nested>()({
                PK: ['id'],
                SK: { at: ['meta', 'a', 'id'] },
            })
            const kept: Nested = {
                id: 'n1',
                meta: { kind: 'a', a: { id: 'x' } },
            }
            const lacking: Nested = { id: 'n2', meta: { kind: 'b', b: 'y' } }
            expect(Nests.unsafeKey('SK', kept)).toBe('x')
            expect(Nests.unsafeKey('SK', lacking)).toBeUndefined()
        })

        it('refuses a value of another type at the path, and an argument with no component', () => {
            // @ts-expect-error `meta.a` is a string
            const wrong = doc('SK', { meta: { kind: 'a', a: 5 } })
            expect(wrong).toBe(5)
            // @ts-expect-error the option that lacks `a` holds no number there
            const bad = doc('SK', { meta: { kind: 'b', b: 'y', a: 5 } })
            expect(bad).toBe(5)
            // @ts-expect-error `meta` is required
            const none = doc('SK', {})
            expect(none).toBeUndefined()
        })

        it('keeps the type of the key for a given option', () => {
            expectTypeOf(
                Docs.unsafeKey('SK', { id: 'd', meta: { kind: 'a', a: 'x' } }),
            ).toEqualTypeOf<'x'>()
        })
    })

    describe('a key of a composite and a transform at a path', () => {
        type Visit = { id: string; owner: { id: string; n: number } }
        const Visits = tableEntry<Visit>()({
            PK: ['id'],
            SK: [{ at: ['owner', 'id'] }, { at: ['owner', 'n'] }],
        })
        type Stay = { id: string; stay?: { n: number } }
        const Stays = tableEntry<Stay>()({
            PK: ['id'],
            SK: [
                { at: ['stay', 'n'], value: (n: number) => `${n}`, default: 0 },
            ],
        })

        it('takes an item of the entity, for a list of paths and for a transform at a path below an optional object', () => {
            const visit: Visit = { id: 'v1', owner: { id: 'x', n: 1 } }
            const kept: Stay = { id: 's1', stay: { n: 3 } }
            const absent: Stay = { id: 's2' }
            expect(Visits.unsafeKey('SK', visit)).toBe('ID#x#N#1')
            expect(Stays.unsafeKey('SK', kept)).toBe('N#3')
            expect(Stays.unsafeKey('SK', absent)).toBe('N#0')
        })

        it('refuses a value of another type at the path of the list and of the transform', () => {
            // @ts-expect-error `owner.n` is a number
            const list = Visits.unsafeKey('SK', { owner: { id: 'x', n: 'z' } })
            expect(list).toBe('ID#x#N#z')
            // @ts-expect-error the transform reads a number
            const transform = Stays.unsafeKey('SK', { stay: { n: 'z' } })
            expect(transform).toBe('N#z')
        })

        it('keeps the type of the key, with and without allowPartial', () => {
            expectTypeOf(
                Visits.unsafeKey('SK', { owner: { id: 'x', n: 1 } }),
            ).toEqualTypeOf<'ID#x#N#1'>()
            expectTypeOf(
                Visits.unsafeKey(
                    'SK',
                    { owner: { id: 'x', n: 1 } },
                    { allowPartial: true },
                ),
            ).toEqualTypeOf<'ID#x#N#1'>()
        })
    })

    describe('a match on a path where one option holds two literals', () => {
        type Placed = {
            petId: string
            meta: { status: 'IN' | 'OUT' }
            kennel: string
        }
        const Beds = tableEntry<Placed>()({
            PK: ['petId'],
            SK: {
                discriminator: ['meta', 'status'],
                spec: { IN: ['kennel'], OUT: ['petId'] },
            },
        })
        const bed = Beds.unsafeKey
        const placed: Placed = {
            petId: 'p1',
            meta: { status: 'IN' },
            kennel: 'k1',
        }

        it('takes an item of the declared type, and the run time selects the arm by the value', () => {
            expect(Beds.unsafeKey('SK', placed)).toBe('KENNEL#k1')
            expect(
                Beds.unsafeKey('SK', { ...placed, meta: { status: 'OUT' } }),
            ).toBe('PETID#p1')
        })

        it('keeps the arm of a literal: the type states the components of that arm', () => {
            expectTypeOf(
                Beds.unsafeKey('SK', { meta: { status: 'IN' }, kennel: 'k' }),
            ).toEqualTypeOf<'KENNEL#k'>()
            expectTypeOf(
                Beds.unsafeKey('SK', { meta: { status: 'OUT' }, petId: 'p' }),
            ).toEqualTypeOf<'PETID#p'>()
            expectTypeOf(
                Beds.unsafeKey('SK', {
                    meta: { status: 'IN' },
                    kennel: 'k',
                    petId: 'p',
                }),
            ).toEqualTypeOf<'KENNEL#k'>()
        })

        it('refuses a call that lacks a component of its arm, names the other arm, or holds a value of another type', () => {
            // @ts-expect-error the arm of IN reads `kennel`
            const lacks = () => bed('SK', { meta: { status: 'IN' } })
            expect(lacks).toThrow()
            // @ts-expect-error the arm of IN reads `kennel`, not `petId`
            const o = () => bed('SK', { meta: { status: 'IN' }, petId: 'p' })
            expect(o).toThrow()
            // @ts-expect-error the literal at the path selects the arm, and OUT reads `petId`
            const w = () => bed('SK', { meta: { status: 'OUT' }, kennel: 'k' })
            expect(w).toThrow()
            // @ts-expect-error `kennel` is a string
            const wrong = bed('SK', { meta: { status: 'IN' }, kennel: 5 })
            expect(wrong).toBe('KENNEL#5')
            // @ts-expect-error an item holds the discriminator
            const none = () => bed('SK', {})
            expect(none).toThrow()
        })

        it('keeps the type of toEntry for the item of an arm', () => {
            const entry = Beds.unsafeToEntry({
                petId: 'p',
                meta: { status: 'IN' },
                kennel: 'k',
            })
            expectTypeOf(entry.PK).toEqualTypeOf<'PETID#p'>()
            expectTypeOf(entry.SK).toEqualTypeOf<'KENNEL#k'>()
        })
    })
})
