/**
 * A component of a key is the stored text of its attribute, in the type and at run time, and the tag of a component is data of the schema.
 *
 * A component of a key is the stored text of its attribute.
 *
 * A key prints each component. An object has no text of its own, so two objects print one text and
 * two items share one key. An entry with no codec refuses an object component in the type and at run
 * time, at a name, at a path, and in each arm of a match. An entry with a codec prints the text or
 * the digits that the codec writes, at a name and at a path. The entry refuses a component that the
 * codec writes as another member, at a name and at a path, in the type and at construction.
 *
 *
 * A component of a key is the stored text of its attribute, in the type and at run time.
 *
 * A caller's adapter over an attribute writes the caller's value as another text. The key prints
 * that text, so the type of the key names the stored literal where the inner term pins one, and
 * `string` where the inner term pins none. A field with no adapter of a caller prints its value. A key
 * of one attribute holds the same payload, because the row holds it and an entry cannot store a
 * `Date`. A path prints the text of the field below.
 *
 *
 * **The tag of a key component is data of the schema.** A component is a name, or a record that holds
 * the name at `at`, a constant `tag`, a function at `value`, and a `default`. The tag is a constant,
 * so the number of segments and each label are known from the schema, and the type of a key states
 * the literal tag with no `as const`. A record with no tag prints the name, and `tag: false` prints no
 * label, so the component is one segment. A schema that holds a tag that cannot print as one segment,
 * an array in place of a record, or a property that the record does not have is refused where the
 * schema is read. The type refuses an array, a record with no name at `at`, and a property that the
 * record does not have.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { CodecError, RotoriseError, tableEntry } from '../../../Rotorise'
import {
    array,
    binary,
    boolean,
    discriminatedUnion,
    held,
    item,
    number,
    object,
    optional,
    refine,
    string,
} from '../../codec'
import { native } from '../../native'
import type { StandardSchemaV1 } from '../../standard'

type Walk = { id: string; n: number; at: Date; blob: Uint8Array }

type Owner = { id: string; owner: { name: string; born: Date } }

type Dog = { id: string; kind: 'dog'; bark: string }

type Cat = { id: string; kind: 'cat'; born: Date }

const day: StandardSchemaV1<Date> = {
    '~standard': {
        version: 1,
        vendor: 'test',
        validate: (v) =>
            v instanceof Date
                ? { value: v }
                : { issues: [{ message: 'not a Date' }] },
    },
}

const Born = held(string, day, {
    encode: (d: Date) => d.toISOString(),
    decode: (s: string) => new Date(s),
})

type Pet = {
    petId: string
    shelterId: string
    name: string
    note?: string
    shelter: { code: string }
    kind: 'X' | 'Y'
}

const rex: Pet = {
    petId: 'p1',
    shelterId: 's1',
    name: 'rex',
    shelter: { code: 'c1' },
    kind: 'X',
}

const refusal = (run: () => unknown): RotoriseError => {
    try {
        run()
    } catch (thrown) {
        if (thrown instanceof RotoriseError) return thrown
        throw thrown
    }
    throw new Error('the schema was not refused')
}

describe('a key component with no codec', () => {
    it('accepts text and a number, and refuses an object in the type and at run time', () => {
        const Plain = tableEntry<Walk>()({ PK: ['id'], SK: ['id', 'n'] })
        expect(Plain.unsafeKeys(['SK'], { id: 'a', n: 1 } as Walk)).toEqual({
            SK: { S: 'ID#a#N#1' },
        })
        const Dated = tableEntry<Walk>()({
            PK: ['id'],
            // @ts-expect-error a Date has no text of its own
            SK: ['at'],
        })
        {
            const refused = Dated.keys(['SK'], { at: new Date(0) } as Walk)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
        tableEntry<Walk>()({
            PK: ['id'],
            // @ts-expect-error bytes have no text of their own
            SK: ['blob'],
        })
    })

    it('refuses a tagged object at a path, because a tag changes the label only', () => {
        type Noted = { id: string; meta: { note: { text: string } } }
        const Notes = tableEntry<Noted>()({
            PK: ['id'],
            // @ts-expect-error a tag prints the stored value, and an object has no text of its own
            SK: [{ at: ['meta', 'note'], tag: 'NOTE' }],
        })
        const noted: Noted = { id: 'n', meta: { note: { text: 't' } } }
        {
            const refused = Notes.toEntry(noted)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/the key cannot print it/)
        }
    })

    it('refuses an object at a path, and accepts text at a path', () => {
        const Born_ = tableEntry<Owner>()({
            PK: ['id'],
            // @ts-expect-error a Date at a path has no text of its own
            SK: [{ at: ['owner', 'born'] }],
        })
        {
            const refused = Born_.key('SK', {
                owner: { name: 'a', born: new Date(0) },
            })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/is an object/)
        }
        const Named = tableEntry<Owner>()({
            PK: ['id'],
            SK: [{ at: ['owner', 'name'] }],
        })
        expect(Named.unsafeKey('SK', { owner: { name: 'Rex' } })).toBe(
            'NAME#Rex',
        )
    })

    it('refuses an object in an arm of a match, and in an arm of the cases form', () => {
        tableEntry<Dog | Cat>()({
            PK: ['id'],
            SK: {
                discriminator: 'kind',
                spec: {
                    dog: ['bark'],
                    // @ts-expect-error a Date has no text of its own
                    cat: ['born'],
                },
            },
        })
        tableEntry<Dog | Cat>()({
            PK: ['id'],
            SK: {
                discriminator: 'kind',
                cases: [
                    [['dog'], ['bark']],
                    // @ts-expect-error a Date has no text of its own
                    [['cat'], ['born']],
                ],
            },
        })
    })
})

describe('a key component with a codec', () => {
    it('refuses at construction a component that the codec writes as another member', () => {
        expect(() =>
            tableEntry<{ id: string; tags: readonly string[] }>()(
                // @ts-expect-error the codec writes the list as L, and a component is S or N
                { PK: ['id'], SK: ['tags'] },
                { codec: item(object({ id: string, tags: array(string) })) },
            ),
        ).toThrow(/as a component/)
    })

    it('refuses a component that the codec writes as B at a path, where a key of one attribute takes B', () => {
        type Chipped = { id: string; tag: { chip: Uint8Array } }
        expect(() =>
            tableEntry<Chipped>()(
                {
                    PK: ['id'],
                    // @ts-expect-error a component is text or a number, and the codec writes B at the path
                    SK: [{ at: ['tag', 'chip'] }],
                },
                {
                    codec: item(
                        object({ id: string, tag: object({ chip: binary }) }),
                    ),
                },
            ),
        ).toThrow(/writes it as B/)
    })

    it('refuses a tagged component that the codec writes as B at a path, because a tag changes the label only', () => {
        type Chipped = { id: string; tag: { chip: Uint8Array } }
        expect(() =>
            tableEntry<Chipped>()(
                {
                    PK: ['id'],
                    // @ts-expect-error a tag prints the stored value, so the codec must write S or N at the path
                    SK: [{ at: ['tag', 'chip'], tag: 'CHIP' }],
                },
                {
                    codec: item(
                        object({ id: string, tag: object({ chip: binary }) }),
                    ),
                },
            ),
        ).toThrow(/writes it as B/)
    })

    it('accepts a transform at a path that the codec writes as B, because the function prints the text', () => {
        type Chipped = { id: string; tag: { chip: Uint8Array } }
        const Pets = tableEntry<Chipped>()(
            {
                PK: ['id'],
                SK: [
                    {
                        at: ['tag', 'chip'],
                        value: (chip: Uint8Array) => String(chip.length),
                    },
                ],
            },
            {
                codec: item(
                    object({ id: string, tag: object({ chip: binary }) }),
                ),
            },
        )
        const pet = { id: 'p1', tag: { chip: new Uint8Array([1, 2, 3]) } }
        expect(Pets.unsafeKey('SK', pet)).toBe('CHIP#3')
        expect(Pets.unsafeToEntry(pet).SK).toBe('CHIP#3')
    })

    it('prints the stored text of a held value at a path, as it does at a name', () => {
        const Held = tableEntry<Owner>()(
            { PK: ['id'], SK: [{ at: ['owner', 'born'] }] },
            {
                codec: item(
                    object({
                        id: string,
                        owner: object({ name: string, born: Born }),
                    }),
                ),
            },
        )
        const born = new Date(0)
        const key = Held.unsafeKey('SK', { owner: { born } })
        expectTypeOf(key).toEqualTypeOf<`BORN#${string}`>()
        expect(key).toBe('BORN#1970-01-01T00:00:00.000Z')
        const row = Held.unsafeToItem({ id: 'p1', owner: { name: 'a', born } })
        expect(row.SK).toEqual({ S: 'BORN#1970-01-01T00:00:00.000Z' })
    })

    it('refuses a path that the codec cannot address, in the type and at construction, and names the path', () => {
        type Noted = { id: string; meta: { note: string } }
        const Meta = refine(
            object({ note: string }),
            (value: {
                readonly note: string
            }): value is { readonly note: string } => value.note !== '',
        )
        const codec = { id: string, meta: Meta }
        const refused =
            /'meta\.note' is a component of a key, and the codec cannot address that path/
        expect(() =>
            tableEntry<Noted>()(
                // @ts-expect-error a path cannot go into refine
                { PK: ['id'], SK: [{ at: ['meta', 'note'] }] },
                { codec: item(object(codec)) },
            ),
        ).toThrow(refused)
        expect(() =>
            tableEntry<Noted>()(
                // @ts-expect-error a key of one attribute at a path is a component too, and a path cannot go into refine
                { PK: ['id'], SK: { at: ['meta', 'note'] } },
                { codec: item(object(codec)) },
            ),
        ).toThrow(refused)
    })

    it('refuses a path that the codec cannot address in an arm of a match, and in an arm of the cases form', () => {
        type Row =
            | { id: string; kind: 'dog'; meta: { note: string } }
            | { id: string; kind: 'cat'; meta: { note: string } }
        const Meta = refine(
            object({ note: string }),
            (value: {
                readonly note: string
            }): value is { readonly note: string } => value.note !== '',
        )
        const codec = item(
            discriminatedUnion('kind', [
                object({ id: string, kind: string('dog'), meta: Meta }),
                object({ id: string, kind: string('cat'), meta: Meta }),
            ]),
        )
        expect(() =>
            tableEntry<Row>()(
                {
                    PK: ['id'],
                    SK: {
                        discriminator: 'kind',
                        spec: {
                            // @ts-expect-error a path cannot go into refine
                            dog: [{ at: ['meta', 'note'] }],
                            cat: ['id'],
                        },
                    },
                },
                { codec },
            ),
        ).toThrow(/'meta\.note' is a component of a key/)
        expect(() =>
            tableEntry<Row>()(
                {
                    PK: ['id'],
                    SK: {
                        discriminator: 'kind',
                        cases: [
                            // @ts-expect-error a path cannot go into refine
                            [['dog'], [{ at: ['meta', 'note'] }]],
                            [['cat'], ['id']],
                        ],
                    },
                },
                { codec },
            ),
        ).toThrow(/'meta\.note' is a component of a key/)
    })

    it('refuses a path below an adapter of a caller, in the type and at construction', () => {
        const noteSchema: StandardSchemaV1<{ readonly note: string }> = {
            '~standard': {
                version: 1,
                vendor: 'test',
                validate: (v) => ({ value: v as { readonly note: string } }),
            },
        }
        const wholeNote = held(object({ note: string }), noteSchema, {
            encode: (v: { readonly note: string }) => v,
            decode: (v: { readonly note: string }) => v,
        })
        expect(() =>
            tableEntry<{ id: string; meta: { readonly note: string } }>()(
                // @ts-expect-error a path cannot go into an adapter
                { PK: ['id'], SK: [{ at: ['meta', 'note'] }] },
                { codec: item(object({ id: string, meta: wholeNote })) },
            ),
        ).toThrow(
            /'meta\.note' is a component of a key, and the codec cannot address that path.*a path cannot go into an adapter/,
        )
    })

    it('refuses an object at a path that the codec writes as a map', () => {
        type Chipped = { id: string; chip: { site: { zone: string } } }
        expect(() =>
            tableEntry<Chipped>()(
                // @ts-expect-error the codec writes the map `site`, and a component is S or N
                { PK: ['id'], SK: [{ at: ['chip', 'site'] }] },
                {
                    codec: item(
                        object({
                            id: string,
                            chip: object({ site: object({ zone: string }) }),
                        }),
                    ),
                },
            ),
        ).toThrow(/as a component/)
    })

    it('refuses a list in an arm of a match', () => {
        type Kennel = {
            id: string
            kind: 'big' | 'small'
            tags: readonly string[]
        }
        expect(() =>
            tableEntry<Kennel>()(
                {
                    PK: ['id'],
                    SK: {
                        discriminator: 'kind',
                        spec: {
                            big: ['id'],
                            // @ts-expect-error the codec writes the list as L
                            small: ['tags'],
                        },
                    },
                },
                {
                    codec: item(
                        object({
                            id: string,
                            kind: string('big', 'small'),
                            tags: array(string),
                        }),
                    ),
                },
            ),
        ).toThrow(/as a component/)
    })
})

/**
 * **A name with a `.` in a key is a path, always.** DynamoDB reads a `.` in a name of an expression as
 * a path separator. An item is a document, so a key reads the path at an item and never the attribute
 * whose own name holds a `.`. A change is a map from a written path to a value, so the given item of
 * an update reads the written name first, and then the walk into a written object.
 */
describe('a name of a key that holds a dot is a path', () => {
    type Kennel = {
        petId: string
        'owner.name': number
        owner: { name: string }
    }
    const kennel: Kennel = {
        petId: 'p1',
        'owner.name': 7,
        owner: { name: 'bob' },
    }
    const codecOf = {
        petId: string,
        'owner.name': number,
        owner: object({ name: string }),
    }

    it('rebuilds a key of a path for a change of the object, with a codec and with none', () => {
        const None = tableEntry<Kennel>()({
            PK: ['petId'],
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        const Coded = tableEntry<Kennel>()(
            { PK: ['petId'], GSI1SK: [{ at: ['owner', 'name'] }] },
            { codec: item(object(codecOf)) },
        )
        const bea = {
            set: { GSI1SK: { S: 'NAME#bea' } },
            remove: [],
        }
        expect(None.unsafeKeyUpdates({ owner: { name: 'bea' } })).toEqual(bea)
        expect(Coded.unsafeKeyUpdates({ owner: { name: 'bea' } })).toEqual(bea)
    })

    it('reads a name with a dot as an attribute, so a write to it leaves a key of the path as it is', () => {
        const None = tableEntry<Kennel>()({
            PK: ['petId'],
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        const Coded = tableEntry<Kennel>()(
            { PK: ['petId'], GSI1SK: [{ at: ['owner', 'name'] }] },
            { codec: item(object(codecOf)) },
        )
        const none = { set: {}, remove: [] }
        expect(None.unsafeKeyUpdates({ 'owner.name': 8 })).toEqual(none)
        expect(Coded.unsafeKeyUpdates({ 'owner.name': 8 })).toEqual(none)
    })

    it('gives the transform of a component the value at the path, and types its parameter as the type at the path', () => {
        type Optional = {
            petId: string
            'owner.name'?: number
            owner: { name: string }
        }
        const Pets = tableEntry<Optional>()({
            PK: ['petId'],
            SK: [
                {
                    at: ['owner', 'name'],
                    value: (name: string) => name.toUpperCase(),
                    default: '',
                },
            ],
        })
        expect(
            Pets.unsafeToEntry({ petId: 'p1', owner: { name: 'bob' } }).SK,
        ).toBe('NAME#BOB')
        tableEntry<Optional>()({
            PK: ['petId'],
            SK: [
                {
                    at: ['owner', 'name'],
                    // @ts-expect-error the parameter is the string at the path, and not the number of the attribute
                    value: (name: number) => name + 1,
                    default: 0,
                },
            ],
        })
    })

    it('refuses a path below a refinement, in the type and at construction, for a name that the codec also declares whole', () => {
        const Owner = refine(
            object({ name: string }),
            (o: { readonly name: string }): o is { readonly name: string } =>
                o.name !== '',
        )
        expect(() =>
            tableEntry<{
                petId: string
                'owner.name'?: string
                owner: { name: string }
            }>()(
                {
                    PK: ['petId'],
                    // @ts-expect-error the path enters a refinement, and the attribute of the whole name is no reading
                    GSI1PK: { at: ['owner', 'name'] },
                },
                {
                    codec: item(
                        object({
                            petId: string,
                            'owner.name': optional(string),
                            owner: Owner,
                        }),
                    ),
                },
            ),
        ).toThrow(/cannot address that path/)
    })

    const Open = item(
        object({ petId: string, owner: object({ name: string }) }, [
            string,
            optional(string),
        ]),
    )
    type OpenPet = ReturnType<typeof Open.unsafeDecode>
    type OpenKeys = { petId: string; owner: { name: string } }

    it('reads the path over an open codec, where the rest holds no attribute of the whole name', () => {
        const Pets = tableEntry<OpenPet, never, OpenKeys>()(
            { PK: ['petId'], GSI1PK: { at: ['owner', 'name'] } },
            { codec: Open },
        )
        expect(
            Pets.unsafeToItem({ petId: 'p1', owner: { name: 'bob' } }).GSI1PK,
        ).toEqual({ S: 'bob' })
    })

    it('prints the object at the path on each route, for a pet that holds the name of the path in the rest', () => {
        const Pets = tableEntry<OpenPet, never, OpenKeys>()(
            { PK: ['petId'], GSI1SK: [{ at: ['owner', 'name'] }] },
            { codec: Open },
        )
        const pet: OpenPet = {
            petId: 'p1',
            'owner.name': 'ann',
            owner: { name: 'bob' },
        }
        expect(Pets.unsafeToItem(pet).GSI1SK).toEqual({ S: 'NAME#bob' })
        expect(Pets.unsafeToEntry(pet).GSI1SK).toBe('NAME#bob')
        expect(Pets.unsafeKeys(['GSI1SK'], pet)).toEqual({
            GSI1SK: { S: 'NAME#bob' },
        })
        expect(Pets.unsafeKeyUpdates({ owner: { name: 'bea' } })).toEqual({
            set: { GSI1SK: { S: 'NAME#bea' } },
            remove: [],
        })
        // the rest of the open codec holds 'owner.name' as an attribute, and the key reads the path
        expect(Pets.unsafeKeyUpdates({ 'owner.name': 'cat' })).toEqual({
            set: {},
            remove: [],
        })
    })

    it('refuses a path that an entity with the attribute of a dotted name does not hold, in the type and at construction', () => {
        type Flat = { petId: string; 'owner.name': string }
        // an entry with no codec holds no declaration at run time, so the type is the one refusal
        tableEntry<Flat>()({
            PK: ['petId'],
            // @ts-expect-error the entity holds the attribute 'owner.name' and no path `owner`, `name`
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        expect(() =>
            tableEntry<Flat>()(
                {
                    PK: ['petId'],
                    // @ts-expect-error the entity holds the attribute 'owner.name' and no path `owner`, `name`
                    GSI1SK: [{ at: ['owner', 'name'] }],
                },
                {
                    codec: item(
                        object({ petId: string, 'owner.name': string }),
                    ),
                },
            ),
        ).toThrow(/the codec cannot address that path/)
        // the attribute itself is a name of the key
        const Named = tableEntry<Flat>()({
            PK: ['petId'],
            GSI1SK: ['owner.name'],
        })
        expect(Named.unsafeKey('GSI1SK', { 'owner.name': 'bea' })).toBe(
            'OWNER.NAME#bea',
        )
    })

    it('reads a component through the first name when the codec decides an attribute of a dotted name', () => {
        type Decided = {
            petId: string
            'owner.name': 'x'
            owner: { name: string }
        }
        const Pets = tableEntry<Decided>()(
            { PK: ['petId'], GSI1SK: [{ at: ['owner', 'name'] }] },
            {
                codec: item(
                    object({
                        petId: string,
                        'owner.name': string('x'),
                        owner: object({ name: string }),
                    }),
                ),
            },
        )
        expect(
            Pets.unsafeToItem({
                petId: 'p1',
                'owner.name': 'x',
                owner: { name: 'bob' },
            }).GSI1SK,
        ).toEqual({ S: 'NAME#bob' })
        expect(Pets.unsafeKeyUpdates({ owner: { name: 'bea' } })).toEqual({
            set: { GSI1SK: { S: 'NAME#bea' } },
            remove: [],
        })
    })

    it('refuses a component that the codec writes as BOOL at the path', () => {
        expect(() =>
            tableEntry<{ petId: string; owner: { flag: boolean } }>()(
                {
                    PK: ['petId'],
                    // @ts-expect-error the codec writes the path as BOOL
                    SK: ['petId', { at: ['owner', 'flag'] }],
                },
                {
                    codec: item(
                        object({
                            petId: string,
                            owner: object({ flag: boolean }),
                        }),
                    ),
                },
            ),
        ).toThrow(/writes it as BOOL/)
    })

    it('refuses a component of a match arm that only its variant holds, where the codec writes it as BOOL', () => {
        type Row =
            | { id: string; kind: 'dog'; breed: string }
            | { id: string; kind: 'cat'; indoor: boolean }
        expect(() =>
            tableEntry<Row>()(
                {
                    PK: ['id'],
                    SK: {
                        discriminator: 'kind',
                        // @ts-expect-error the codec writes indoor as BOOL, and only the cat holds indoor
                        spec: { dog: ['breed'], cat: ['indoor'] },
                    },
                },
                {
                    codec: item(
                        discriminatedUnion('kind', [
                            object({
                                id: string,
                                kind: string('dog'),
                                breed: string,
                            }),
                            object({
                                id: string,
                                kind: string('cat'),
                                indoor: boolean,
                            }),
                        ]),
                    ),
                },
            ),
        ).toThrow(/writes it as BOOL/)
    })
    it('types the key of toEntry at the path, for a key of one attribute and for a list', () => {
        const Pets = tableEntry<Kennel>()({
            PK: ['petId'],
            GSI1PK: { at: ['owner', 'name'] },
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        const entry = Pets.unsafeToEntry(kennel)
        expectTypeOf(entry.GSI1PK).toEqualTypeOf<string>()
        expectTypeOf(entry.GSI1SK).toEqualTypeOf<`NAME#${string}`>()
        expect(entry.GSI1PK).toBe('bob')
    })

    it('reads the object at the path in the parameter of key, and refuses the attribute of the whole name', () => {
        const Pets = tableEntry<Kennel>()({
            PK: ['petId'],
            GSI1PK: { at: ['owner', 'name'] },
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        expect(Pets.unsafeKey('GSI1PK', { owner: { name: 'bob' } })).toBe('bob')
        expect(Pets.unsafeKey('GSI1SK', { owner: { name: 'bob' } })).toBe(
            'NAME#bob',
        )
        // @ts-expect-error a key of one attribute at 'owner.name' reads the path, and the run time reads no value at the whole name
        const one = Pets.unsafeKey('GSI1PK', { 'owner.name': 7 })
        expect(one).toBeUndefined()
        // @ts-expect-error a list that holds 'owner.name' reads the path, and the run time finds no value at the path
        const list = () => Pets.unsafeKey('GSI1SK', { 'owner.name': 7 })
        expect(list).toThrow(/Attribute owner\.name not found/)
        // the attribute of the whole name is no input of the key: the type states nothing of its value, and the run time does not read it
        expect(
            Pets.unsafeKey('GSI1SK', {
                owner: { name: 'bob' },
                'owner.name': 'any text',
            }),
        ).toBe('NAME#bob')
    })

    it('gives the type and the text at the path to a call of key whose attributes hold both names, for a literal object and for a value of the entity type', () => {
        const Pets = tableEntry<Kennel>()({
            PK: ['petId'],
            GSI1PK: { at: ['owner', 'name'] },
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        const both = {
            petId: 'p1',
            'owner.name': 7,
            owner: { name: 'bob' },
        } as const
        expectTypeOf(Pets.unsafeKey('GSI1PK', both)).toEqualTypeOf<'bob'>()
        expect(Pets.unsafeKey('GSI1PK', both)).toBe('bob')
        expectTypeOf(Pets.unsafeKey('GSI1PK', kennel)).toEqualTypeOf<string>()
        expect(Pets.unsafeKey('GSI1PK', kennel)).toBe('bob')
        expectTypeOf(Pets.unsafeKey('GSI1SK', both)).toEqualTypeOf<'NAME#bob'>()
        expect(Pets.unsafeKey('GSI1SK', kennel)).toBe('NAME#bob')
    })

    it('gives the type and the text at the path to the arm of a match that is one name with a `.`, where the attributes hold both names', () => {
        type Owned =
            | {
                  petId: string
                  'owner.name': number
                  owner: { kind: 'P'; name: string }
              }
            | {
                  petId: string
                  'owner.name': number
                  owner: { kind: 'Q'; id: string }
              }
        const Pets = tableEntry<Owned>()({
            PK: ['petId'],
            GSI1PK: {
                discriminator: ['owner', 'kind'],
                spec: { P: { at: ['owner', 'name'] }, Q: 'petId' },
            },
        })
        const both = {
            petId: 'p1',
            'owner.name': 7,
            owner: { kind: 'P', name: 'bob' },
        } as const
        expectTypeOf(Pets.unsafeKey('GSI1PK', both)).toEqualTypeOf<'bob'>()
        expect(Pets.unsafeKey('GSI1PK', both)).toBe('bob')
    })
})

describe('the label of a record is its tag, as a literal in the type and as text at run time', () => {
    it('prints the tag at a name, and the type states the literal with no `as const`', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: 'name', tag: 'T' }],
        })
        expectTypeOf(Pets.unsafeKey('SK', rex)).toEqualTypeOf<`T#${string}`>()
        expect(Pets.unsafeKey('SK', rex)).toBe('T#rex')
    })

    it('prints the tag at a name with a function, and the type states the literal', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: 'name', tag: 'T', value: (name: string) => name }],
        })
        expectTypeOf(Pets.unsafeKey('SK', rex)).toEqualTypeOf<`T#${string}`>()
        expect(Pets.unsafeKey('SK', rex)).toBe('T#rex')
    })

    it('prints the tag at a path in place of the last name, and the type states the literal', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: ['shelter', 'code'], tag: 'AT' }],
        })
        expectTypeOf(Pets.unsafeKey('SK', rex)).toEqualTypeOf<`AT#${string}`>()
        expect(Pets.unsafeKey('SK', rex)).toBe('AT#c1')
    })

    it('prints the tag in an arm of a match, and the type states the literal of each arm', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: {
                discriminator: 'kind',
                spec: {
                    X: [{ at: 'name', tag: 'EX' }],
                    Y: [{ at: 'name', tag: 'WHY' }],
                },
            },
        })
        expectTypeOf(Pets.unsafeKey('SK', rex)).toEqualTypeOf<
            `EX#${string}` | `WHY#${string}`
        >()
        expect(Pets.unsafeKey('SK', rex)).toBe('EX#rex')
        expect(Pets.unsafeKey('SK', { ...rex, kind: 'Y' })).toBe('WHY#rex')
    })

    it('prints the name of the attribute where the record has no tag', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: 'name', value: (name: string) => name.toUpperCase() }],
        })
        expectTypeOf(
            Pets.unsafeKey('SK', rex),
        ).toEqualTypeOf<`NAME#${string}`>()
        expect(Pets.unsafeKey('SK', rex)).toBe('NAME#REX')
    })

    it('prints one segment where the tag is false, and the type counts one segment', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: 'name', tag: false, value: (name: string) => name }],
        })
        expectTypeOf(Pets.unsafeKey('SK', rex)).toEqualTypeOf<string>()
        expect(Pets.unsafeKey('SK', rex)).toBe('rex')
    })

    it('prints the default under the tag where the value is absent, and the value where it is present', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: 'note', tag: 'N', default: 'none' }],
        })
        expectTypeOf(Pets.unsafeKey('SK', rex)).toEqualTypeOf<`N#${string}`>()
        expect(Pets.unsafeKey('SK', rex)).toBe('N#none')
        expect(Pets.unsafeKey('SK', { ...rex, note: 'z' })).toBe('N#z')
    })

    it('reads the default through the function, where the value is absent', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [
                {
                    at: 'note',
                    tag: false,
                    value: (note: string) => note.trim(),
                    default: ' none ',
                },
            ],
        })
        expect(Pets.unsafeKey('SK', rex)).toBe('none')
        expect(Pets.unsafeKey('SK', { ...rex, note: ' z ' })).toBe('z')
    })

    it('prints an empty segment where the function gives null, after the tag', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: 'name', tag: 'T', value: () => null }],
        })
        expectTypeOf(Pets.unsafeKey('SK', rex)).toEqualTypeOf<'T#'>()
        expect(Pets.unsafeKey('SK', rex)).toBe('T#')
    })
})

describe('a tag that cannot print as one segment is refused where the schema is read', () => {
    it('refuses a tag that holds the separator, and names the tag and the separator', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                SK: [{ at: 'name', tag: 'A#B' }],
            }),
        )
        expect(refused.kind).toBe('refused')
        expect(refused.message).toContain(
            "the tag of name holds the separator '#'",
        )
    })

    it('refuses a tag that holds the separator that the options give, and only that one', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()(
                { PK: ['petId'], SK: [{ at: 'name', tag: 'A-B' }] },
                { separator: '-' },
            ),
        )
        expect(refused.message).toContain("holds the separator '-'")
        expect(() =>
            tableEntry<Pet>()(
                { PK: ['petId'], SK: [{ at: 'name', tag: 'A#B' }] },
                { separator: '-' },
            ),
        ).not.toThrow()
    })

    it('refuses a tag in an arm of a match', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                SK: {
                    discriminator: 'kind',
                    spec: { X: [{ at: 'name', tag: 'A#B' }], Y: ['name'] },
                },
            }),
        )
        expect(refused.message).toContain('holds the separator')
    })

    it('refuses the empty text as a tag, and says that false is the form with no tag', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                SK: [{ at: 'name', tag: '' }],
            }),
        )
        expect(refused.message).toContain('a non-empty text, or false')
    })

    it('refuses a tag that is no text', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error a tag is a text, or false
                SK: [{ at: 'name', tag: 5 }],
            }),
        )
        expect(refused.message).toContain('a non-empty text, or false')
    })
})

describe('a component is a name or a record', () => {
    it('refuses an array, and names the record form', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error an array is no component: write a record
                SK: [['name', (name: string) => name]],
            }),
        )
        expect(refused.kind).toBe('refused')
        expect(refused.message).toContain('a component is a name or a record')
        expect(refused.message).toContain("{ at: 'name'")
    })

    it('refuses an array in an arm of a match', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error an array is no component: write a record
                SK: {
                    discriminator: 'kind',
                    spec: {
                        X: [['name', { tag: 'T' }]],
                        Y: ['name'],
                    },
                },
            }),
        )
        expect(refused.message).toContain('a component is a name or a record')
    })

    it('refuses a property that the record does not have', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error a component record holds at, tag, value and default
                SK: [{ at: 'name', tags: 'T' }],
            }),
        )
        expect(refused.message).toContain("and no 'tags'")
    })

    it('refuses a property that the record does not have, in an arm of a match', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error a component record holds at, tag, value and default
                SK: {
                    discriminator: 'kind',
                    spec: { X: [{ at: 'name', defualt: 'n' }], Y: ['name'] },
                },
            }),
        )
        expect(refused.message).toContain("and no 'defualt'")
    })

    it('refuses a record with no attribute at `at`', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error a record names its attribute at `at`
                SK: [{ tag: 'T' }],
            }),
        )
        expect(refused.message).toContain('at `at`')
    })

    it('refuses a value that is no function', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error a transform is a function
                SK: [{ at: 'name', value: 'x' }],
            }),
        )
        expect(refused.message).toContain('is a function')
    })

    it('refuses a key spec that is no name, no path, no list, no null and no match', () => {
        const refused = refusal(() =>
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error a key spec is a name, a path, a list of components, null, or a match
                SK: { invalid: 'logic' },
            }),
        )
        expect(refused.message).toBe(
            "'SK': a key spec is a name, a path, a list of components, null, or a match",
        )
    })
})

describe('A component of a key is the stored text of its attribute, in the type and at run time', () => {
    const schema = <T>(is: (v: unknown) => v is T): StandardSchemaV1<T> => ({
        '~standard': {
            version: 1,
            vendor: 'test',
            validate: (v) =>
                is(v) ? { value: v } : { issues: [{ message: 'no' }] },
        },
    })

    const Adopted = held(
        string('Y', 'N'),
        schema((v): v is boolean => typeof v === 'boolean'),
        {
            encode: (b: boolean) => (b ? 'Y' : 'N'),
            decode: (s: string) => s === 'Y',
        },
    )

    const Born = held(
        string,
        schema((v): v is Date => v instanceof Date),
        {
            encode: (d: Date) => d.toISOString(),
            decode: (s: string) => new Date(s),
        },
    )

    type Pet = { petId: string; adopted: boolean }

    const Pets = tableEntry<Pet>()(
        { PK: ['petId'], SK: ['adopted'] },
        { codec: item(object({ petId: string, adopted: Adopted })) },
    )

    it('names the stored text of a key of one attribute that one variant of a union codec writes', () => {
        type Variant =
            | { petId: string; kind: 'a'; adopted: boolean }
            | { petId: string; kind: 'b'; adopted?: undefined }
        const Variants = tableEntry<Variant>()(
            { PK: ['petId'], SK: 'adopted' },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            petId: string,
                            kind: string('a'),
                            adopted: Adopted,
                        }),
                        object({ petId: string, kind: string('b') }),
                    ]),
                ),
            },
        )
        const key = Variants.unsafeKey('SK', { adopted: true })
        expectTypeOf(key).toEqualTypeOf<'Y' | 'N'>()
        expect(key).toBe('Y')
    })

    describe('the type of a key component under an adapter of a caller', () => {
        it('names the stored literal on key, toEntry, infer and fromEntry, as the run time prints it', () => {
            const key = Pets.unsafeKey('SK', { adopted: true })
            expectTypeOf(key).toEqualTypeOf<'ADOPTED#Y' | 'ADOPTED#N'>()
            expect(key).toBe('ADOPTED#Y')
            const entry = Pets.unsafeToEntry({ petId: 'p1', adopted: false })
            expectTypeOf(entry.SK).toEqualTypeOf<'ADOPTED#Y' | 'ADOPTED#N'>()
            expect(entry.SK).toBe('ADOPTED#N')
            expectTypeOf(Pets.infer.SK).toEqualTypeOf<
                'ADOPTED#Y' | 'ADOPTED#N'
            >()
            // `fromEntry` takes the entry as it is stored, so its key attribute holds the stored literal
            type Stored = Parameters<typeof Pets.fromEntry>[0]
            expectTypeOf<Stored['SK']>().toEqualTypeOf<
                'ADOPTED#Y' | 'ADOPTED#N'
            >()
            expectTypeOf<Stored['adopted']>().toEqualTypeOf<boolean>()
            // `path` names the attribute of the entity, which holds the caller's value
            const Plain = tableEntry<Pet>()({ PK: ['petId'], SK: ['adopted'] })
            expectTypeOf(Pets.path().adopted).toEqualTypeOf<
                ReturnType<typeof Plain.path>['adopted']
            >()
        })

        it('prints a plain field as its value, beside the adapter', () => {
            expectTypeOf(
                Pets.unsafeKey('PK', { petId: 'p1' }),
            ).toEqualTypeOf<'PETID#p1'>()
        })

        it('names string where the inner term pins no literal', () => {
            const Visits = tableEntry<{ petId: string; at: Date }>()(
                { PK: ['petId'], SK: ['at'] },
                { codec: item(object({ petId: string, at: Born })) },
            )
            const key = Visits.unsafeKey('SK', { at: new Date(0) })
            expectTypeOf(key).toEqualTypeOf<`AT#${string}`>()
            expect(key).toBe('AT#1970-01-01T00:00:00.000Z')
        })

        it('names the stored literal for the variants of a union', () => {
            type Dog = { kind: 'dog'; petId: string; adopted: boolean }
            type Cat = { kind: 'cat'; petId: string; adopted: boolean }
            const Both = tableEntry<Dog | Cat>()(
                { PK: ['petId'], SK: ['adopted'] },
                {
                    codec: item(
                        discriminatedUnion('kind', [
                            object({
                                kind: string('dog'),
                                petId: string,
                                adopted: Adopted,
                            }),
                            object({
                                kind: string('cat'),
                                petId: string,
                                adopted: Adopted,
                            }),
                        ]),
                    ),
                },
            )
            expectTypeOf(Both.unsafeKey('SK', { adopted: true })).toEqualTypeOf<
                'ADOPTED#Y' | 'ADOPTED#N'
            >()
        })

        it('holds the stored payload in a key of one attribute, on every route', () => {
            const Single = tableEntry<Pet>()(
                { PK: ['petId'], SK: 'adopted' },
                { codec: item(object({ petId: string, adopted: Adopted })) },
            )
            const key = Single.unsafeKey('SK', { adopted: true })
            expectTypeOf(key).toEqualTypeOf<'Y' | 'N'>()
            expect(key).toBe('Y')
            const entry = Single.unsafeToEntry({ petId: 'p1', adopted: false })
            expectTypeOf(entry.SK).toEqualTypeOf<'Y' | 'N'>()
            expect(entry.SK).toBe('N')
            expect(
                Single.unsafeToItem({ petId: 'p1', adopted: false }).SK,
            ).toEqual({
                S: 'N',
            })
            const Visits = tableEntry<{ petId: string; at: Date }>()(
                { PK: ['petId'], SK: 'at' },
                { codec: item(object({ petId: string, at: Born })) },
            )
            const at = new Date(0)
            expectTypeOf(Visits.unsafeKey('SK', { at })).toBeString()
            expect(Visits.unsafeToEntry({ petId: 'p1', at }).SK).toBe(
                '1970-01-01T00:00:00.000Z',
            )
        })

        it('keeps the value in a key of one attribute with no adapter of a caller', () => {
            const Aged = tableEntry<{ petId: string; age: number }>()(
                { PK: ['petId'], SK: 'age' },
                { codec: item(object({ petId: string, age: number })) },
            )
            expectTypeOf(Aged.unsafeKey('SK', { age: 3 })).toEqualTypeOf<3>()
            expect(
                native.encode(Aged.unsafeToEntry({ petId: 'p1', age: 3 }).SK),
            ).toEqual({ N: '3' })
        })

        it('prints the stored text of a held number at a path', () => {
            const Hex = held(
                string,
                schema((v): v is number => typeof v === 'number'),
                {
                    encode: (n: number) => n.toString(16),
                    decode: (s: string) => Number.parseInt(s, 16),
                },
            )
            const Chipped = tableEntry<{
                petId: string
                chip: { code: number }
            }>()(
                { PK: ['petId'], SK: [{ at: ['chip', 'code'] }] },
                {
                    codec: item(
                        object({ petId: string, chip: object({ code: Hex }) }),
                    ),
                },
            )
            const key = Chipped.unsafeKey('SK', { chip: { code: 255 } })
            expectTypeOf(key).toEqualTypeOf<`CODE#${string}`>()
            expect(key).toBe('CODE#ff')
            const row = Chipped.unsafeToItem({
                petId: 'p1',
                chip: { code: 255 },
            })
            expect(row.SK).toEqual({ S: 'CODE#ff' })
        })

        it('leaves the entry with no codec as it was', () => {
            const Plain = tableEntry<Pet>()({ PK: ['petId'], SK: ['adopted'] })
            expectTypeOf(
                Plain.unsafeKey('SK', { adopted: true }),
            ).toEqualTypeOf<'ADOPTED#true'>()
        })
    })
})
