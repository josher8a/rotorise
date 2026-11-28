/**
 * A component of a key is the stored text of its attribute.
 *
 * A key prints each component. An object has no text of its own, so two objects print one text and
 * two items share one key. An entry with no codec refuses an object component in the type and at run
 * time, at a name, at a path, and in each arm of a match. An entry with a codec prints the text or
 * the digits that the codec writes, at a name and at a path. The entry refuses a component that the
 * codec writes as another member, at a name and at a path, in the type and at construction.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import { CodecError, tableEntry } from '../../../Rotorise'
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
            } as never)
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

    it('accepts a component that the codec writes as S or N', () => {
        const Aged = tableEntry<{ id: string; age: number }>()(
            { PK: ['id'], SK: ['age'] },
            { codec: item(object({ id: string, age: number })) },
        )
        expect(Aged.unsafeKey('SK', { age: 3 })).toBe('AGE#3')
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

    it('prints the object at the path and not the attribute of the whole name, with a codec and with none', () => {
        const None = tableEntry<Kennel>()({
            PK: ['petId'],
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        const Coded = tableEntry<Kennel>()(
            { PK: ['petId'], GSI1SK: [{ at: ['owner', 'name'] }] },
            { codec: item(object(codecOf)) },
        )
        expect(None.unsafeToEntry(kennel).GSI1SK).toBe('NAME#bob')
        expect(Coded.unsafeToItem(kennel).GSI1SK).toEqual({ S: 'NAME#bob' })
    })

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

    it('prints the object at the path where the attribute of the whole name is absent or undefined', () => {
        type Undefinable = {
            petId: string
            'owner.name'?: number | undefined
            owner: { name: string }
        }
        const Pets = tableEntry<Undefinable>()({
            PK: ['petId'],
            SK: [{ at: ['owner', 'name'] }],
        })
        expect(
            Pets.unsafeToEntry({ petId: 'p1', owner: { name: 'bob' } }).SK,
        ).toBe('NAME#bob')
        expect(
            Pets.unsafeToEntry({
                petId: 'p1',
                'owner.name': undefined,
                owner: { name: 'bob' },
            }).SK,
        ).toBe('NAME#bob')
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
