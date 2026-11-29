/**
 * A key attribute is `S`, `N` or `B`: a key of one attribute has one stored member, and the type refuses the key that has none.
 *
 * A key attribute is `S`, `N` or `B`, and the key of one attribute takes the member of that attribute.
 *
 * A key attribute of DynamoDB is `S`, `N` or `B`. A composite key joins its parts, so it is `S`. A
 * key of one attribute copies the attribute: the value, or the stored payload where the field is
 * under the adapter of a caller. So a number is `N`, a `Uint8Array` is
 * `B`, and an `N` sort key
 * orders by number where an `S` key orders `10` before `9`. Every path that writes a row writes the
 * same member: `toItem`, `keys` and `keyUpdates`. `null` gives no key, as `undefined` does, in every
 * path. A key value that the store refuses is refused, and the refusal names the key and never the
 * value.
 *
 *
 * A key has one stored member, and every write of the key stores that member.
 *
 * The model gives one member to a key name. The host decides the member at construction from the
 * codec, so `toItem`, `keys` and `keyUpdates` write the key under one member, and a match whose arms
 * store the key as two members is refused where the entry is built.
 *
 *
 * A key of one attribute has one member, and the type refuses the key that has none.
 *
 * A key attribute of DynamoDB is `S`, `N` or `B`, and this library writes `S` and `N`. A GSI
 * attribute has one type, so the arms of one key give one member. A key of a top-level attribute of an
 * entry with a codec takes the member that the codec writes for that field, so a decimal that the
 * codec writes as `N` is an `N` key. The refusal lands on the attribute that is wrong, at
 * construction, because a refusal at the first write would leave the schema accepted. A key of a
 * path below the top level has no field of the codec and takes the member that `native` writes.
 *
 *
 * The key that `toEntry` holds is the key that the AWS SDK writes.
 *
 * `toEntry` builds the item that a consumer hands to `marshall` of `@aws-sdk/util-dynamodb`. At an
 * `N` key the SDK writes a `number` within the safe integer range and a `bigint` of any size, and it
 * refuses a `number` outside the range. DynamoDB normalises a number on write, so the key is held as
 * a `number` where the number equals the numeral that `toItem` writes, whatever the spelling: `1e-7`
 * and `0.0000001` are one number. A numeral that is an integer outside the range is held as a
 * `bigint`. A numeral that is no integer, and that no `number` holds, has no form that the SDK
 * writes, so `toEntry` refuses it and points to `toItem`.
 */

import { marshall, unmarshall } from '@aws-sdk/util-dynamodb'
import { describe, expect, expectTypeOf, it } from 'vitest'
import { RotoriseError, tableEntry } from '../../../Rotorise'
import type { Attribute, AttributeMap, AttributeValue } from '../../attribute'
import { DynamoNumber } from '../../attribute'
import {
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    held,
    item,
    item as itemOf,
    nullable,
    number,
    object,
    opaque,
    optional,
    ref,
    scope,
    string,
    union,
} from '../../codec'
import { native } from '../../native'
import type { StandardSchemaV1 } from '../../standard'
import { arbitraryOf, rngFrom, structuralEquals } from '../../testing'

/** What a consumer writes: the narrowing of a result. */
const isError = (value: unknown): value is Error => value instanceof Error

type Pet =
    | { petId: string; status: 'ADOPTED'; owner: string | null; age: number }
    | { petId: string; status: 'AVAILABLE'; shelter: string; age: number }

const Pets = tableEntry<Pet>()({
    PK: ['petId'],
    GSI1SK: 'age',
    GSI2PK: {
        discriminator: 'status',
        spec: { ADOPTED: 'owner', AVAILABLE: ['shelter'] },
    },
})

type Litter = { litterId: string; born: number; name: string }

const Litters = tableEntry<Litter>()(
    { PK: ['litterId'], GSI1SK: 'born' },
    { codec: item(object({ litterId: string, born: number, name: string })) },
)

type Tag = { tagId: Uint8Array; petId: string; nick: string }

const Tags = tableEntry<Tag>()(
    { PK: 'tagId', SK: 'nick' },
    { codec: item(object({ tagId: binary, petId: string, nick: string })) },
)

type Listing = { price: 12.5 | 9; weight: string; petId: string }

const Listings = tableEntry<Listing>()(
    { PK: 'weight', SK: ['petId'] },
    {
        codec: item(
            discriminatedUnion('price', [
                object({ price: number(12.5), weight: decimal, petId: string }),
                object({ price: number(9), weight: decimal, petId: string }),
            ]),
        ),
    },
)

const Measures = tableEntry<{ id: string; value: number }>()(
    { PK: ['id'], SK: 'value' },
    { codec: itemOf(object({ id: string, value: number })) },
)

const Weights = tableEntry<{ id: string; weight: string }>()(
    { PK: ['id'], SK: 'weight' },
    { codec: itemOf(object({ id: string, weight: decimal })) },
)

/** The attribute that the SDK writes for the key alone: the entity holds its own number, past the range. */
const marshalled = (key: unknown): AttributeValue =>
    marshall({ SK: key }).SK as AttributeValue

const written = (row: unknown): AttributeMap => {
    if (row instanceof Error) throw row
    return row as AttributeMap
}

describe('a key of one number attribute is N in every path that writes a row', () => {
    it('toItem writes N, and the composite key stays S', () => {
        const written = Litters.toItem({ litterId: 'l1', born: 9, name: 'a' })
        if (isError(written)) return expect.unreachable()
        expect(written.GSI1SK).toEqual({ N: '9' })
        expect(written.PK).toEqual({ S: 'LITTERID#l1' })
        expectTypeOf(written.GSI1SK).toEqualTypeOf<Attribute<'N'>>()
        expectTypeOf(written.PK).toEqualTypeOf<Attribute<'S'>>()
    })

    it('keyUpdates sets N, the member that toItem writes', () => {
        expect(Litters.unsafeKeyUpdates({ born: 10 }).set).toEqual({
            GSI1SK: { N: '10' },
        })
    })

    it('keys writes N', () => {
        expect(Pets.unsafeKeys(['GSI1SK'], { age: 3 })).toEqual({
            GSI1SK: { N: '3' },
        })
    })

    it('toEntry holds the number as the key that a marshaller writes as N', () => {
        const entry = Pets.unsafeToEntry({
            petId: 'p1',
            status: 'AVAILABLE',
            shelter: 's1',
            age: 3,
        })
        expect(native.encode(entry.GSI1SK)).toEqual({ N: '3' })
    })
})

describe('null gives no key in every path, as undefined does', () => {
    const adopted = {
        petId: 'p1',
        status: 'ADOPTED',
        owner: null,
        age: 3,
    } as const

    it('key gives no key for a null attribute arm', () => {
        expect(Pets.unsafeKey('GSI2PK', adopted)).toBeUndefined()
    })

    it('toEntry omits the key of a null attribute arm', () => {
        expect(Pets.unsafeToEntry(adopted)).not.toHaveProperty('GSI2PK')
    })

    it('keyUpdates removes the key of a null attribute arm', () => {
        expect(
            Pets.unsafeKeyUpdates({ status: 'ADOPTED', owner: null }),
        ).toEqual({
            set: {},
            remove: ['GSI2PK'],
        })
    })

    it('toItem omits the key of a null attribute arm', () => {
        type Owned = { petId: string; owner: string | null }
        const Owned = tableEntry<Owned>()(
            { PK: ['petId'], GSI1PK: 'owner' },
            { codec: item(object({ petId: string, owner: nullable(string) })) },
        )
        const written = Owned.toItem({ petId: 'p1', owner: null })
        if (isError(written)) return expect.unreachable()
        expect(written).not.toHaveProperty('GSI1PK')
    })
})

describe('keys refuses a key that the attributes do not build', () => {
    it('refuses a key of a null attribute, and names the key', () => {
        {
            const refused = Pets.keys(['GSI2PK'], { status: 'ADOPTED' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain(
                    "'GSI2PK' gives no key for these attributes",
                )
        }
    })
})

describe('a key value that the store refuses is refused', () => {
    it('refuses a number that DynamoDB cannot store, and names the key and not the value', () => {
        const refusal = (() => {
            try {
                Pets.unsafeKeys(['GSI1SK'], { age: Number.NaN })
            } catch (error) {
                return error
            }
        })()
        expect(refusal).toBeInstanceOf(CodecError)
        expect(String(refusal)).toContain("'GSI1SK'")
        expect(String(refusal)).not.toContain('NaN')
    })
})

describe('a key of one Uint8Array attribute is B in every path that writes a row', () => {
    const tagId = new Uint8Array([1, 2, 3])

    it('toItem writes B', () => {
        const written = Tags.toItem({ tagId, petId: 'p1', nick: 'Rex' })
        if (isError(written)) return expect.unreachable()
        expect(written.PK).toEqual({ B: tagId })
        expectTypeOf(written.PK).toEqualTypeOf<Attribute<'B'>>()
    })

    it('keys writes B', () => {
        expect(Tags.unsafeKeys(['PK', 'SK'], { tagId, nick: 'Rex' })).toEqual({
            PK: { B: tagId },
            SK: { S: 'Rex' },
        })
    })

    it('a key with no codec writes B for a Uint8Array', () => {
        const Chips = tableEntry<{ chip: Uint8Array }>()({ GSI1PK: 'chip' })
        expect(Chips.unsafeKeys(['GSI1PK'], { chip: tagId })).toEqual({
            GSI1PK: { B: tagId },
        })
    })
})

describe('a key attribute of DynamoDB is S, N or B, at a path as at a name', () => {
    type Chipped = { petId: string; tag: { chip: Uint8Array } }
    const chip = new Uint8Array([1, 2])
    const pet = { petId: 'p1', tag: { chip } }
    const Plain = tableEntry<Chipped>()({
        PK: ['petId'],
        GSI1PK: { at: ['tag', 'chip'] },
    })
    const Coded = tableEntry<Chipped>()(
        { PK: ['petId'], GSI1PK: { at: ['tag', 'chip'] } },
        {
            codec: item(
                object({ petId: string, tag: object({ chip: binary }) }),
            ),
        },
    )

    it('writes B in keys, with a codec and with none', () => {
        expect(Plain.unsafeKeys(['GSI1PK'], pet)).toEqual({
            GSI1PK: { B: chip },
        })
        expect(Coded.unsafeKeys(['GSI1PK'], pet)).toEqual({
            GSI1PK: { B: chip },
        })
    })

    it('writes B in toItem with a codec, and keeps the bytes in toEntry with none', () => {
        expect(Plain.unsafeToEntry(pet).GSI1PK).toBe(chip)
        expect(Coded.unsafeToItem(pet).GSI1PK).toEqual({ B: chip })
    })

    it('writes B in keyUpdates, with a codec and with none', () => {
        expect(Plain.unsafeKeyUpdates({ tag: { chip } }).set).toEqual({
            GSI1PK: { B: chip },
        })
        expect(Coded.unsafeKeyUpdates({ tag: { chip } }).set).toEqual({
            GSI1PK: { B: chip },
        })
    })
})

describe('DynamoDB refuses an empty key value, so the run time refuses it', () => {
    it('refuses an empty string key, and names the key and not the value', () => {
        {
            const refused = Tags.keys(['SK'], { nick: '' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain(
                    "Key SK: the attribute 'nick' is empty, so the key is empty.",
                )
        }
    })

    it('refuses an empty Uint8Array key', () => {
        {
            const refused = Tags.keys(['PK'], { tagId: new Uint8Array() })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain(
                    "'PK' is built from a value that DynamoDB cannot store as a key",
                )
        }
    })

    it('keyUpdates refuses an empty key, where the update writes a key that DynamoDB refuses', () => {
        {
            const refused = Tags.keyUpdates({ nick: '' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain(
                    "'SK' cannot be rebuilt from this change: Key SK: the attribute 'nick' is empty, so the key is empty.",
                )
        }
    })

    it('toEntry refuses an empty key, which a marshaller writes as a key that DynamoDB refuses', () => {
        {
            const refused = Tags.toEntry({
                tagId: new Uint8Array([1]),
                petId: 'p1',
                nick: '',
            })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain(
                    "Key SK: the attribute 'nick' is empty, so the key is empty.",
                )
        }
        {
            const refused = Tags.toEntry({
                tagId: new Uint8Array(),
                petId: 'p1',
                nick: 'Rex',
            })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain(
                    "'PK' is built from a value that DynamoDB cannot store as a key",
                )
        }
        {
            const Chips = tableEntry<{ chip: Uint8Array }>()({ GSI1PK: 'chip' })
            const refused = Chips.toEntry({ chip: new Uint8Array() })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain(
                    "'GSI1PK' is built from a value that DynamoDB cannot store as a key",
                )
        }
    })

    it('toItem returns the refusal of an empty key, where the item has no key that DynamoDB stores', () => {
        const refused = Tags.toItem({
            tagId: new Uint8Array([1]),
            petId: 'p1',
            nick: '',
        })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                refused.kind,
            )
    })
})

describe('a key has the one member that construction decided', () => {
    /**
     * `opaque` states no member in its term, so a union of `string` and `opaque` decides `S` at
     * construction. A `Uint8Array` that reaches the write past the type is a value that `opaque`
     * writes as `B`. A key of another member than the decided member would give a table one key
     * attribute of two types, so the write refuses it and names the key.
     */
    it('refuses a write at another member than the decided member, and names the key', () => {
        const Mixed = tableEntry<{ id: string; name: string }>()(
            { PK: 'id' },
            {
                codec: item(
                    object({
                        id: union([string, opaque]) as unknown as typeof string,
                        name: string,
                    }),
                ),
            },
        )
        const past = new Uint8Array([1]) as never
        const refused = Mixed.toItem({ id: past, name: 'x' })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.message).toContain(
                "'PK' is built from a value that DynamoDB cannot store as a key",
            )
    })
})

describe('a key follows its attribute in every path that writes a row', () => {
    const dateSchema: StandardSchemaV1<Date> = {
        '~standard': {
            version: 1,
            vendor: 'handwritten',
            validate: (value) =>
                value instanceof Date
                    ? { value }
                    : { issues: [{ message: 'not a Date' }] },
        },
    }
    const bornAt = held(string, dateSchema, {
        encode: (day: Date) => day.toISOString(),
        decode: (text: string) => new Date(text),
    })
    const Born = tableEntry<{ petId: string; bornAt: Date }>()(
        { PK: ['petId'], SK: 'bornAt' },
        { codec: item(object({ petId: string, bornAt })) },
    )
    const day = new Date('2020-01-01T00:00:00.000Z')

    it('toItem writes the key that the codec writes for a held Date, as keys does', () => {
        const written = Born.unsafeToItem({ petId: 'p1', bornAt: day })
        expect(written.SK).toEqual({ S: '2020-01-01T00:00:00.000Z' })
        expect(Born.unsafeKeys(['SK'], { bornAt: day })).toEqual({
            SK: { S: '2020-01-01T00:00:00.000Z' },
        })
    })

    it('toEntry holds the key that toItem writes for a held Date, and refuses nothing that toItem writes', () => {
        expect(Born.unsafeToEntry({ petId: 'p1', bornAt: day }).SK).toBe(
            '2020-01-01T00:00:00.000Z',
        )
        const past = 2 ** 60
        expect(
            Litters.unsafeToItem({ litterId: 'l1', born: past, name: 'a' })
                .GSI1SK,
        ).toEqual({ N: String(past) })
        expect(
            native.encode(
                Litters.unsafeToEntry({ litterId: 'l1', born: past, name: 'a' })
                    .GSI1SK,
            ),
        ).toEqual({ N: String(past) })
    })
})

/**
 * **Every route gives one answer for each key name**, over generated entities. A key has five
 * routes: the builder `keys`, the update of `keyUpdates`, the entry of `toEntry`, the write of the
 * item, and the written item that holds the attribute. For each draw and each key name, `keys` is
 * called with that name alone, and exactly one of three rows holds.
 *
 * - **some**: `keys`, `toItem` and `keyUpdates.set` give one attribute, equal by member and text,
 *   and the marshalled `toEntry` is that attribute. Where the key is one attribute of the codec, the
 *   attribute is the one that the written item holds at the field or at the path.
 * - **none**: `keys` refuses with "gives no key", `toItem` and `toEntry` lack the name, and
 *   `keyUpdates.remove` holds it.
 * - **refused**: every route refuses with one reason.
 *
 * A draw that is refused is counted and pinned, not skipped: a string that holds the separator cannot
 * be a part of a composite key. A name that one route answers as another route does not is a failure.
 * `toEntry` holds the carrier of each key, so `native.encode` of the held key is the key that
 * `toItem` writes, for an `N` key and for a number past the safe range.
 */
describe('keys and toItem write one key for each key name, over generated entities', () => {
    const dateSchema: StandardSchemaV1<Date> = {
        '~standard': {
            version: 1,
            vendor: 'handwritten',
            validate: (value) =>
                value instanceof Date
                    ? { value }
                    : { issues: [{ message: 'not a Date' }] },
        },
    }
    // a drawn string is rarely a date, so the held side draws one
    const bornOn = held(string, dateSchema, {
        encode: (day: Date) => day.toISOString(),
        decode: (text: string) => new Date(text),
        arbitrary: (rng) => new Date(Math.floor(rng() * 4e12)),
    })
    type Route = {
        readonly codec: unknown
        readonly unsafeKeys: (
            names: readonly string[],
            attributes: never,
        ) => Record<string, unknown>
        readonly unsafeKeyUpdates: (changed: never) => {
            readonly set: Record<string, unknown>
            readonly remove: readonly string[]
        }
        readonly unsafeToEntry: (item: never) => Record<string, unknown>
        readonly toItem: (item: never) => unknown
    }
    type Priced =
        | { kind: 'DOG'; petId: string; price: string }
        | { kind: 'CAT'; petId: string; price: string }
    const pricedVariants = () =>
        item(
            discriminatedUnion('kind', [
                object({ kind: string('DOG'), petId: string }, [
                    string,
                    optional(decimal),
                ]),
                object({ kind: string('CAT'), petId: string }, [
                    string,
                    optional(decimal),
                ]),
            ]),
        )
    const drawPriced = (rng: () => number) => ({
        kind: rng() < 0.5 ? 'DOG' : 'CAT',
        petId: `p${Math.floor(rng() * 9)}`,
        price: `${1 + Math.floor(rng() * 90)}.5`,
    })
    const isoAt = held(string, dateSchema, {
        encode: (day: Date) => day.toISOString(),
        decode: (text: string) => new Date(text),
        arbitrary: (rng) => new Date(Math.floor(rng() * 4e12)),
    })
    const epochAt = held(string, dateSchema, {
        encode: (day: Date) => String(day.getTime()),
        decode: (text: string) => new Date(Number(text)),
        arbitrary: (rng) => new Date(Math.floor(rng() * 4e12)),
    })
    type Visit =
        | { kind: 'DOG'; petId: string; at: Date }
        | { kind: 'CAT'; petId: string; at: Date }
    const numberSchema: StandardSchemaV1<number> = {
        '~standard': {
            version: 1,
            vendor: 'handwritten',
            validate: (value) =>
                typeof value === 'number'
                    ? { value }
                    : { issues: [{ message: 'not a number' }] },
        },
    }
    const hexed = held(string, numberSchema, {
        encode: (n: number) => n.toString(16),
        decode: (text: string) => Number.parseInt(text, 16),
        arbitrary: (rng) => Math.floor(rng() * 1e6),
    })
    // a tag that the caller writes as another literal: 'dog' is stored as 'D'
    const Dog = held(string('D'), string('dog'), {
        encode: (_: 'dog') => 'D' as const,
        decode: (_: 'D') => 'dog' as const,
    })
    const unionOf = (dog: unknown) =>
        item(
            discriminatedUnion('kind', [
                object({
                    kind: dog as never,
                    petId: string,
                    chip: hexed,
                    at: isoAt,
                }),
                object({
                    kind: string('cat'),
                    petId: string,
                    chip: hexed,
                    at: isoAt,
                }),
            ] as never),
        )
    const { Pets: refUnion } = scope({
        Pets: discriminatedUnion('kind', [
            object({
                kind: ref('DogTag'),
                petId: string,
                chip: hexed,
                at: isoAt,
            }),
            object({
                kind: string('cat'),
                petId: string,
                chip: hexed,
                at: isoAt,
            }),
        ] as never),
        DogTag: Dog,
    } as never) as { Pets: never }
    /** An entry that the type need not admit, as the entities under a caller tag are. */
    const route = (schema: unknown, codec?: unknown): Route =>
        tableEntry<Record<string, unknown>>()(
            schema as never,
            (codec === undefined ? undefined : { codec }) as never,
        ) as unknown as Route
    const entries: Record<
        string,
        {
            entry: () => Route
            names: readonly string[]
            draw?: (rng: () => number) => unknown
            /** The field or the path that a key of one attribute is, by key name. */
            attribute?: Record<string, string>
        }
    > = {
        Tagged: {
            entry: () =>
                tableEntry<Visit>()(
                    { PK: ['petId'], GSI1SK: 'at' },
                    {
                        codec: item(
                            discriminatedUnion('kind', [
                                object({
                                    kind: string('DOG'),
                                    petId: string,
                                    at: isoAt,
                                }),
                                object({
                                    kind: string('CAT'),
                                    petId: string,
                                    at: isoAt,
                                }),
                            ]),
                        ),
                    },
                ) as unknown as Route,
            names: ['PK', 'GSI1SK'],
            attribute: { GSI1SK: 'at' },
        },
        TaggedComposite: {
            entry: () =>
                tableEntry<Visit>()(
                    { PK: ['petId'], GSI1SK: ['at'] },
                    {
                        codec: item(
                            discriminatedUnion('kind', [
                                object({
                                    kind: string('DOG'),
                                    petId: string,
                                    at: isoAt,
                                }),
                                object({
                                    kind: string('CAT'),
                                    petId: string,
                                    at: isoAt,
                                }),
                            ]),
                        ),
                    },
                ) as unknown as Route,
            names: ['PK', 'GSI1SK'],
        },
        TaggedRest: {
            entry: () =>
                tableEntry<Priced>()(
                    { PK: ['petId'], GSI1SK: 'price' },
                    { codec: pricedVariants() as never },
                ) as unknown as Route,
            names: ['PK', 'GSI1SK'],
            attribute: { GSI1SK: 'price' },
            draw: drawPriced,
        },
        TaggedRestComposite: {
            entry: () =>
                tableEntry<Priced>()(
                    { PK: ['petId'], GSI1SK: ['kind', 'price'] },
                    { codec: pricedVariants() as never },
                ) as unknown as Route,
            names: ['PK', 'GSI1SK'],
            draw: drawPriced,
        },
        Rest: {
            entry: () =>
                tableEntry<{ petId: string; price: string }>()(
                    { PK: ['petId'], GSI1SK: 'price' },
                    {
                        codec: item(
                            object({ petId: string }, [
                                string,
                                optional(decimal),
                            ]),
                        ) as never,
                    },
                ) as unknown as Route,
            names: ['PK', 'GSI1SK'],
            attribute: { GSI1SK: 'price' },
            draw: (rng) => ({
                petId: `p${Math.floor(rng() * 9)}`,
                price: `${1 + Math.floor(rng() * 90)}.5`,
            }),
        },
        HeldTag: {
            entry: () =>
                route(
                    {
                        PK: ['petId'],
                        GSI1SK: 'at',
                        SK: ['kind', 'chip'],
                    },
                    unionOf(Dog),
                ),
            names: ['PK', 'GSI1SK', 'SK'],
            attribute: { GSI1SK: 'at' },
        },
        HeldRef: {
            entry: () =>
                route(
                    {
                        PK: ['petId'],
                        GSI1SK: 'at',
                        SK: ['kind', 'chip'],
                    },
                    item(refUnion),
                ),
            names: ['PK', 'GSI1SK', 'SK'],
            attribute: { GSI1SK: 'at' },
        },
        Discriminator: {
            entry: () =>
                route(
                    { PK: ['petId'], GSI1PK: 'kind' },
                    unionOf(string('DOG')),
                ),
            names: ['PK', 'GSI1PK'],
            attribute: { GSI1PK: 'kind' },
        },
        PathNumber: {
            entry: () =>
                route(
                    { PK: ['litterId'], GSI1SK: { at: ['body', 'grams'] } },
                    item(
                        object({
                            litterId: string,
                            body: object({ grams: number }),
                        }),
                    ),
                ),
            names: ['PK', 'GSI1SK'],
            attribute: { GSI1SK: 'body.grams' },
        },
        PathBinary: {
            entry: () =>
                route(
                    { PK: ['litterId'], GSI1SK: { at: ['body', 'chip'] } },
                    item(
                        object({
                            litterId: string,
                            body: object({ chip: binary }),
                        }),
                    ),
                ),
            names: ['PK', 'GSI1SK'],
            attribute: { GSI1SK: 'body.chip' },
        },
        Sparse: {
            entry: () =>
                route(
                    {
                        PK: ['petId'],
                        GSI1SK: {
                            discriminator: 'kind',
                            spec: { dog: 'at', cat: null },
                        },
                    },
                    unionOf(Dog),
                ),
            names: ['PK', 'GSI1SK'],
        },
        HeldComposite: {
            entry: () =>
                tableEntry<{ petId: string; at: Date }>()(
                    { PK: ['petId'], SK: ['at'] },
                    { codec: item(object({ petId: string, at: isoAt })) },
                ) as unknown as Route,
            names: ['PK', 'SK'],
        },
        Born: {
            entry: () =>
                tableEntry<{ petId: string; bornAt: Date }>()(
                    { PK: ['petId'], SK: 'bornAt' },
                    { codec: item(object({ petId: string, bornAt: bornOn })) },
                ) as unknown as Route,
            names: ['PK', 'SK'],
            attribute: { SK: 'bornAt' },
        },
        Litters: {
            entry: () => Litters as unknown as Route,
            names: ['PK', 'GSI1SK'],
            attribute: { GSI1SK: 'born' },
        },
        Prices: {
            entry: () =>
                tableEntry<{ id: string; price: string }>()(
                    { PK: ['id', 'price'] },
                    { codec: item(object({ id: string, price: decimal })) },
                ) as unknown as Route,
            names: ['PK'],
        },
    }
    type Counts = {
        some: number
        none: number
        refused: number
    }
    const pinned: Record<string, Counts> = {
        Tagged: {
            some: 150,
            none: 0,
            refused: 25,
        },
        TaggedComposite: {
            some: 150,
            none: 0,
            refused: 25,
        },
        TaggedRest: {
            some: 200,
            none: 0,
            refused: 0,
        },
        TaggedRestComposite: {
            some: 200,
            none: 0,
            refused: 0,
        },
        Rest: {
            some: 200,
            none: 0,
            refused: 0,
        },
        HeldTag: {
            some: 228,
            none: 0,
            refused: 24,
        },
        HeldRef: {
            some: 228,
            none: 0,
            refused: 24,
        },
        Discriminator: {
            some: 152,
            none: 0,
            refused: 24,
        },
        PathNumber: {
            some: 154,
            none: 0,
            refused: 23,
        },
        PathBinary: {
            some: 134,
            none: 0,
            refused: 33,
        },
        Sparse: {
            some: 119,
            none: 33,
            refused: 24,
        },
        HeldComposite: {
            some: 156,
            none: 0,
            refused: 22,
        },
        Born: {
            some: 156,
            none: 0,
            refused: 22,
        },
        Litters: {
            some: 162,
            none: 0,
            refused: 19,
        },
        Prices: {
            some: 78,
            none: 0,
            refused: 22,
        },
    }

    /** The attribute that a written item holds at a field or at a path. */
    const heldAt = (written: Record<string, unknown>, path: string) => {
        let at: unknown = written
        for (const [index, segment] of path.split('.').entries()) {
            const map = (index === 0 ? at : (at as { M?: unknown })?.M) as
                | Record<string, unknown>
                | undefined
            at = map?.[segment]
        }
        return at
    }
    /**
     * The reason of a refusal of `keyUpdates`, without the key that the step names first. The step
     * puts `'KEY' cannot be rebuilt from this change: ` before the reason of the builder or of the
     * carrier, so the reason is the one that every route gives. The answer is `undefined` where the
     * message does not start with the prefix of the key that refused, so a step that names no key,
     * or another key, fails the comparison.
     */
    const afterKey = (said: string | undefined, key: string) => {
        const prefix = `'${key}' cannot be rebuilt from this change: `
        return said?.startsWith(prefix) ? said.slice(prefix.length) : undefined
    }
    /**
     * The key that the SDK wrote and the key that `toItem` wrote are one key. DynamoDB normalises a
     * number on write, so the digits of an `N` are compared as a number: the SDK writes `1e-7` where
     * `toItem` writes `0.0000001`.
     */
    const sameKey = (written: AttributeValue, expected: unknown): boolean => {
        const key = expected as AttributeValue
        if (written.N !== undefined && key.N !== undefined) {
            const digits = DynamoNumber.from(written.N)
            return digits instanceof DynamoNumber && digits.digits === key.N
        }
        return structuralEquals(written, key)
    }
    const said = (run: () => unknown): { value?: unknown; said?: string } => {
        try {
            return { value: run() }
        } catch (error) {
            return { said: (error as Error).message }
        }
    }

    for (const [
        label,
        { entry: build, names, draw, attribute },
    ] of Object.entries(entries)) {
        it(`holds for ${label}`, () => {
            const entry = build()
            const rng = rngFrom(20261107)
            const count: Counts = {
                some: 0,
                none: 0,
                refused: 0,
            }
            const failures: string[] = []
            for (let at = 0; at < 100; at++) {
                const entity = (
                    draw ? draw(rng) : arbitraryOf(entry.codec as never, rng, 3)
                ) as never
                const where = `${label} ${at}`
                const keyed = Object.fromEntries(
                    names.map((name) => [
                        name,
                        said(() => entry.unsafeKeys([name], entity)[name]),
                    ]),
                )
                const written = said(() => {
                    const result = entry.toItem(entity)
                    if (result instanceof Error) throw result
                    return result as Record<string, unknown>
                })
                const entered = said(() => entry.unsafeToEntry(entity))
                const updated = said(() => entry.unsafeKeyUpdates(entity))
                const refusedBy = names.find(
                    (name) =>
                        keyed[name]?.said !== undefined &&
                        !/gives no key for these attributes/.test(
                            keyed[name]?.said ?? '',
                        ),
                )
                if (refusedBy !== undefined) {
                    // refused: every route refuses with the one reason, and the step of `keyUpdates` names the key
                    const reason = keyed[refusedBy]?.said
                    for (const [route, run] of [
                        ['toItem', written],
                        ['toEntry', entered],
                        ['keyUpdates', updated],
                    ] as const)
                        if (
                            (route === 'keyUpdates'
                                ? afterKey(run.said, refusedBy)
                                : run.said) !== reason
                        )
                            failures.push(
                                `${where}: keys says ${reason}, ${route} says ${run.said ?? 'a result'}`,
                            )
                    count.refused++
                    continue
                }
                const row = written.value as Record<string, unknown> | undefined
                const entry2 = entered.value as
                    | Record<string, unknown>
                    | undefined
                const update = updated.value as
                    | { set: Record<string, unknown>; remove: string[] }
                    | undefined
                if (!row || !entry2 || !update) {
                    failures.push(
                        `${where}: no key is refused, and a route refuses: ${written.said ?? entered.said ?? updated.said}`,
                    )
                    continue
                }
                for (const name of names) {
                    const key = keyed[name]?.value
                    if (keyed[name]?.said !== undefined) {
                        // none: the key of this name is absent on every route
                        if (
                            row[name] === undefined &&
                            entry2[name] === undefined &&
                            update.remove.includes(name) &&
                            update.set[name] === undefined
                        )
                            count.none++
                        else
                            failures.push(`${where} ${name}: none on keys only`)
                        continue
                    }
                    const oracle = attribute?.[name]
                        ? heldAt(row, attribute[name])
                        : row[name]
                    if (
                        !structuralEquals(key, row[name]) ||
                        !structuralEquals(update.set[name], row[name]) ||
                        !structuralEquals(oracle, row[name])
                    ) {
                        failures.push(`${where} ${name}: two keys`)
                        continue
                    }
                    // two consumers write the key of `toEntry` as the key of `toItem`: `native`, and
                    // the marshaller of the AWS SDK, which also reads the key back
                    const viaNative = native.encode(entry2[name] as never)
                    const viaSdk = (
                        marshall({ [name]: entry2[name] }) as Record<
                            string,
                            AttributeValue
                        >
                    )[name] as AttributeValue
                    const sdkKey = sameKey(viaSdk, row[name])
                    const back = unmarshall({ [name]: viaSdk } as never)[name]
                    if (!structuralEquals(viaNative, row[name]))
                        failures.push(
                            `${where} ${name}: native writes another key`,
                        )
                    else if (!sdkKey)
                        failures.push(
                            `${where} ${name}: marshall writes another key`,
                        )
                    else if (!structuralEquals(back, entry2[name]))
                        failures.push(
                            `${where} ${name}: unmarshall gives another key`,
                        )
                    else count.some++
                }
            }
            expect(failures).toEqual([])
            expect(count).toEqual(pinned[label])
        })
    }

    it('refuses at construction a key that two variants write with two codecs', () => {
        expect(() =>
            tableEntry<Visit>()(
                { PK: ['petId'], GSI1SK: 'at' },
                {
                    codec: item(
                        discriminatedUnion('kind', [
                            object({
                                kind: string('DOG'),
                                petId: string,
                                at: isoAt,
                            }),
                            object({
                                kind: string('CAT'),
                                petId: string,
                                at: epochAt,
                            }),
                        ]),
                    ),
                },
            ),
        ).toThrow(/which two variants write with two codecs/)
    })
})

/**
 * **A variant that does not declare a key attribute has no codec for it.** The type refuses a key
 * that names an attribute which a variant lacks, so the check at run time reads the entity that
 * the type forbids. A value at that attribute is read with no codec, and the codec of another
 * variant never reads it, so `keys` refuses it. The closed body of the variant refuses the same
 * entity in `toItem` before any key is built, and that refusal is a rule of the codec.
 */
describe('a key attribute that the variant of the entity lacks is read with no codec of another variant', () => {
    const dateSchema: StandardSchemaV1<Date> = {
        '~standard': {
            version: 1,
            vendor: 'handwritten',
            validate: (value) =>
                value instanceof Date
                    ? { value }
                    : { issues: [{ message: 'not a Date' }] },
        },
    }
    const isoAt = held(string, dateSchema, {
        encode: (day: Date) => day.toISOString(),
        decode: (text: string) => new Date(text),
    })
    const Absent = tableEntry<
        | { kind: 'DOG'; petId: string; at: Date }
        | { kind: 'CAT'; petId: string }
    >()(
        // @ts-expect-error the type refuses a key that names an attribute which a variant lacks
        { PK: ['petId'], GSI1SK: 'at' },
        {
            codec: item(
                discriminatedUnion('kind', [
                    object({
                        kind: string('DOG'),
                        petId: string,
                        at: isoAt,
                    }),
                    object({ kind: string('CAT'), petId: string }),
                ]),
            ),
        },
    )
    const stray = { kind: 'CAT', petId: 'p1', at: new Date(0) } as never

    it('refuses the key of a CAT that carries a Date, where DOG would write the text of the Date', () => {
        expect(
            Absent.unsafeKeys(['GSI1SK'], {
                kind: 'DOG',
                at: new Date(0),
            } as never),
        ).toEqual({
            GSI1SK: { S: '1970-01-01T00:00:00.000Z' },
        })
        {
            const refused = Absent.keys(['GSI1SK'], stray)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /built from a value that DynamoDB cannot store as a key/,
                )
        }
    })
})

/**
 * **A key component is the stored text of its attribute**, over generated entities. A composite key
 * prints each component. The component of an attribute with a codec is the `S` text or the `N`
 * digits that `toItem` writes for the field. `keys` and `toItem` can agree and both print the
 * `toString` of a held `Date`, so the law compares the key with the stored attribute, not with the
 * other route. A draw that `toItem` refuses is counted and pinned.
 */
describe('a key component is the stored text of its attribute, over generated entities', () => {
    const dateSchema: StandardSchemaV1<Date> = {
        '~standard': {
            version: 1,
            vendor: 'handwritten',
            validate: (value) =>
                value instanceof Date
                    ? { value }
                    : { issues: [{ message: 'not a Date' }] },
        },
    }
    const isoAt = held(string, dateSchema, {
        encode: (day: Date) => day.toISOString(),
        decode: (text: string) => new Date(text),
        arbitrary: (rng) => new Date(Math.floor(rng() * 4e12)),
    })
    type Route = {
        readonly codec: unknown
        readonly toItem: (item: never) => unknown
        readonly unsafeKeys: (
            names: readonly string[],
            attributes: never,
        ) => Record<string, { S?: string }>
    }
    const entries: Record<
        string,
        { entry: Route; key: string; fields: readonly string[] }
    > = {
        HeldComposite: {
            entry: tableEntry<{ petId: string; at: Date }>()(
                { PK: ['petId'], SK: ['at'] },
                { codec: item(object({ petId: string, at: isoAt })) },
            ) as unknown as Route,
            key: 'SK',
            fields: ['at'],
        },
        Prices: {
            entry: tableEntry<{ id: string; price: string }>()(
                { PK: ['id', 'price'] },
                { codec: item(object({ id: string, price: decimal })) },
            ) as unknown as Route,
            key: 'PK',
            fields: ['id', 'price'],
        },
    }
    const pinned: Record<string, { agree: number; refused: number }> = {
        HeldComposite: { agree: 78, refused: 22 },
        Prices: { agree: 78, refused: 22 },
    }

    for (const [label, { entry, key, fields }] of Object.entries(entries)) {
        it(`holds for ${label}`, () => {
            const rng = rngFrom(20261107)
            const count = { agree: 0, refused: 0 }
            const failures: string[] = []
            for (let at = 0; at < 100; at++) {
                const entity = arbitraryOf(entry.codec as never, rng, 3)
                let written: Record<string, { S?: string; N?: string }>
                try {
                    const row = entry.toItem(entity as never)
                    if (row instanceof Error) {
                        count.refused++
                        continue
                    }
                    written = row as typeof written
                } catch (error) {
                    // a refusal is a value, so a throw other than a refusal is a defect that the law reports
                    if (
                        !(
                            error instanceof RotoriseError ||
                            error instanceof CodecError
                        )
                    )
                        throw error
                    count.refused++
                    continue
                }
                const text = (field: string) => {
                    const stored = written[field]
                    return stored?.S ?? stored?.N
                }
                const expected = fields
                    .flatMap((field) => [field.toUpperCase(), text(field)])
                    .join('#')
                const printed = entry.unsafeKeys([key], entity as never)[key]?.S
                if (printed === expected) count.agree++
                else
                    failures.push(
                        `${label} ${at}: ${printed} is not ${expected}`,
                    )
            }
            expect(failures).toEqual([])
            expect(count).toEqual(pinned[label])
        })
    }
})

describe('a key has one stored member in every write', () => {
    it('stores an N key in toItem, keys and keyUpdates, where the item names no variant', () => {
        const written = Listings.toItem({
            price: 12.5,
            weight: '1.5',
            petId: 'p1',
        })
        if (isError(written)) return expect.unreachable()
        expect(written.PK).toEqual({ N: '1.5' })
        expect(Listings.unsafeKeys(['PK'], { weight: '1.5' })).toEqual({
            PK: { N: '1.5' },
        })
        expect(Listings.unsafeKeyUpdates({ weight: '1.5' }).set).toEqual({
            PK: { N: '1.5' },
        })
    })
})

describe('a match whose arms store the key as two members is refused', () => {
    type Pet = { kind: 'a' | 'b'; petId: string; age: number }
    const codec = item(
        discriminatedUnion('kind', [
            object({ kind: string('a'), petId: string, age: number }),
            object({ kind: string('b'), petId: string, age: number }),
        ]),
    )

    it('refuses at construction a list arm and a number arm', () => {
        expect(() =>
            tableEntry<Pet>()(
                {
                    PK: {
                        discriminator: 'kind',
                        // @ts-expect-error the type refuses a key that one arm stores as S and another as N
                        spec: { a: ['petId'], b: 'age' },
                    },
                },
                { codec },
            ),
        ).toThrow(
            /'PK' stores a list of components as S and 'age' as N\. A key attribute has one type, so the arms of a key give one member/,
        )
    })

    it('refuses in the type a list arm and a number arm, where the entry has no codec', () => {
        tableEntry<Pet>()({
            PK: {
                discriminator: 'kind',
                // @ts-expect-error DynamoDB gives a key attribute one type, with a codec or without one
                spec: { a: ['petId'], b: 'age' },
            },
        })
    })
})

describe('a key of one attribute is refused at construction where the attribute is no key', () => {
    it('refuses a boolean attribute key, on the attribute', () => {
        tableEntry<{ petId: string; vaccinated: boolean }>()({
            PK: ['petId'],
            // @ts-expect-error DynamoDB stores a key as S, N or B, and a boolean is none of them
            GSI1PK: 'vaccinated',
        })
    })

    it('refuses an attribute that is a string or a number', () => {
        tableEntry<{ petId: string; tag: string | number }>()({
            PK: ['petId'],
            // @ts-expect-error a key attribute has one type
            GSI1PK: 'tag',
        })
    })

    it('refuses the arms of a match that give S in one arm and N in another', () => {
        type Pet =
            | { petId: string; status: 'ADOPTED'; owner: string }
            | { petId: string; status: 'AVAILABLE'; age: number }
        tableEntry<Pet>()({
            PK: ['petId'],
            GSI1PK: {
                discriminator: 'status',
                spec: {
                    // @ts-expect-error this arm gives S and the other arm gives N
                    ADOPTED: 'owner',
                    // @ts-expect-error this arm gives N and the other arm gives S
                    AVAILABLE: 'age',
                },
            },
        })
    })

    it('refuses a key attribute that two variants write as two members, and names the variant', () => {
        type Pet =
            | { kind: 'a'; petId: string }
            | { kind: 'b'; petId: string }
            | { kind: 1; petId: string }
        const codec = item(
            discriminatedUnion('kind', [
                object({ kind: string('a'), petId: string }),
                object({ kind: string('b'), petId: string }),
                object({ kind: number(1), petId: string }),
            ]),
        )
        expect(() =>
            tableEntry<Pet>()(
                // @ts-expect-error a key attribute has one type, and the tags write two
                { PK: ['petId'], GSI1PK: 'kind' },
                { codec },
            ),
        ).toThrow(
            /'GSI1PK' stores 'kind' as S and 'kind' in another variant as N/,
        )
    })

    it('refuses a component that two variants write with two codecs', () => {
        type Pet =
            | { kind: 'a'; petId: string; x: string }
            | { kind: 'b'; petId: string; x: number }
        const codec = item(
            discriminatedUnion('kind', [
                object({ kind: string('a'), petId: string, x: string }),
                object({ kind: string('b'), petId: string, x: number }),
            ]),
        )
        expect(() =>
            tableEntry<Pet>()({ PK: ['petId'], GSI1PK: ['x'] }, { codec }),
        ).toThrow(/which two variants write with two codecs/)
    })

    it('accepts the arms of a match that give one member, and a null arm', () => {
        type Pet =
            | { petId: string; status: 'ADOPTED'; owner: string }
            | { petId: string; status: 'AVAILABLE'; shelter: string }
            | { petId: string; status: 'LOST' }
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            GSI1PK: {
                discriminator: 'status',
                spec: { ADOPTED: 'owner', AVAILABLE: 'shelter', LOST: null },
            },
        })
        expect(
            Pets.unsafeKeys(['GSI1PK'], { status: 'ADOPTED', owner: 'ann' }),
        ).toEqual({ GSI1PK: { S: 'ann' } })
    })
})

describe('the codec decides the member of a key of one top-level attribute', () => {
    type Litter = { litterId: string; weight: string }

    const Litters = tableEntry<Litter>()(
        { PK: ['litterId'], GSI1SK: 'weight' },
        { codec: item(object({ litterId: string, weight: decimal })) },
    )

    it('writes N in toItem, where the codec writes a decimal as N', () => {
        const written = Litters.toItem({ litterId: 'l1', weight: '1.5' })
        if (isError(written)) return expect.unreachable()
        expect(written.GSI1SK).toEqual({ N: '1.5' })
        expectTypeOf(written.GSI1SK).toEqualTypeOf<Attribute<'N'>>()
    })

    it('writes N in keys, and in keyUpdates, as toItem does', () => {
        expect(Litters.unsafeKeys(['GSI1SK'], { weight: '1.5' })).toEqual({
            GSI1SK: { N: '1.5' },
        })
        expect(Litters.unsafeKeyUpdates({ weight: '2.25' }).set).toEqual({
            GSI1SK: { N: '2.25' },
        })
    })

    describe('a tagged item codec decides the member as an item codec does', () => {
        type Tagged =
            | { kind: 'DOG'; litterId: string; weight: string }
            | { kind: 'CAT'; litterId: string; weight: string }
        const Both = tableEntry<Tagged>()(
            { PK: ['litterId'], GSI1SK: 'weight' },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            kind: string('DOG'),
                            litterId: string,
                            weight: decimal,
                        }),
                        object({
                            kind: string('CAT'),
                            litterId: string,
                            weight: decimal,
                        }),
                    ]),
                ),
            },
        )

        it('writes N in keys, and in keyUpdates, as toItem does', () => {
            const written = Both.toItem({
                kind: 'DOG',
                litterId: 'l1',
                weight: '1.5',
            })
            if (isError(written)) return expect.unreachable()
            expect(written.GSI1SK).toEqual({ N: '1.5' })
            expect(
                Both.unsafeKeys(['GSI1SK'], { kind: 'DOG', weight: '1.5' }),
            ).toEqual({ GSI1SK: { N: '1.5' } })
            expect(Both.unsafeKeyUpdates({ weight: '2.25' }).set).toEqual({
                GSI1SK: { N: '2.25' },
            })
        })
    })

    it('refuses a field that the codec writes as a member that is no key', () => {
        tableEntry<{ litterId: string; weaned: boolean }>()(
            {
                PK: ['litterId'],
                // @ts-expect-error the codec writes BOOL at this field, and a boolean is no key
                GSI1SK: 'weaned',
            },
            { codec: item(object({ litterId: string, weaned: boolean })) },
        )
    })

    it('keeps the native rule for a path below the top level', () => {
        type Weighed = {
            litterId: string
            body: { kind: 'DOG'; grams: number }
        }
        const Weighed = tableEntry<Weighed>()({
            PK: ['litterId'],
            GSI1SK: {
                discriminator: ['body', 'kind'],
                spec: { DOG: { at: ['body', 'grams'] } },
            },
        })
        expect(
            Weighed.unsafeKeys(['GSI1SK'], {
                body: { kind: 'DOG', grams: 90 },
            }),
        ).toEqual({ GSI1SK: { N: '90' } })
    })
})

describe('the type of key() at an attribute arm', () => {
    type Pet =
        | { petId: string; status: 'ADOPTED'; owner: string | null }
        | { petId: string; status: 'LOST' }
    const Pets = tableEntry<Pet>()({
        PK: ['petId'],
        GSI2PK: {
            discriminator: 'status',
            spec: { ADOPTED: 'owner', LOST: null },
        },
    })

    it('admits undefined and not the discriminator literal at a null attribute', () => {
        const key = Pets.unsafeKey('GSI2PK', { status: 'ADOPTED', owner: null })
        expectTypeOf(key).toEqualTypeOf<undefined>()
    })

    it('is the value of the attribute that the spec names', () => {
        const key = Pets.unsafeKey('GSI2PK', {
            status: 'ADOPTED',
            owner: 'ann',
        })
        expectTypeOf(key).toEqualTypeOf<'ann'>()
    })
})

describe('toEntry holds a key of N as the SDK writes it, and the SDK reads it back', () => {
    it('holds a number that equals the numeral as a number, whatever its spelling', () => {
        const entry = Measures.unsafeToEntry({ id: 'm1', value: 1e-7 })
        expect(entry.SK).toBe(1e-7)
        expect(written(Measures.toItem({ id: 'm1', value: 1e-7 })).SK).toEqual({
            N: '0.0000001',
        })
        // the SDK writes the spelling of the number, and DynamoDB reads both as one number
        expect(marshalled(entry.SK)).toEqual({ N: '1e-7' })
        expect(unmarshall({ SK: marshalled(entry.SK) } as never).SK).toBe(1e-7)
    })

    it('holds an integer outside the safe range as a bigint, which the SDK writes in full', () => {
        const past = 2 ** 53 + 2
        const entry = Measures.unsafeToEntry({ id: 'm1', value: past })
        expect(entry.SK).toBe(9007199254740994n)
        expect(marshalled(entry.SK)).toEqual({ N: '9007199254740994' })
        expect(written(Measures.toItem({ id: 'm1', value: past })).SK).toEqual({
            N: '9007199254740994',
        })
        expect(unmarshall({ SK: marshalled(entry.SK) } as never).SK).toBe(
            9007199254740994n,
        )
        const big = Measures.unsafeToEntry({ id: 'm1', value: 1e21 })
        expect(big.SK).toBe(10n ** 21n)
        expect(marshalled(big.SK)).toEqual({ N: '1000000000000000000000' })
    })

    it('holds a number within the safe range as a number', () => {
        const entry = Measures.unsafeToEntry({ id: 'm1', value: 3 })
        expect(entry.SK).toBe(3)
        expect(marshalled(entry.SK)).toEqual({ N: '3' })
    })

    it('refuses a numeral that the SDK cannot write, and points to toItem', () => {
        const numeral = '12345678901234567890.123'
        const row = written(Weights.toItem({ id: 'w1', weight: numeral }))
        expect(row.SK).toEqual({ N: numeral })
        {
            const refused = Weights.toEntry({ id: 'w1', weight: numeral })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
        {
            const refused = Weights.toEntry({ id: 'w1', weight: numeral })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Read the key from toItem/)
        }
    })

    /**
     * The range test and the numeral test are two rules. A fraction inside the safe range can still
     * round: the number that holds it prints another numeral than `toItem` writes.
     */
    it('refuses a fraction inside the safe range that no number holds exactly', () => {
        const numeral = '0.12345678901234567890123'
        expect(
            written(Weights.toItem({ id: 'w1', weight: numeral })).SK,
        ).toEqual({ N: numeral })
        {
            const refused = Weights.toEntry({ id: 'w1', weight: numeral })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
    })
})
