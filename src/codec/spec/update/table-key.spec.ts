/**
 * Saying which keys address the table.
 *
 * A key is `['adoptionId']` whether it addresses the table or an index, so nothing in a spec
 * distinguishes them, and the difference decides whether a key may be rewritten at all. DynamoDB
 * will not update a key attribute: the partition and sort key are the item's address, and changing
 * one means writing a different item. The role is a fact of the table, so the `key` option names
 * the partition key and the sort key once, by name.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import {
    CodecError,
    RotoriseError,
    tableEntry,
    tableItem,
} from '../../../Rotorise'
import type { Attribute } from '../../attribute'
import { item as itemOf, number, object, string } from '../../codec'

type Adoption = {
    adoptionId: string
    userId: string
    status: 'DRAFT' | 'PACKING' | 'CANCELED'
    updatedAt: string
    currentLegIndex: number
}

const Adoption = tableItem<Adoption>()(
    {
        PK: ['adoptionId'],
        SK: ['adoptionId'],
        GSI1PK: ['userId'],
        GSI1SK: ['status', 'updatedAt'],
        GSI2PK: ['status'],
    },
    {
        codec: itemOf(
            object({
                adoptionId: string,
                userId: string,
                status: string('DRAFT', 'PACKING', 'CANCELED'),
                updatedAt: string,
                currentLegIndex: number,
            }),
        ),
        key: { partition: 'PK', sort: 'SK' },
    },
)

describe('a change that would move the item', () => {
    it('is a compile error', () => {
        // PK and SK are built from adoptionId; rewriting it is a different item
        // @ts-expect-error this changes an attribute the table key is built from
        const _moves = () => Adoption.unsafeKeyUpdates({ adoptionId: 'other' })
        expect(typeof _moves).toBe('function')
    })

    it('is refused at runtime too, and says what to do instead', () => {
        const untyped = Adoption.unsafeKeyUpdates as (c: object) => unknown
        expect(() => untyped({ adoptionId: 'other' })).toThrow(CodecError)
        expect(() => untyped({ adoptionId: 'other' })).toThrow(
            /'PK' is the table's own key.*Write the new item and delete the old one/s,
        )
    })
})

describe('index keys are still rebuilt', () => {
    it('rebuilds them and never emits a table key', () => {
        const { set: keys } = Adoption.unsafeKeyUpdates({
            status: 'CANCELED',
            updatedAt: '2026-08-26T00:00:00.000Z',
        })
        expect(Object.keys(keys).sort()).toEqual(['GSI1SK', 'GSI2PK'])
        expect(keys).not.toHaveProperty('PK')
        expect(keys).not.toHaveProperty('SK')
    })

    it('refuses a component that its codec refuses, because the key cannot print the value', () => {
        // the codec of `status` admits three texts, so the literal 'LOST' is refused with no text to print
        const untyped = Adoption.unsafeKeyUpdates as (c: object) => unknown
        expect(() =>
            untyped({ status: 'LOST', updatedAt: '2026-08-26T00:00:00.000Z' }),
        ).toThrow(
            "'GSI1SK' cannot be rebuilt from this change: the codec refuses the value at 'status', so the key cannot hold the value.",
        )
    })

    it('refuses a write of one component of an index key, and names the other', () => {
        // @ts-expect-error GSI1SK is built from status and updatedAt, and the write holds status alone
        const _partial = () => Adoption.unsafeKeyUpdates({ status: 'CANCELED' })
        expect(typeof _partial).toBe('function')
        const untyped = Adoption.unsafeKeyUpdates as (c: object) => unknown
        expect(() => untyped({ status: 'CANCELED' })).toThrow(
            /'GSI1SK' is built from 'status', 'updatedAt'.*Write 'updatedAt' in the change/s,
        )
    })

    it('asks for nothing on behalf of a table key that the write does not reach', () => {
        // GSI1SK needs status and updatedAt; PK needs adoptionId, which no component of the write joins
        const { set: keys } = Adoption.unsafeKeyUpdates({
            status: 'CANCELED',
            updatedAt: '2026-08-26T00:00:00.000Z',
        })
        expect(keys.GSI1SK).toEqual({
            S: 'STATUS#CANCELED#UPDATEDAT#2026-08-26T00:00:00.000Z',
        })
    })
})

describe('a block that holds a component of a table key', () => {
    type Order = { TAG: string; id: string; buyerId: string; note: string }
    const Orders = tableEntry<Order>()(
        {
            PK: ['TAG', 'id'],
            SK: ['TAG', 'id'],
            GSI1PK: ['TAG', 'buyerId'],
        },
        { key: { partition: 'PK', sort: 'SK' } },
    )

    it('is frozen, so a write of one attribute of the block is refused', () => {
        // buyerId is tied to TAG by GSI1PK, and TAG is a component of PK
        // @ts-expect-error the block of buyerId holds TAG, a component of the table key PK
        const _frozen = () => Orders.unsafeKeyUpdates({ buyerId: 'b1' })
        expect(typeof _frozen).toBe('function')
    })

    it('is frozen, so a write of the whole block is refused too', () => {
        const _whole = () =>
            // @ts-expect-error the write touches TAG, a component of the table key PK
            Orders.unsafeKeyUpdates({ buyerId: 'b1', TAG: 'T' })
        expect(typeof _whole).toBe('function')
    })

    it('names the key that refuses and then the table key that freezes the block, at runtime', () => {
        const untyped = Orders.unsafeKeyUpdates as (c: object) => unknown
        expect(() => untyped({ buyerId: 'b1' })).toThrow(
            /'GSI1PK' is built from.*touches 'buyerId'.*'TAG' is not given.*holds 'TAG', 'id' of 'PK'.*freezes its block/s,
        )
    })

    it('leaves a write that no key reaches alone', () => {
        expect(Orders.unsafeKeyUpdates({ note: 'n' })).toEqual({
            set: {},
            remove: [],
        })
    })
})

describe('the Key of a request', () => {
    it('builds just the table keys, replacing a hand-written entryKeys', () => {
        expect(Adoption.unsafeKeys({ adoptionId: 'q1' })).toEqual({
            PK: { S: 'ADOPTIONID#q1' },
            SK: { S: 'ADOPTIONID#q1' },
        })
    })

    it('has no no-names form when the schema never said which keys those are', () => {
        const Unmarked = tableEntry<Adoption>()({ PK: ['adoptionId'] })
        // @ts-expect-error the schema does not say which keys address the table
        const _noTableKeys = () => Unmarked.unsafeKeys({ adoptionId: 'q1' })
        expect(typeof _noTableKeys).toBe('function')
        // naming them still works, because that asks nothing of the schema
        expect(Unmarked.unsafeKeys(['PK'], { adoptionId: 'q1' })).toEqual({
            PK: { S: 'ADOPTIONID#q1' },
        })
    })
})

describe('a schema that marks nothing', () => {
    const Unmarked = tableEntry<Adoption>()({
        PK: ['adoptionId'],
        GSI2PK: ['status'],
    })

    it('rebuilds each key of a schema that marks nothing', () => {
        // marking is opt-in, so an existing schema is unchanged — including the
        // unsound part, where PK is rebuilt and DynamoDB would reject the update
        expect(Unmarked.unsafeKeyUpdates({ adoptionId: 'q2' })).toEqual({
            set: { PK: { S: 'ADOPTIONID#q2' } },
            remove: [],
        })
    })
})

describe('the key option names the keys of the table', () => {
    type Pet = { petId: string; species: 'CAT' | 'DOG'; shelterId: string }

    it('builds the keys of the table in role order, not in the order of the schema', () => {
        const Pets = tableEntry<Pet>()(
            { SK: ['species'], GSI1PK: ['shelterId'], PK: ['petId'] },
            { key: { partition: 'PK', sort: 'SK' } },
        )
        expect(
            Object.keys(Pets.unsafeKeys({ petId: 'p1', species: 'CAT' })),
        ).toEqual(['PK', 'SK'])
    })

    it('refuses a role that names no key of the schema', () => {
        expect(() =>
            tableEntry<Pet>()(
                { PK: ['petId'] },
                // @ts-expect-error 'SK' is no key of the schema
                { key: { partition: 'PK', sort: 'SK' } },
            ),
        ).toThrow("the key option names 'SK', which is no key of the schema")
    })

    it('refuses one key in the two roles', () => {
        expect(() =>
            tableEntry<Pet>()(
                { PK: ['petId'] },
                // @ts-expect-error the sort key and the partition key are one key
                { key: { partition: 'PK', sort: 'PK' } },
            ),
        ).toThrow(
            "the key option names 'PK' as the sort key and the partition key",
        )
    })

    it('refuses a key of the table with a null arm, because DynamoDB stores no item without its key', () => {
        expect(() =>
            tableEntry<Pet>()(
                {
                    PK: ['petId'],
                    SK: {
                        discriminator: 'species',
                        spec: { CAT: ['shelterId'], DOG: null },
                    },
                },
                // @ts-expect-error a DOG has no SK, and a key of the table exists on every item
                { key: { partition: 'PK', sort: 'SK' } },
            ),
        ).toThrow("the key option names 'SK', and an arm of 'SK' is null")
    })

    it('accepts a key with a null arm in an index, where an item with no key is not in the index', () => {
        const Pets = tableEntry<Pet>()(
            {
                PK: ['petId'],
                GSI1PK: {
                    discriminator: 'species',
                    spec: { CAT: ['shelterId'], DOG: null },
                },
            },
            {
                key: { partition: 'PK' },
                indexes: { GSI1: { partition: 'GSI1PK' } },
            },
        )
        expect(
            Pets.unsafeKeys(['GSI1PK'], { species: 'CAT', shelterId: 's' }),
        ).toEqual({ GSI1PK: { S: 'SHELTERID#s' } })
    })

    it('offers keys with no names only where the entry declares the key option', () => {
        const Plain = tableEntry<Pet>()({ PK: ['petId'] })
        // @ts-expect-error no key option, so the schema does not say which keys address the table
        expect(() => Plain.keys({ petId: 'p1' })).toThrow(RotoriseError)
    })
})

type Litter = { litterId: string; born: number; name: string }

describe('the key option names the keys, and each spec keeps the type that the caller wrote', () => {
    it('a table key of one attribute keeps the member of its attribute', () => {
        const Litters = tableItem<Litter>()(
            { PK: 'litterId', SK: 'born' },
            {
                codec: itemOf(
                    object({ litterId: string, born: number, name: string }),
                ),
                key: { partition: 'PK', sort: 'SK' },
            },
        )
        const written = Litters.encode({ litterId: 'l1', born: 9, name: 'a' })
        if (written instanceof Error) return expect.unreachable()
        expect(written.SK).toEqual({ N: '9' })
        expectTypeOf(written.PK).toEqualTypeOf<Attribute<'S'>>()
        expectTypeOf(written.SK).toEqualTypeOf<Attribute<'N'>>()
    })

    it('roles with no sort key name the partition key alone, so another key is rebuilt', () => {
        const Litters = tableEntry<Litter>()(
            { PK: ['litterId'], SK: 'name' },
            { key: { partition: 'PK' } },
        )
        expect(Litters.unsafeKeyUpdates({ name: 'b' })).toEqual({
            set: { SK: { S: 'b' } },
            remove: [],
        })
    })
})

describe('a refusal names the key that refused', () => {
    type Pet = { petId: string; species: string; name: string }
    const Pets = tableEntry<Pet>()(
        {
            PK: ['petId'],
            SK: ['species', 'name'],
            GSI1SK: ['species', 'petId'],
        },
        { key: { partition: 'PK', sort: 'SK' } },
    )

    it('names the table key SK first, whether or not the change gives `name`, and then the table key that the block meets', () => {
        const untyped = Pets.unsafeKeyUpdates as (changed: object) => unknown
        expect(() => untyped({ species: 'DOG' })).toThrow(CodecError)
        for (const changed of [
            { species: 'DOG' },
            { species: 'DOG', name: 'Rex' },
        ])
            expect(() => untyped(changed)).toThrow(
                /^'SK' is the table's own key and is built from 'species', 'name'\./,
            )
        // the block meets PK through GSI1SK, and the message then says why the block is frozen
        expect(() => untyped({ species: 'DOG' })).toThrow(
            /the block holds 'petId' of 'PK'.*freezes its block/s,
        )
    })
})

/**
 * **A change whose type is a union of object types is one of the options, so the type refuses the
 * change where it refuses one option.** `keyof` of a union holds the common names only, so a name
 * that one option holds alone was never read. Each option compiles or is refused alone, and the
 * union takes the refusal of its refused option. A caller of plain JavaScript reaches the run time,
 * so each row also asserts what the run time gives.
 */
describe('a change whose type is a union of object types', () => {
    it('is refused where one option moves the item, beside an option that is no refusal', () => {
        type Change = { adoptionId: string } | { userId: string }
        // @ts-expect-error `adoptionId` is a component of the table key PK, in one option
        const rewrite = (change: Change) => Adoption.unsafeKeyUpdates(change)
        expect(() => rewrite({ adoptionId: 'other' })).toThrow(CodecError)
        expect(Object.keys(rewrite({ userId: 'u2' }).set)).toEqual(['GSI1PK'])
    })

    it('is refused where the options share no name and one option lacks a component of a key', () => {
        type Change = { status: 'CANCELED' } | { userId: string }
        // @ts-expect-error `status` is written with no `updatedAt`, which GSI1SK holds with it
        const rewrite = (change: Change) => Adoption.unsafeKeyUpdates(change)
        expect(() => rewrite({ status: 'CANCELED' })).toThrow(CodecError)
    })

    it('is refused where the options share a name and one option holds a component of the table key', () => {
        type Change =
            | { userId: string; adoptionId: string }
            | { userId: string }
        // @ts-expect-error the first option moves the item
        const rewrite = (change: Change) => Adoption.unsafeKeyUpdates(change)
        expect(() => rewrite({ userId: 'u2', adoptionId: 'other' })).toThrow(
            CodecError,
        )
    })

    it('is refused where one of three options moves the item', () => {
        type Change =
            | { userId: string }
            | { currentLegIndex: number }
            | { adoptionId: string }
        // @ts-expect-error the third option moves the item
        const rewrite = (change: Change) => Adoption.unsafeKeyUpdates(change)
        expect(() => rewrite({ adoptionId: 'other' })).toThrow(CodecError)
    })

    it('is refused where an option is empty beside an option that moves the item', () => {
        type Change = {} | { adoptionId: string }
        // @ts-expect-error the second option moves the item
        const rewrite = (change: Change) => Adoption.unsafeKeyUpdates(change)
        expect(rewrite({}).set).toEqual({})
        expect(() => rewrite({ adoptionId: 'other' })).toThrow(CodecError)
    })

    it('is refused where one option holds a name that the entity does not hold, and the run time refuses the name', () => {
        type Change = { userId: string } | { userId: string; bogus: 1 }
        // @ts-expect-error the second option holds `bogus`, which the entity does not hold
        const rewrite = (change: Change) => Adoption.unsafeKeyUpdates(change)
        expect(() => rewrite({ userId: 'u2', bogus: 1 })).toThrow(CodecError)
    })

    it('is no refusal where each option compiles alone, and each option gives its own keys', () => {
        type Change = { userId: string } | { currentLegIndex: number }
        const rewrite = (change: Change) => Adoption.unsafeKeyUpdates(change)
        expect(Object.keys(rewrite({ userId: 'u2' }).set)).toEqual(['GSI1PK'])
        expect(rewrite({ currentLegIndex: 2 }).set).toEqual({})
    })
})
