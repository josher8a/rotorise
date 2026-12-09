/**
 * A table item is the codec of a whole row. An entity has two views of its row: the entry, in host
 * values, and the item, the stored attribute map. `tableEntry` gives the entry, and the SDK turns it
 * into an item. `tableItem` writes the item through the codec, keys included, and reads the entity back.
 */
import { describe, expect, it } from 'vitest'
import { RotoriseError, tableEntry, tableItem } from '../../../Rotorise'
import { decimal, item, number, object, string } from '../../codec'
import { CodecError } from '../../result'

type Pet = { petId: string; shelterId: string; price: string; age: number }

const codec = item(
    object({ petId: string, shelterId: string, price: decimal, age: number }),
)

const Pets = tableItem<Pet>()(
    { PK: ['petId'], SK: ['shelterId', 'petId'], GSI1PK: ['shelterId'] },
    { codec },
)
const PetEntries = tableEntry<Pet>()({
    PK: ['petId'],
    SK: ['shelterId', 'petId'],
    GSI1PK: ['shelterId'],
})

const pets: readonly Pet[] = [
    { petId: 'p1', shelterId: 's1', price: '10.5', age: 3 },
    { petId: 'p2', shelterId: 's2', price: '0', age: 0 },
]

describe('a table item', () => {
    it('writes each key that the entry of the same schema writes, beside the attributes of the codec', () => {
        for (const pet of pets) {
            const written = Pets.unsafeEncode(pet)
            expect(Pets.encode(pet)).toEqual(written)
            const keys = PetEntries.unsafeKeys(['PK', 'SK', 'GSI1PK'], pet)
            expect({
                PK: written.PK,
                SK: written.SK,
                GSI1PK: written.GSI1PK,
            }).toEqual(keys)
        }
        expect(Pets.unsafeEncode(pets[0] as Pet)).toEqual({
            petId: { S: 'p1' },
            shelterId: { S: 's1' },
            price: { N: '10.5' },
            age: { N: '3' },
            PK: { S: 'PETID#p1' },
            SK: { S: 'SHELTERID#s1#PETID#p1' },
            GSI1PK: { S: 'SHELTERID#s1' },
        })
    })

    it('reads the entity back, so decode undoes encode', () => {
        for (const pet of pets) {
            expect(Pets.decode(Pets.unsafeEncode(pet))).toEqual(pet)
            expect(Pets.unsafeDecode(Pets.unsafeEncode(pet))).toEqual(pet)
        }
    })

    it('returns a refusal of a key as a value, and the unsafe form throws it', () => {
        const held = { petId: 'a#b', shelterId: 's1', price: '1', age: 1 }
        expect(Pets.encode(held)).toBeInstanceOf(CodecError)
        expect(() => Pets.unsafeEncode(held)).toThrow(CodecError)
    })

    it('keeps the key layer of the entry', () => {
        const pet = pets[0] as Pet
        expect(Pets.keys(['PK', 'SK'], pet)).toEqual(
            PetEntries.keys(['PK', 'SK'], pet),
        )
        expect(Pets.keyUpdates({ shelterId: 's9', petId: 'p1' })).toEqual(
            PetEntries.keyUpdates({ shelterId: 's9', petId: 'p1' }),
        )
    })

    it('has no row operation of an entry, because an entry is the host view that the SDK turns into an item', () => {
        for (const name of [
            'toEntry',
            'unsafeToEntry',
            'fromEntry',
            'toItem',
            'unsafeToItem',
            'fromItem',
            'unsafeFromItem',
        ]) {
            expect(Object.hasOwn(Pets, name)).toBe(false)
        }
        // @ts-expect-error a table item writes an item, not an entry
        void Pets.toEntry
        // @ts-expect-error the row operation of a table item is `encode`
        void Pets.toItem
        // @ts-expect-error the row operation of a table item is `decode`
        void Pets.fromEntry
    })

    it('refuses a table item with no codec at construction', () => {
        // @ts-expect-error the codec is required
        expect(() => tableItem<Pet>()({ PK: ['petId'] })).toThrow(RotoriseError)
        expect(() =>
            // @ts-expect-error the codec is required
            tableItem<Pet>()({ PK: ['petId'] }, {}),
        ).toThrow('a table item needs a codec')
    })

    it('is the only table that holds a codec: an entry refuses a codec at construction, and names tableItem', () => {
        const options: object = { codec }
        expect(() =>
            tableEntry<Pet>()({ PK: ['petId'] }, options as never),
        ).toThrow('The codec of a whole row is `tableItem`')
    })
})
