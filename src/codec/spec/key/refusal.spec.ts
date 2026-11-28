/**
 * `key` returns each refusal of the attributes as a value, and each route that reads a component agrees on its name.
 *
 * `key` returns each refusal of the attributes as a value, and `unsafeKey` throws it.
 *
 * A full key that prints no segment, a component that the attributes lack, a part that holds the
 * separator, a discriminator that selects no arm, and a value that no key can print are failures of
 * the attributes, so a caller that holds attributes of the declared type reads a `CodecError` and never
 * a throw. The error has the kind of a key: `key` or `separator`. A key name that the schema
 * does not declare, and a depth that is no non-negative integer, are refused by the type, so the call is
 * broken and throws a `RotoriseError`. The twin throws the value that `key` returns. This pass changes
 * the channel only: a partial key keeps the outcome that it had.
 *
 *
 * `keys(names, item)` reads each component of the named keys from `item`. The second argument is
 * the item, and the type requires it where the first argument is a list of names. A call past the
 * type with no item is a broken call, as an unknown name is: it throws a `RotoriseError` that names
 * the missing item, and it does not return a refusal about an attribute that the caller never lost.
 *
 *
 * Each route that reads a component agrees on the name of the component, whatever the form.
 *
 * A component is a name, a number, or a record that holds the name or the number at `at`, with or
 * without a transform. The label that `key` prints, the components that `keyComponents` gives, and
 * the key that `keyUpdates` writes for a write to the name are three readers of the one form. A
 * reader that reads a form another way names another attribute.
 *
 *
 * An entry holds the slots of each key component as a fact of the schema, and holds the segments of
 * a changed name as a fact of the name. Neither fact may change an answer.
 *
 * A tagged codec states its own literal at the discriminator, and the item names the variant. So the
 * slots of that component are a fact of the item, and one entry prints two variants one after the
 * other. A refusal of a name stays a refusal on each call, and a name that follows it still lands.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import {
    CodecError,
    keyComponents,
    RotoriseError,
    tableEntry,
} from '../../../Rotorise'
import { discriminatedUnion, item, number, object, string } from '../../codec'
import { failed } from '../../result'

type Pet = { petId: string; nick: string }

const Pets = tableEntry<Pet>()({ PK: ['petId'], SK: 'nick' })

const rex: Pet = { petId: 'p1', nick: 'rex' }

type Animal = { petId: string; kind: 'DOG' | 'CAT' }

const Animals = tableEntry<Animal>()({
    PK: ['petId'],
    SK: { discriminator: 'kind', spec: { DOG: ['petId'], CAT: null } },
})

type Entry = { petId: string }

const table = tableEntry<Entry>()(
    { PK: ['petId'] },
    { key: { partition: 'PK' } },
)

const past = table as unknown as Record<
    'keys' | 'unsafeKeys',
    (...args: unknown[]) => unknown
>

const noItem = /gives no item.*The second argument is the item/

type Rows = { 0: string; petId: string }

const row: Rows = { 0: 'zero', petId: 'p1' }

const agree = (
    spec: readonly unknown[],
    name: string,
    label: string,
    key: () => string,
    update: () => unknown,
) => {
    expect(key()).toBe(`${label}#${row[name as keyof Rows]}`)
    expect(keyComponents(spec)).toEqual([[name]])
    expect(update()).toEqual({
        set: { SK: { S: `${label}#new` } },
        remove: [],
    })
}

describe('key returns the refusal of the attributes as a value', () => {
    it('returns the refusal of an empty full key, and names the attribute', () => {
        const refused = Pets.key('SK', { ...rex, nick: '' })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError) {
            expect(refused.kind).toBe('key')
            expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                refused.kind,
            )
            expect(refused.message).toContain("the attribute 'nick' is empty")
        }
    })

    it('returns the refusal of a full key that lacks a component', () => {
        const refused = Pets.key('PK', {} as never)
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.message).toContain('Attribute petId not found')
    })

    it('returns the refusal of a separator in a key part with the kind separator', () => {
        const refused = Pets.key('PK', { ...rex, petId: 'a#b' })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.kind).toBe('separator')
    })

    it('returns the refusal of a discriminator that the attributes lack', () => {
        const refused = Animals.key('SK', { petId: 'p1' } as never)
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.message).toContain('Discriminator kind not found')
    })

    it('returns the refusal of a value that is an object, where the entry has no codec', () => {
        const refused = Pets.key('PK', { petId: { x: 1 } } as never)
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.message).toContain('is an object')
    })

    it('gives the key where the attributes build it, and none where the arm is null', () => {
        expect(Pets.key('PK', rex)).toBe('PETID#p1')
        expect(Animals.key('SK', { petId: 'p1', kind: 'CAT' })).toBeUndefined()
    })

    it('returns the refusal of a partial key of no component, because the empty text has no representation', () => {
        for (const refused of [
            Pets.key('PK', {} as never, { allowPartial: true }),
            Pets.key('PK', rex, { depth: 0 }),
        ]) {
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain('no component')
        }
    })
})

describe('key never throws for attributes of the declared type', () => {
    it('returns a value for each item of a list', () => {
        const given: Pet[] = [
            rex,
            { ...rex, nick: '' },
            { ...rex, petId: '' },
            { petId: '#', nick: '#' },
        ]
        for (const attributes of given) {
            expect(() => Pets.key('PK', attributes)).not.toThrow()
            expect(() => Pets.key('SK', attributes)).not.toThrow()
        }
    })
})

describe('a call that the type refuses is broken, and throws', () => {
    it('throws for a key name that the schema does not declare', () => {
        expect(() => Pets.key('NOPE' as never, rex as never)).toThrow(
            RotoriseError,
        )
    })

    it('throws for a depth that is no non-negative integer', () => {
        expect(() => Pets.key('PK', rex, { depth: -1 } as never)).toThrow(
            RotoriseError,
        )
        expect(() => Pets.key('PK', rex, { depth: 1.5 } as never)).toThrow(
            RotoriseError,
        )
    })
})

describe('unsafeKey throws what key returns', () => {
    const thrownBy = (run: () => unknown): unknown => {
        try {
            run()
        } catch (thrown) {
            return thrown
        }
        return undefined
    }

    it('throws a CodecError with the kind and the reason of the value', () => {
        for (const given of [
            { ...rex, nick: '' },
            { ...rex, petId: 'a#b' },
            { nick: 'rex' } as never,
        ]) {
            const returned = Pets.key('PK', given)
            const thrown = thrownBy(() => Pets.unsafeKey('PK', given))
            const second = Pets.key('SK', given)
            expect(
                returned instanceof CodecError || second instanceof CodecError,
            ).toBe(true)
            if (returned instanceof CodecError) {
                expect(thrown).toBeInstanceOf(CodecError)
                if (thrown instanceof CodecError) {
                    expect(thrown.kind).toBe(returned.kind)
                    expect(thrown.reason).toBe(returned.reason)
                    expect([
                        'key',
                        'separator',
                        'decided',
                        'rewrite',
                    ]).toContain(thrown.kind)
                }
            }
        }
        const empty = Pets.key('SK', { ...rex, nick: '' })
        const emptyThrown = thrownBy(() =>
            Pets.unsafeKey('SK', { ...rex, nick: '' }),
        )
        expect(empty).toBeInstanceOf(CodecError)
        expect(emptyThrown).toBeInstanceOf(CodecError)
        if (empty instanceof CodecError && emptyThrown instanceof CodecError) {
            expect(emptyThrown.kind).toBe(empty.kind)
            expect(emptyThrown.reason).toBe(empty.reason)
        }
    })

    it('gives the key where key gives the key', () => {
        expect(Pets.unsafeKey('PK', rex)).toBe(Pets.key('PK', rex))
    })

    it('has the type that key had, and key has that type or the error', () => {
        const key = Pets.unsafeKey('PK', rex)
        expectTypeOf(key).toEqualTypeOf<`PETID#${string}`>()
        expectTypeOf(Pets.key('PK', rex)).toEqualTypeOf<
            typeof key | CodecError
        >()
    })
})

describe('keys of names with no item, called past the type', () => {
    it('throws a RotoriseError that names the missing item', () => {
        expect(() => past.keys(['PK'])).toThrow(RotoriseError)
        expect(() => past.keys(['PK'])).toThrow(noItem)
    })

    it('throws the same error where the call is unsafe', () => {
        expect(() => past.unsafeKeys(['PK'])).toThrow(RotoriseError)
        expect(() => past.unsafeKeys(['PK'])).toThrow(noItem)
    })

    it('reads each component from an item that is given', () => {
        const given = past.keys(['PK'], { petId: 'p1' })
        expect(failed(given as never)).toBe(false)
        expect(given).toEqual({ PK: { S: 'PETID#p1' } })
    })
})

describe('the routes of a component agree on its name, in each form of the component', () => {
    it('is a name', () => {
        const E = tableEntry<Rows>()({ SK: ['petId'] })
        agree(
            ['petId'],
            'petId',
            'PETID',
            () => E.unsafeKey('SK', row),
            () => E.keyUpdates({ petId: 'new' }),
        )
    })

    it('is a number', () => {
        const E = tableEntry<Rows>()({ SK: [0] })
        agree(
            [0],
            '0',
            '0',
            () => E.unsafeKey('SK', row),
            () => E.keyUpdates({ 0: 'new' }),
        )
    })

    it('is a record with a name', () => {
        const E = tableEntry<Rows>()({ SK: [{ at: 'petId' }] })
        agree(
            [{ at: 'petId' }],
            'petId',
            'PETID',
            () => E.unsafeKey('SK', row),
            () => E.keyUpdates({ petId: 'new' }),
        )
    })

    it('is a record with a number', () => {
        const E = tableEntry<Rows>()({ SK: [{ at: 0 }] })
        agree(
            [{ at: 0 }],
            '0',
            '0',
            () => E.unsafeKey('SK', row),
            () => E.keyUpdates({ 0: 'new' }),
        )
    })

    it('is a record with a transform', () => {
        const E = tableEntry<Rows>()({
            SK: [{ at: 'petId', value: (value: string) => value }],
        })
        agree(
            [{ at: 'petId', value: (value: string) => value }],
            'petId',
            'PETID',
            () => E.unsafeKey('SK', row),
            () => E.keyUpdates({ petId: 'new' }),
        )
    })

    it('is a number that stands alone as the spec that keyComponents reads', () => {
        // the type of a key spec refuses a bare number, and the export reads an unknown spec
        expect(keyComponents(0)).toEqual([['0']])
    })
})

describe('An entry holds the slots of each key component as a fact of the schema, and holds the segments of a changed name as a fact of the name', () => {
    type Dog = { kind: 'dog'; petId: string; bark: string }

    type Cat = { kind: 'cat'; petId: string; bark: number }

    const Animals = tableEntry<Dog | Cat>()(
        { PK: ['petId'], SK: ['kind'] },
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
                        bark: number,
                    }),
                ]),
            ),
        },
    )

    type Pet = { petId: string; note: string; owner: { name: string } }

    const makePets = () =>
        tableEntry<Pet>()(
            { PK: ['petId'], GSI1PK: [{ at: ['owner', 'name'] }] },
            {
                codec: item(
                    object({
                        petId: string,
                        note: string,
                        owner: object({ name: string }),
                    }),
                ),
            },
        )

    const Pets = makePets()

    describe('the slots of a key component', () => {
        it('follow the variant of each item, whatever the order of the calls', () => {
            const dog: Dog = { kind: 'dog', petId: 'p', bark: 'woof' }
            const cat: Cat = { kind: 'cat', petId: 'p', bark: 3 }
            expect(Animals.unsafeKey('SK', dog)).toBe('KIND#dog')
            expect(Animals.unsafeKey('SK', cat)).toBe('KIND#cat')
            expect(Animals.unsafeKey('SK', dog)).toBe('KIND#dog')
            expect(Animals.unsafeToEntry(dog).SK).toBe('KIND#dog')
            expect(Animals.unsafeToEntry(cat).SK).toBe('KIND#cat')
            expect(Animals.unsafeToEntry(dog).SK).toBe('KIND#dog')
            expect(Animals.unsafeToEntry(cat).SK).toBe('KIND#cat')
        })
    })

    describe('the segments of a changed name', () => {
        it('give each name the landing that a new entry gives, in the order that the calls come', () => {
            const owner = Pets.unsafeKeyUpdates({ owner: { name: 'x' } })
            const pet = Pets.unsafeKeyUpdates({ petId: 'q' })
            expect(owner).toEqual(
                makePets().unsafeKeyUpdates({ owner: { name: 'x' } }),
            )
            expect(pet).toEqual(makePets().unsafeKeyUpdates({ petId: 'q' }))
            expect(owner).not.toEqual(pet)
            expect(Pets.unsafeKeyUpdates({ owner: { name: 'x' } })).toEqual(
                owner,
            )
        })

        it('refuse a name that no attribute declares on each call, and a name after it still lands', () => {
            const first = Pets.keyUpdates({ 'owner.': 'x' } as never)
            const second = Pets.keyUpdates({ 'owner.': 'x' } as never)
            expect(first).toBeInstanceOf(CodecError)
            expect(second).toBeInstanceOf(CodecError)
            expect((second as CodecError).message).toBe(
                (first as CodecError).message,
            )
            expect(Pets.unsafeKeyUpdates({ owner: { name: 'y' } })).toEqual(
                makePets().unsafeKeyUpdates({ owner: { name: 'y' } }),
            )
        })
    })
})
