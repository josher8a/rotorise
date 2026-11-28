/**
 * A key reads a path as a tuple of names.
 *
 * A component record holds a path at `at` as a tuple of two names or more, a discriminator holds one,
 * and a whole spec that reads one path is a record with `at`. One name is an attribute, and an
 * attribute is written as a string, so a tuple of one name is refused. A name that holds a `.` is
 * one name: the text `'a.b'` is an attribute of that name, and the tuple `['a', 'b']` is a path.
 */
import { attest } from '@ark/attest'
import { describe, expect, expectTypeOf, it } from 'vitest'
import { RotoriseError, tableEntry } from '../../../Rotorise'

type Transfer = {
    id: string
    to: { ownerId: string; name: string }
    meta: { kind: 'a'; a: string } | { kind: 'b'; a: string; b: string }
}

describe('a component that reads a path as a tuple', () => {
    it('prints the label and the value at the path of the names', () => {
        const Tupled = tableEntry<Transfer>()({
            PK: ['id'],
            SK: [{ at: ['to', 'ownerId'], tag: 'owner' }],
        })
        const item = { id: 't1', to: { ownerId: 'u1' } } as const
        expect(Tupled.unsafeKey('SK', item)).toBe('owner#u1')
        expectTypeOf(Tupled.unsafeKey('SK', item)).toEqualTypeOf<'owner#u1'>()
    })

    it('prints the last name of the path where the record holds no tag', () => {
        const Tupled = tableEntry<Transfer>()({
            PK: [{ at: ['to', 'name'] }],
        })
        expect(Tupled.unsafeKey('PK', { to: { name: 'bea' } })).toBe('NAME#bea')
    })

    it('reads a transform at the tuple, and refuses a path that the entity does not hold', () => {
        const Tupled = tableEntry<Transfer>()({
            PK: [
                {
                    at: ['to', 'name'],
                    value: (name: string) => name.toUpperCase(),
                },
            ],
        })
        expect(Tupled.unsafeKey('PK', { to: { name: 'bea' } })).toBe('NAME#BEA')
        tableEntry<Transfer>()({
            // @ts-expect-error the entity holds no path `to.nonsense`
            PK: [{ at: ['to', 'nonsense'] }],
        })
    })

    it('refuses a tuple of one name in the type and at run time, because a name is written as a string', () => {
        const run = () =>
            tableEntry<Transfer>()({
                // @ts-expect-error a path has two names or more
                PK: [{ at: ['id'] }],
            })
        expect(run).toThrow(RotoriseError)
        expect(run).toThrow(/a path of one name is a name/)
    })

    it('reads a name that holds a dot as one name of the path, because a path is a list of names', () => {
        type Flat = { id: string; 'to.ownerId': { x: string } }
        const Dotted = tableEntry<Flat>()({
            PK: [{ at: ['to.ownerId', 'x'] }],
        })
        expect(Dotted.unsafeKey('PK', { 'to.ownerId': { x: 'v' } })).toBe('X#v')
    })
})

describe('a bare name with a dot', () => {
    it('is one attribute, and the entity that holds the attribute gives the key of the attribute', () => {
        type Flat = { id: string; 'to.ownerId': string }
        const Flat = tableEntry<Flat>()({ PK: ['id'], SK: ['to.ownerId'] })
        expect(Flat.unsafeKey('SK', { 'to.ownerId': 'u1' })).toBe(
            'TO.OWNERID#u1',
        )
    })

    it('is refused where the entity holds no attribute of that name, and the message gives the tuple form', () => {
        attest(() =>
            tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error `to.ownerId` is a path, and a path is a tuple
                SK: ['to.ownerId'],
            }),
        ).type.errors.snap(
            "Type '\"to.ownerId\"' is not assignable to type '\"to.ownerId\" & ErrorMessage<\"'to.ownerId' is no attribute of the entity. A path is a tuple: { at: ['to', 'ownerId'] }\">'.Type 'string' is not assignable to type 'ErrorMessage<\"'to.ownerId' is no attribute of the entity. A path is a tuple: { at: ['to', 'ownerId'] }\">'.",
        )
    })
})

describe('one entity that holds the attribute `to.ownerId` and the path `to`, `ownerId`', () => {
    type Both = { id: string; 'to.ownerId': number; to: { ownerId: string } }
    const Attribute = tableEntry<Both>()({ PK: ['id'], SK: ['to.ownerId'] })
    const Path = tableEntry<Both>()({
        PK: ['id'],
        SK: [{ at: ['to', 'ownerId'] }],
    })

    it('gives two different key types, because a name is one attribute and a tuple is a path', () => {
        const attribute = Attribute.unsafeKey('SK', { 'to.ownerId': 7 })
        const path = Path.unsafeKey('SK', { to: { ownerId: 'u1' } })
        expect(attribute).toBe('TO.OWNERID#7')
        expect(path).toBe('OWNERID#u1')
        expectTypeOf(attribute).toEqualTypeOf<'TO.OWNERID#7'>()
        expectTypeOf(path).toEqualTypeOf<'OWNERID#u1'>()
    })
})

describe('the items of the entity that holds the attribute `to.ownerId` and the path `to`, `ownerId`', () => {
    type Both = { id: string; 'to.ownerId': number; to: { ownerId: string } }
    const open = (entry: { unsafeKey: unknown }) =>
        entry.unsafeKey as (name: string, item: object) => unknown
    const readAttribute = open(
        tableEntry<Both>()({ PK: ['id'], SK: ['to.ownerId'] }),
    )
    const readPath = open(
        tableEntry<Both>()({ PK: ['id'], SK: [{ at: ['to', 'ownerId'] }] }),
    )
    const pathOnly = { to: { ownerId: 'u1' } }
    const attributeOnly = { 'to.ownerId': 8 }
    const both = { 'to.ownerId': 8, to: { ownerId: 'u1' } }

    it('gives the key of the attribute where the key names the attribute, and the attribute wins where an item holds both', () => {
        expect(() => readAttribute('SK', pathOnly)).toThrow(
            /Attribute to\.ownerId not found/,
        )
        expect(readAttribute('SK', attributeOnly)).toBe('TO.OWNERID#8')
        expect(readAttribute('SK', both)).toBe('TO.OWNERID#8')
    })

    it('gives the key of the path where the key names the path, and the path wins where an item holds both', () => {
        expect(readPath('SK', pathOnly)).toBe('OWNERID#u1')
        expect(() => readPath('SK', attributeOnly)).toThrow(
            /Attribute to\.ownerId not found/,
        )
        expect(readPath('SK', both)).toBe('OWNERID#u1')
    })
})

describe('a whole path as the arm of a match', () => {
    type Pet =
        | { petId: string; kind: 'CAT'; owner: { id: string } }
        | { petId: string; kind: 'DOG'; kennel: string }
    const Pets = tableEntry<Pet>()({
        PK: ['petId'],
        SK: {
            discriminator: 'kind',
            spec: { CAT: { at: ['owner', 'id'] }, DOG: 'kennel' },
        },
    })

    it('is a component of the key for a change, as the path joined by a dot names it', () => {
        expect(
            Pets.unsafeKeyUpdates({ kind: 'CAT', owner: { id: 'o1' } }),
        ).toEqual({ set: { SK: { S: 'o1' } }, remove: [] })
        // the change selects the arm and lacks the value that the arm reads
        // @ts-expect-error `owner.id` is a component of the key, and the change gives no value for it
        const lacking = () => Pets.unsafeKeyUpdates({ kind: 'CAT' })
        expect(lacking).toThrow(/'owner\.id' is not given/)
    })
})

describe('a bare name beside a path in one list', () => {
    type Pair = { id: string; to: { ownerId: string } }
    const Pairs = tableEntry<Pair>()({
        PK: ['id', { at: ['to', 'ownerId'] }],
    })

    it('reads the name as an attribute, and a partial key stops before the path that the call lacks', () => {
        const partial = Pairs.unsafeKey('PK', { id: 'x' } as const, {
            allowPartial: true,
        })
        expect(partial).toBe('ID#x')
        expectTypeOf(partial).toEqualTypeOf<'ID#x'>()
        const whole = Pairs.unsafeKey('PK', {
            id: 'x',
            to: { ownerId: 'u1' },
        } as const)
        expect(whole).toBe('ID#x#OWNERID#u1')
    })
})

describe('a name that holds the separator of the types', () => {
    it('is refused in the type, because two paths would give one text', () => {
        attest(() =>
            tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error the types join the names of a path by U+001F, so a name holds none
                SK: [{ at: ['to', 'owner\u001FId'] }],
            }),
        ).type.errors.snap(
            'Type \'{ at: ["to", "owner\\u001FId"]; }\' is not assignable to type \'{ readonly at: readonly ["to", "owner\\u001FId"]; } & SepName\'.Property \'[errorMessage]\' is missing in type \'{ at: ["to", "owner\\u001FId"]; }\' but required in type \'SepName\'.',
        )
    })
})

describe('a whole spec that is a record with a path', () => {
    it('prints the value at the path with no tag', () => {
        const Whole = tableEntry<Transfer>()({
            PK: ['id'],
            SK: { at: ['to', 'ownerId'] },
        })
        const item = { id: 't1', to: { ownerId: 'u1' } } as const
        expect(Whole.unsafeKey('SK', item)).toBe('u1')
        expectTypeOf(Whole.unsafeKey('SK', item)).toEqualTypeOf<'u1'>()
    })

    it('refuses a tag, a transform and a default in the type, and at run time', () => {
        const run = () =>
            tableEntry<Transfer>()({
                // @ts-expect-error a whole spec that is a record holds `at` only
                SK: { at: ['to', 'ownerId'], tag: 'owner' },
            })
        expect(run).toThrow(/holds `at` and no other property/)
    })

    it('refuses a path that the entity does not hold, on the record', () => {
        tableEntry<Transfer>()({
            // @ts-expect-error the entity holds no path `to.nonsense`
            SK: { at: ['to', 'nonsense'] },
        })
    })
})

describe('a discriminator that is a path as a tuple', () => {
    it('selects the arm by the value at the path', () => {
        const Matched = tableEntry<Transfer>()({
            PK: ['id'],
            SK: {
                discriminator: ['meta', 'kind'],
                spec: { a: [{ at: ['meta', 'a'] }], b: ['id'] },
            },
        })
        expect(
            Matched.unsafeKey('SK', { meta: { kind: 'a', a: 'x' } } as const),
        ).toBe('A#x')
        expect(
            Matched.unsafeKey('SK', { id: 'i1', meta: { kind: 'b' } } as const),
        ).toBe('ID#i1')
    })

    it('refuses a discriminator of one name, because a name is written as a string', () => {
        const run = () =>
            tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error a path has two names or more
                SK: { discriminator: ['id'], spec: {} },
            })
        expect(run).toThrow(/a path of one name is a name/)
    })
})

describe('a change that writes the object `owner` and the name `owner.name` in one object', () => {
    // The names of a change are the keys of one object, so a change is a tree, and no written path is a prefix of another.
    const probe = { owner: { name: 'bea' }, 'owner.name': 'zed' }
    const expected = { set: { GSI1SK: { S: 'NAME#bea' } }, remove: [] }

    it('refuses the name in the type, where the entity declares no attribute of that name, and the key reads the object', () => {
        type Plain = { petId: string; owner: { name: string } }
        const Pets = tableEntry<Plain>()({
            PK: ['petId'],
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        // @ts-expect-error the entity declares no attribute `owner.name`
        expect(Pets.unsafeKeyUpdates(probe)).toEqual(expected)
    })

    it('holds two attributes, where the entity declares `owner.name`, and the key reads the path', () => {
        type Both = {
            petId: string
            owner: { name: string }
            'owner.name': string
        }
        const Pets = tableEntry<Both>()({
            PK: ['petId'],
            GSI1SK: [{ at: ['owner', 'name'] }],
        })
        expect(Pets.unsafeKeyUpdates(probe)).toEqual(expected)
    })
})
