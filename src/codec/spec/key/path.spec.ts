/**
 * A key component and a discriminator read a path, as a tuple of names, and a name that the codec declares.
 *
 * A key component and a discriminator read a path.
 *
 * A path joins names with `.` and reads into objects only. The name that a path prints is its last
 * name, and a tag in an options object prints in place of the name. The key input is the deep pick of
 * the paths that the key reads: a sibling of a path is not required. A position in brackets is no
 * key path. An absent name anywhere on the path is an absent component, and an error names the path
 * and holds no value.
 *
 *
 * A key of one attribute at a path prints the value at the path, as a component of a list does.
 *
 * The key model is parametric in the name of an attribute, so a name can be a path. The key part
 * holds the value at the member of the name. An entry with no codec prints the value. An entry
 * with a codec prints the text or the number that the codec writes at the path. The type refuses
 * a path that the codec cannot address: a path cannot go into `refine`, `legacy`, `held`, `nullable`
 * or a `ref`, and a leaf has no field below.
 *
 *
 * A component of a key names an attribute that the codec declares.
 *
 * The run time gives an error value for each item of an entry whose key reads a name that the codec
 * declares no field of: the key cannot print the stored text. The construction refuses the schema
 * instead, with the refusal of a path that the codec cannot address. A codec with an open rest writes
 * any name, so it declares each name. An entry with no codec holds no fact about the names. The type
 * refuses the name too, so each call that reaches the refusal casts around the type. A name that can be
 * absent reaches a key through a record with a default, and a plain component refuses it.
 *
 *
 * A schema that holds a malformed key path is refused where the schema is read.
 *
 * A key path is a tuple of two names or more, and holds no empty name. A path that fails this
 * names no attribute of an item, so the failure surfaces at the first key that reads the path, far
 * from the line that wrote the path. The check walks every position that a schema entry can hold a
 * path in, each arm of a match included, because an arm that no item has selected yet is still
 * part of the schema.
 *
 *
 * A key of one attribute below a second match states the stored text, as below one match.
 *
 * A key of one attribute is the stored value of the attribute. Under a tagged codec the stored text
 * of `adopted` is `Y` or `N`, and the entity holds a boolean. The type of `key` read the stored
 * text where the key is the arm of one match, and read the type of the entity where the key is the
 * arm of a match inside the arm of a match. The type of `toEntry` read the stored text at each
 * depth. The recursion on a nested arm goes through `OptimizedBuiltKey`: a read of the stored text
 * in `ProcessKey` makes `ProcessKey` circular. Without a codec the stored value is the value of the
 * entity, so the type of the key at each depth is the type of the attribute.
 *
 *
 * **A tag at a path takes a default, as a transform does.** The default stands for a value that is
 * `undefined`, and for an object above the path that is absent. A present value prints under the tag,
 * so the key is the tag and the value, or the tag and the default. An empty text is a value that a
 * component with no transform does not print, and the default does not stand for it. The type states
 * the default as the value at the path, and refuses a default of another type on the element that
 * holds it. A tag with a default at a top level name is the same rule as at a path. A value that can
 * be `null` needs a transform that reads the `null`, because a default stands for an absent value only.
 *
 *
 * A key reads a path as a tuple of names.
 *
 *
 * The components that the runtime walk gives are paths of names.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import {
    CodecError,
    keyComponents,
    RotoriseError,
    tableEntry,
    tableItem,
} from '../../../Rotorise'
import type { Attribute } from '../../attribute'
import {
    discriminatedUnion,
    held,
    item,
    item as itemOf,
    number,
    object,
    optional,
    refine,
    string,
} from '../../codec'
import type { StandardSchemaV1 } from '../../standard'

/** The untyped builder of an entry: a stored or hostile item is data. */
const untyped = (entry: { unsafeKey: unknown }) =>
    entry.unsafeKey as unknown as (
        name: string,
        item: object,
        config?: object,
    ) => unknown

type Noted = { id: string; meta: { note: string; grams: number } }

const hex: StandardSchemaV1<number> = {
    '~standard': {
        version: 1,
        vendor: 'test',
        validate: (v) => ({ value: v as number }),
    },
}

const Hexed = held(string, hex, {
    encode: (n: number) => n.toString(16),
    decode: (s: string) => Number.parseInt(s, 16),
})

const meta = object({ note: string, grams: number })

type Pet = { id: string; note: string }

const codec = { id: string, note: string }

const refusal =
    'is a component of a key, and the codec declares no attribute of that name'

const flag: StandardSchemaV1<boolean> = {
    '~standard': {
        version: 1,
        vendor: 'test',
        validate: (v) =>
            typeof v === 'boolean'
                ? { value: v }
                : { issues: [{ message: 'no' }] },
    },
}

const Adopted = held(string('Y', 'N'), flag, {
    encode: (b: boolean) => (b ? 'Y' : 'N'),
    decode: (s: string) => s === 'Y',
})

type Cat = {
    petId: string
    species: 'CAT'
    status: 'IN' | 'OUT'
    adopted: boolean
}

type Dog = { petId: string; species: 'DOG'; status: 'IN'; adopted: boolean }

const Tagged = item(
    discriminatedUnion('species', [
        object({
            petId: string,
            species: string('CAT'),
            status: string('IN', 'OUT'),
            adopted: Adopted,
        }),
        object({
            petId: string,
            species: string('DOG'),
            status: string('IN'),
            adopted: Adopted,
        }),
    ]),
)

const housed: Cat = { petId: 'p1', species: 'CAT', status: 'IN', adopted: true }

type Transfer = {
    id: string
    to: { ownerId: string; name: string }
    meta: { kind: 'a'; a: string } | { kind: 'b'; a: string; b: string }
}

describe('a key component that reads a path', () => {
    describe('the forms that a transform on the parent attribute writes today', () => {
        it('prints the tag of an options object in place of the name: the owner of a pet transfer', () => {
            type Transfer = {
                id: string
                to: { ownerId: string; name: string }
                from: { ownerId: string; name: string }
            }
            const Transfers = tableEntry<Transfer>()({
                PK: ['id'],
                GSI1PK: [{ at: ['to', 'ownerId'], tag: 'ownerId' }],
                GSI2PK: [{ at: ['from', 'ownerId'], tag: 'ownerId' }],
            })
            const key = Transfers.unsafeKey('GSI1PK', { to: { ownerId: 'u1' } })
            key satisfies 'ownerId#u1'
            expect(key).toBe('ownerId#u1')
            expect(
                Transfers.unsafeKey('GSI2PK', { from: { ownerId: 'u2' } }),
            ).toBe('ownerId#u2')
        })

        it('prints the tag of a path that names a collar', () => {
            type Pet = {
                storeId: string
                collar: { tagId: string; color: string }
            }
            const Pets = tableEntry<Pet>()({
                PK: ['storeId', { at: ['collar', 'tagId'], tag: 'collar' }],
            })
            expect(
                Pets.unsafeKey('PK', {
                    storeId: 's1',
                    collar: { tagId: 'c1' },
                }),
            ).toBe('STOREID#s1#collar#c1')
        })

        it('prints a number at a path under a tag: the price of a listing', () => {
            type Listing = {
                id: string
                price: { amount: number; currency: string }
            }
            const Listings = tableEntry<Listing>()({
                GSI1SK: [{ at: ['price', 'amount'], tag: 'PRICE' }],
            })
            const key = Listings.unsafeKey('GSI1SK', {
                price: { amount: 1.5 },
            })
            expect(key).toBe('PRICE#1.5')
        })

        it('takes the default of a path that is absent, through a transform tuple', () => {
            type Pet = { id: string; vaccine?: { lastDose: string } }
            const Pets = tableEntry<Pet>()({
                PK: ['id'],
                SK: [
                    {
                        at: ['vaccine', 'lastDose'],
                        value: (x: string) => x,
                        default: '0',
                    },
                ],
            })
            expect(untyped(Pets)('SK', { id: 'p' })).toBe('LASTDOSE#0')
            expect(Pets.unsafeKey('SK', { vaccine: { lastDose: '5' } })).toBe(
                'LASTDOSE#5',
            )
            expect(Pets.unsafeToEntry({ id: 'p' }).SK).toBe('LASTDOSE#0')
        })
    })

    it('does not require a sibling of the path in the key input', () => {
        type Transfer = { id: string; to: { ownerId: string; name: string } }
        const Transfers = tableEntry<Transfer>()({
            GSI1PK: [{ at: ['to', 'ownerId'] }],
        })
        expect(Transfers.unsafeKey('GSI1PK', { to: { ownerId: 'u1' } })).toBe(
            'OWNERID#u1',
        )
        const _lacks = () =>
            // @ts-expect-error the path `to.ownerId` is required
            Transfers.unsafeKey('GSI1PK', { to: { name: 'n' } })
        expect(typeof _lacks).toBe('function')
    })

    it('refuses a component with no default whose path goes through an option that lacks the name, because the builder throws for that option', () => {
        type Doc = {
            id: string
            meta: { kind: 'a'; a: string } | { kind: 'b'; b: string }
        }
        const Docs = tableEntry<Doc>()({
            PK: [{ at: ['meta', 'kind'] }],
            // @ts-expect-error `meta.a` can be absent: the option `b` lacks `a`
            SK: [{ at: ['meta', 'a'] }],
        })
        expect(Docs.unsafeKey('PK', { meta: { kind: 'b' } })).toBe('KIND#b')
        expect(Docs.unsafeKey('SK', { meta: { a: 'x' } })).toBe('A#x')
        expect(
            Docs.unsafeToEntry({ id: 'd', meta: { kind: 'a', a: 'x' } }).SK,
        ).toBe('A#x')
        {
            const refused = Docs.toEntry({
                id: 'd',
                meta: { kind: 'b', b: 'y' },
            })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/meta\.a/)
        }
    })

    it('refuses a component with no default where an option lacks a name above the last name', () => {
        type Nested = {
            id: string
            meta: { kind: 'a'; a: { id: string } } | { kind: 'b'; b: string }
        }
        tableEntry<Nested>()({
            PK: ['id'],
            // @ts-expect-error `meta.a.id` can be absent: the option `b` lacks `a`
            SK: [{ at: ['meta', 'a', 'id'] }],
        })
    })

    it('accepts a path through a union where a default stands, or where each option holds the name', () => {
        type Doc = {
            id: string
            meta: { kind: 'a'; a: string } | { kind: 'b'; b: string }
        }
        const Defaulted = tableEntry<Doc>()({
            PK: ['id'],
            SK: [
                { at: ['meta', 'a'], value: (a: string) => a, default: 'none' },
            ],
        })
        expect(
            Defaulted.unsafeToEntry({ id: 'd', meta: { kind: 'b', b: 'y' } })
                .SK,
        ).toBe('A#none')
        type Both = {
            id: string
            meta: { kind: 'a'; a: string } | { kind: 'b'; a: string; b: string }
        }
        const Shared = tableEntry<Both>()({
            PK: [{ at: ['meta', 'kind'] }],
            SK: [{ at: ['meta', 'a'] }],
        })
        expect(Shared.unsafeKey('SK', { meta: { a: 'x' } })).toBe('A#x')
    })

    describe('the parameter of the transform of a path', () => {
        type Transfer = {
            id: string
            to: { ownerId: string }
            vaccine?: { lastDose: string }
        }

        it('refuses a function with no annotation, because the constraint states no type for the parameter of a path', () => {
            tableEntry<Transfer>()({
                PK: ['id'],
                SK: [
                    {
                        at: ['to', 'ownerId'],
                        // @ts-expect-error a parameter with no annotation has no type at a path: annotate it
                        value: (x) => String(x).toUpperCase(),
                    },
                ],
            })
        })

        it('reads the parameter that the annotation states, and the run time passes the value', () => {
            const Transfers = tableEntry<Transfer>()({
                PK: ['id'],
                SK: [
                    {
                        at: ['to', 'ownerId'],
                        value: (x: string) => x.toUpperCase(),
                    },
                ],
            })
            expect(Transfers.unsafeKey('SK', { to: { ownerId: 'o1' } })).toBe(
                'OWNERID#O1',
            )
        })

        it('accepts a parameter whose annotation the value at the path fits', () => {
            const Transfers = tableEntry<Transfer>()({
                PK: [{ at: ['to', 'ownerId'], value: (x: string) => x }],
            })
            expect(Transfers.unsafeKey('PK', { to: { ownerId: 'u' } })).toBe(
                'OWNERID#u',
            )
        })

        it('refuses a parameter whose annotation the value at the path does not fit', () => {
            tableEntry<Transfer>()({
                PK: [
                    // @ts-expect-error the value at `to.ownerId` is a string
                    { at: ['to', 'ownerId'], value: (x: number) => x },
                ],
            })
        })

        it('refuses a path whose value can be absent where no default is given', () => {
            tableEntry<Transfer>()({
                // @ts-expect-error `vaccine.lastDose` can be absent
                PK: [{ at: ['vaccine', 'lastDose'] }],
            })
        })

        it('refuses a transform at a path whose value can be absent where no default is given, because the builder throws for an absent value', () => {
            const Pets = tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error `vaccine.lastDose` can be absent: the record needs a default
                SK: [{ at: ['vaccine', 'lastDose'], value: (x: string) => x }],
            })
            const absent: Transfer = { id: 'p', to: { ownerId: 'u' } }
            {
                const refused = Pets.toEntry(absent)
                expect(refused).toBeInstanceOf(CodecError)
                if (refused instanceof CodecError)
                    expect(refused.message).toMatch(
                        /Attribute vaccine\.lastDose not found/,
                    )
            }
        })

        it('refuses a tag at a path whose value can be absent, because a tag has no slot for a default', () => {
            const Pets = tableEntry<Transfer>()({
                PK: ['id'],
                // @ts-expect-error `vaccine.lastDose` can be absent: write a record with a default
                SK: [{ at: ['vaccine', 'lastDose'], tag: 'DOSE' }],
            })
            const absent: Transfer = { id: 'p', to: { ownerId: 'u' } }
            {
                const refused = Pets.toEntry(absent)
                expect(refused).toBeInstanceOf(CodecError)
                if (refused instanceof CodecError)
                    expect(refused.message).toMatch(
                        /Attribute vaccine\.lastDose not found/,
                    )
            }
        })

        it('refuses a transform at a path under a null parent where no default is given', () => {
            type Nullable = { id: string; vaccine: { lastDose: string } | null }
            const Pets = tableEntry<Nullable>()({
                PK: ['id'],
                // @ts-expect-error the parent can be null, so `vaccine.lastDose` can be absent: the record needs a default
                SK: [{ at: ['vaccine', 'lastDose'], value: (x: string) => x }],
            })
            const absent: Nullable = { id: 'p', vaccine: null }
            {
                const refused = Pets.toEntry(absent)
                expect(refused).toBeInstanceOf(CodecError)
                if (refused instanceof CodecError)
                    expect(refused.message).toMatch(
                        /Attribute vaccine\.lastDose not found/,
                    )
            }
        })

        it('accepts a transform at a path whose value can be null where no default is given, because a null is a value that the transform reads', () => {
            type Chipped = { id: string; chip: { serial: string | null } }
            const Pets = tableEntry<Chipped>()({
                PK: ['id'],
                SK: [
                    {
                        at: ['chip', 'serial'],
                        value: (x: string | null) => x ?? 'NONE',
                    },
                ],
            })
            const unchipped: Chipped = { id: 'p', chip: { serial: null } }
            expect(Pets.unsafeToEntry(unchipped).SK).toBe('SERIAL#NONE')
        })

        it('refuses a tag at a path whose value can be null, because a component with no transform does not print a null', () => {
            type Chipped = { id: string; chip: { serial: string | null } }
            const Pets = tableEntry<Chipped>()({
                PK: ['id'],
                // @ts-expect-error `chip.serial` can be null: write a record with a function that reads the null
                SK: [{ at: ['chip', 'serial'], tag: 'CHIP' }],
            })
            const unchipped: Chipped = { id: 'p', chip: { serial: null } }
            {
                const refused = Pets.toEntry(unchipped)
                expect(refused).toBeInstanceOf(CodecError)
                if (refused instanceof CodecError)
                    expect(refused.message).toMatch(
                        /Attribute chip\.serial not found/,
                    )
            }
        })

        it('accepts a transform at a path that can be absent where a default is given, and prints the default', () => {
            const Pets = tableEntry<Transfer>()({
                PK: ['id'],
                SK: [
                    {
                        at: ['vaccine', 'lastDose'],
                        value: (x: string) => x,
                        default: '0',
                    },
                ],
            })
            const absent: Transfer = { id: 'p', to: { ownerId: 'u' } }
            expect(Pets.unsafeToEntry(absent).SK).toBe('LASTDOSE#0')
        })
    })

    it('refuses a path that no option of the entity holds', () => {
        type Transfer = { id: string; to: { ownerId: string } }
        tableEntry<Transfer>()({
            // @ts-expect-error `to.zz` is no path of the entity
            PK: [{ at: ['to', 'zz'] }],
        })
    })

    it('refuses a position in a path, in the type', () => {
        type Cart = { id: string; items: { sku: string }[] }
        const build = () =>
            tableEntry<Cart>()({
                // @ts-expect-error a key path reads objects only
                PK: [{ at: ['items', '0', 'sku'] }],
            })
        expect(build).toBeTypeOf('function')
    })

    it('treats an absent name on the path as an absent component, and the error holds no value', () => {
        type Transfer = { id: string; to: { ownerId: string } }
        const Transfers = tableEntry<Transfer>()({
            PK: ['id', { at: ['to', 'ownerId'] }],
        })
        const secret = 'secret-value'
        const run = () => untyped(Transfers)('PK', { id: secret, to: {} })
        expect(run).toThrow(CodecError)
        expect(run).toThrow(/Attribute to\.ownerId not found/)
        expect(run).not.toThrow(new RegExp(secret))
        expect(
            untyped(Transfers)('PK', { id: 'i' }, { allowPartial: true }),
        ).toBe('ID#i')
        // an inherited property is no value
        const inherited = Object.create({ ownerId: 'u' })
        expect(() =>
            untyped(Transfers)('PK', { id: 'i', to: inherited }),
        ).toThrow(/Attribute to\.ownerId not found/)
    })

    it('holds no attribute value in the error of a top-level component either', () => {
        type Row = { a: string; b: string }
        const Rows = tableEntry<Row>()({ PK: ['a', 'b'] })
        const secret = 'secret-value'
        const run = () => untyped(Rows)('PK', { a: secret })
        expect(run).toThrow(/Attribute b not found/)
        expect(run).not.toThrow(new RegExp(secret))
    })

    it('reads a tuple as a path, and a name with a `.` as the attribute of that name', () => {
        type Odd = { 'a.b': string; a: { b: string } }
        const Odds = tableEntry<Odd>()({ PK: [{ at: ['a', 'b'] }] })
        expect(Odds.unsafeKey('PK', { a: { b: 'nested' } })).toBe('B#nested')
        // the type refuses the name of the attribute, and the run time finds no value at the path
        // @ts-expect-error a key of the path `a`, `b` reads the object at 'a', so the call gives it
        const flat = () => Odds.unsafeKey('PK', { 'a.b': 'flat' })
        expect(flat).toThrow(/Attribute a\.b not found/)
        const Attribute = tableEntry<Odd>()({ PK: ['a.b'] })
        expect(Attribute.unsafeKey('PK', { 'a.b': 'flat' })).toBe('A.B#flat')
    })
})

describe('a discriminator that reads a path', () => {
    type Thing =
        | { id: string; tag: 'T1'; meta: { kind: 'dog'; breed: string } }
        | { id: string; tag: 'T1'; meta: { kind: 'cat' } }
        | { id: string; tag: 'T2'; n: string }

    const Things = tableEntry<Thing>()({
        PK: ['id'],
        SK: {
            discriminator: 'tag',
            spec: {
                T1: {
                    discriminator: ['meta', 'kind'],
                    spec: { dog: [{ at: ['meta', 'breed'] }], cat: null },
                },
                T2: ['n'],
            },
        },
    })

    it('selects the arm by the value at the path, at depth two', () => {
        const dog = { tag: 'T1', meta: { kind: 'dog', breed: 'pug' } } as const
        expect(Things.unsafeKey('SK', dog)).toBe('BREED#pug')
        const cat = { tag: 'T1', meta: { kind: 'cat' } } as const
        expect(Things.unsafeKey('SK', cat)).toBeUndefined()
        expect(Things.unsafeKey('SK', { tag: 'T2', n: 'v' })).toBe('N#v')
    })

    it('refuses an absent segment of the path, and a literal that names no arm, with no value in the error', () => {
        const secret = 'secret-value'
        const run = (item: object) => () => untyped(Things)('SK', item)
        expect(run({ tag: 'T1', meta: {} })).toThrow(
            /Discriminator meta\.kind not found/,
        )
        expect(run({ tag: 'T1', meta: { kind: secret } })).toThrow(
            /Discriminator value of meta\.kind/,
        )
        expect(run({ tag: 'T1', meta: { kind: secret } })).not.toThrow(
            new RegExp(secret),
        )
        expect(run({ tag: 'T1', meta: { kind: 'constructor' } })).toThrow(
            CodecError,
        )
    })

    it('refuses an inner arm that reads an attribute of another variant', () => {
        tableEntry<Thing>()({
            PK: ['id'],
            SK: {
                discriminator: 'tag',
                spec: {
                    T1: {
                        discriminator: ['meta', 'kind'],
                        // @ts-expect-error `n` exists only on `T2`
                        spec: { dog: ['n'], cat: null },
                    },
                    T2: ['n'],
                },
            },
        })
    })

    it('reads each path of the case back from the entry that wrote it', () => {
        const items = [
            { id: '1', tag: 'T1', meta: { kind: 'dog', breed: 'pug' } },
            { id: '2', tag: 'T1', meta: { kind: 'cat' } },
            { id: '3', tag: 'T2', n: 'v' },
        ] as const
        for (const item of items) {
            expect(Things.fromEntry(Things.unsafeToEntry(item))).toEqual(item)
        }
    })
})

describe('the round trip of the entries that read a path', () => {
    it('reads back what toEntry wrote, for a tag, a path and a default', () => {
        type Transfer = { id: string; to: { ownerId: string; name: string } }
        const Transfers = tableEntry<Transfer>()({
            PK: ['id'],
            GSI1PK: [{ at: ['to', 'ownerId'], tag: 'ownerId' }],
        })
        const item = { id: 'a', to: { ownerId: 'u', name: 'n' } }
        expect(Transfers.fromEntry(Transfers.unsafeToEntry(item))).toEqual(item)
        const entry = {
            ...Transfers.unsafeToEntry(item),
            GSI1PK: 'ownerId#other' as const,
        }
        expect(Transfers.fromEntry(entry)).toEqual(item)
    })
})

describe('the change of a key that reads a path', () => {
    type Thing = {
        id: string
        meta: { kind: string; size: number }
        label: string
    }
    const Things = tableEntry<Thing>()({
        PK: ['id'],
        GSI1PK: [{ at: ['meta', 'kind'] }, 'label'],
        GSI2PK: [{ at: 'meta', value: (m: { kind: string }) => m.kind }],
    })

    it('rebuilds each key that reads a path below a written attribute', () => {
        const { set: keys } = Things.unsafeKeyUpdates({
            meta: { kind: 'k', size: 1 },
            label: 'l',
        })
        expect(keys.GSI1PK).toEqual({ S: 'KIND#k#LABEL#l' })
        expect(keys.GSI2PK).toEqual({ S: 'META#k' })
    })

    it('refuses a write that reaches a key by a path and leaves a component of the key out', () => {
        const _lacks = () =>
            // @ts-expect-error `label` is a component of the key that the write reaches
            Things.unsafeKeyUpdates({ meta: { kind: 'k', size: 1 } })
        expect(_lacks).toThrow(
            /'label' is not given\. The keys tie 'meta', 'meta\.kind', 'label' together/,
        )
    })

    it('reads a write to a path as a change of each key that reads the attribute above it', () => {
        const write = () =>
            // @ts-expect-error a write names an attribute of the entity, and `meta.kind` is a path
            Things.unsafeKeyUpdates({ 'meta.kind': 'k', label: 'l' })
        // `GSI2PK` reads the whole of `meta`, and the write gives only a part of it
        expect(write).toThrow(CodecError)
    })
})

describe('a component meets a decided attribute through its first name', () => {
    it('rebuilds the key of a path whose last name is a decided attribute', () => {
        const Dogs = tableItem<{
            id: string
            kind: 'dog'
            meta: { kind: string }
        }>()(
            { PK: ['id'], SK: [{ at: ['meta', 'kind'] }] },
            {
                codec: item(
                    object({
                        id: string,
                        kind: string('dog'),
                        meta: object({ kind: string }),
                    }),
                ),
            },
        )
        expect(Dogs.unsafeKeyUpdates({ meta: { kind: 'k' } }).set).toEqual({
            SK: { S: 'KIND#k' },
        })
    })
})

describe('a path reads into objects only', () => {
    it('gives no key where a string stands at the path and the name is a property of the string', () => {
        const Names = tableEntry<{ id: string; name: { length: number } }>()({
            PK: ['id'],
            SK: [{ at: ['name', 'length'] }],
        })
        expect(() => Names.unsafeKeys(['SK'], { name: 'abc' })).toThrow(
            CodecError,
        )
    })
})

describe('a key of one attribute at a path', () => {
    it('refuses a value at the path that the codec refuses, and holds no raw value in the key', () => {
        const isNote = (text: string): text is string => text.startsWith('n')
        const Notes = tableItem<Noted>()(
            { PK: ['id'], SK: { at: ['meta', 'note'] } },
            {
                codec: itemOf(
                    object({
                        id: string,
                        meta: object({
                            note: refine(string, isNote),
                            grams: number,
                        }),
                    }),
                ),
            },
        )
        const refused = Notes.keys(['SK'], { meta: { note: 'x', grams: 1 } })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.message).toMatch(
                /^the codec refuses the value at 'meta\.note'/,
            )
    })

    it('refuses a key of one attribute at a value that the codec refuses, with the path and the kind of the codec and no value', () => {
        const isNote = (text: string): text is string => text.startsWith('n')
        const Notes = tableItem<Noted>()(
            { PK: ['id'], SK: { at: ['meta', 'note'] } },
            {
                codec: itemOf(
                    object({
                        id: string,
                        meta: object({
                            note: refine(string, isNote),
                            grams: number,
                        }),
                    }),
                ),
            },
        )
        const refused = Notes.key('SK', { meta: { note: 'secret' } })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError) {
            expect(refused.kind).toBe('refused')
            expect(refused.message).toBe(
                "the codec refuses the value at 'meta.note', so the key cannot hold the value.",
            )
        }
        expect(Notes.key('SK', { meta: { note: 'n1' } })).toBe('n1')
    })

    it('prints the value at the path, in an entry with no codec', () => {
        const Notes = tableEntry<Noted>()({
            PK: ['id'],
            SK: { at: ['meta', 'note'] },
        })
        const key = Notes.unsafeKey('SK', { meta: { note: 'x' } })
        expect(key).toBe('x')
        expectTypeOf(key).toEqualTypeOf<'x'>()
        const entry = Notes.unsafeToEntry({
            id: 'a',
            meta: { note: 'x', grams: 1 },
        })
        expect(entry.SK).toBe('x')
        expectTypeOf(entry.SK).toEqualTypeOf<'x'>()
    })

    it('holds the number that the codec writes at the path, and writes it as an N in the row', () => {
        const Notes = tableItem<Noted>()(
            { PK: ['id'], SK: { at: ['meta', 'grams'] } },
            { codec: itemOf(object({ id: string, meta })) },
        )
        const key = Notes.unsafeKey('SK', { meta: { grams: 90 } })
        expect(key).toBe(90)
        expectTypeOf(key).toEqualTypeOf<90>()
        // the row member is the one that the codec writes at the path
        expect(
            Notes.unsafeKeys(['SK'], { meta: { note: 'n', grams: 90 } }),
        ).toEqual({
            SK: { N: '90' },
        })
    })

    it('prints the stored text under the adapter of a caller at the path', () => {
        type Weighed = { id: string; meta: { grams: number } }
        const Notes = tableItem<Weighed>()(
            { PK: ['id'], SK: { at: ['meta', 'grams'] } },
            {
                codec: itemOf(
                    object({ id: string, meta: object({ grams: Hexed }) }),
                ),
            },
        )
        const key = Notes.unsafeKey('SK', { meta: { grams: 255 } })
        expect(key).toBe('ff')
        expectTypeOf(key).toEqualTypeOf<string>()
    })

    it('refuses a path that the entity does not hold, in the type', () => {
        tableEntry<Noted>()(
            // @ts-expect-error the entity has no 'meta.nope'
            { PK: ['id'], SK: { at: ['meta', 'nope'] } },
        )
    })

    it('refuses a path into a refine, in the type and at construction', () => {
        const Meta = refine(
            meta,
            (v: {
                readonly note: string
                readonly grams: number
            }): v is { readonly note: string; readonly grams: number } =>
                v.note !== '',
        )
        expect(() =>
            tableItem<Noted>()(
                // @ts-expect-error a path cannot go into refine
                { PK: ['id'], SK: { at: ['meta', 'note'] } },
                { codec: itemOf(object({ id: string, meta: Meta })) },
            ),
        ).toThrow(/cannot address/)
    })
})

describe('a component of a key that the codec declares no attribute of is refused at construction', () => {
    it('refuses a name in a list of components, with the name and the reason', () => {
        const run = () =>
            tableItem<Pet>()(
                // @ts-expect-error the entity holds no attribute 'ghost'
                { PK: ['id'], SK: ['ghost'] },
                { codec: item(object(codec)) },
            )
        expect(run).toThrow(RotoriseError)
        expect(run).toThrow(`'ghost' ${refusal}`)
    })

    it('refuses a key of one attribute that the codec does not declare', () => {
        expect(() =>
            tableItem<Pet>()(
                // @ts-expect-error the entity holds no attribute 'ghost'
                { PK: ['id'], GSI1PK: 'ghost' },
                { codec: item(object(codec)) },
            ),
        ).toThrow(`'ghost' ${refusal}`)
    })

    it('refuses a component with a transform at a name that the codec does not declare', () => {
        expect(() =>
            tableItem<Pet>()(
                {
                    PK: ['id'],
                    // @ts-expect-error the entity holds no attribute 'ghost'
                    SK: [{ at: 'ghost', value: (v: string) => v }],
                },
                { codec: item(object(codec)) },
            ),
        ).toThrow(`'ghost' ${refusal}`)
    })
})

describe('a component of a key that the codec can write is accepted', () => {
    it('builds a key at a declared name, and gives the same item as before', () => {
        const Declared = tableItem<Pet>()(
            { PK: ['id'], SK: ['note'] },
            { codec: item(object(codec)) },
        )
        expect(Declared.encode({ id: 'i', note: 'n' })).toMatchObject({
            PK: { S: 'ID#i' },
            SK: { S: 'NOTE#n' },
        })
    })

    it('builds a key at a name that only one variant of a tagged codec declares', () => {
        type Dog = { id: string; kind: 'dog'; bark: string }
        type Cat = { id: string; kind: 'cat'; lives: number }
        const Animals = tableItem<Dog | Cat>()(
            // @ts-expect-error the type merges the variants, and only one variant declares 'bark'
            { PK: ['id'], SK: ['bark'] },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            kind: string('dog'),
                            id: string,
                            bark: string,
                        }),
                        object({ kind: string('cat'), id: string }),
                    ]),
                ),
            },
        )
        expect(Animals).toBeDefined()
    })

    it('builds a key at any name where the codec holds an open rest', () => {
        const Open = tableItem<Pet>()(
            // @ts-expect-error the entity holds no attribute 'extra'
            { PK: ['id'], SK: ['extra'] },
            {
                codec: item(object({ id: string }, [string, optional(string)])),
            },
        )
        expect(Open).toBeDefined()
    })
})

describe('an entry with no codec holds no fact about the names', () => {
    it('builds the entry, and toEntry gives an error value for the item', () => {
        // @ts-expect-error the entity holds no attribute 'ghost'
        const Plain = tableEntry<Pet>()({ PK: ['id'], SK: ['ghost'] })
        expect(Plain.toEntry({ id: 'i', note: 'n' })).toBeInstanceOf(CodecError)
    })
})

describe('a name that can be absent reaches a key through a record with a default', () => {
    type Opt = { id: string; note?: string }

    it('refuses the name as a plain component, and builds the default into the key', () => {
        const Plain = tableEntry<Opt>()({
            PK: ['id'],
            // @ts-expect-error the name can be absent, and a plain component has no value there
            SK: ['note'],
        })
        expect(Plain.toEntry({ id: 'i' })).toBeInstanceOf(CodecError)
        const Defaulted = tableEntry<Opt>()({
            PK: ['id'],
            SK: [{ at: 'note', default: 'NONE' }],
        })
        expect(Defaulted.toEntry({ id: 'i' })).toMatchObject({
            SK: 'NOTE#NONE',
        })
        expect(Defaulted.toEntry({ id: 'i', note: 'n' })).toMatchObject({
            SK: 'NOTE#n',
        })
    })
})

describe('a key of one attribute states the stored text at each depth of a match', () => {
    it('is the stored text below one match', () => {
        const OneLevel = tableItem<Cat | Dog>()(
            {
                PK: ['petId'],
                SK: {
                    discriminator: 'species',
                    spec: { CAT: 'adopted', DOG: null },
                },
            },
            { codec: Tagged },
        )
        const key = OneLevel.unsafeKey('SK', housed)
        expectTypeOf(key).toEqualTypeOf<'N' | 'Y'>()
        expect(key).toBe('Y')
    })

    it('is the stored text below a second match, in key and in encode', () => {
        const TwoLevels = tableItem<Cat | Dog>()(
            {
                PK: ['petId'],
                SK: {
                    discriminator: 'species',
                    spec: {
                        CAT: {
                            discriminator: 'status',
                            spec: { IN: 'adopted', OUT: null },
                        },
                        DOG: null,
                    },
                },
            },
            { codec: Tagged },
        )
        const key = TwoLevels.unsafeKey('SK', housed)
        const stored = TwoLevels.unsafeEncode(housed).SK
        expectTypeOf(key).toEqualTypeOf<'N' | 'Y' | undefined>()
        expectTypeOf(stored).toEqualTypeOf<Attribute<'S'> | undefined>()
        expect(key).toBe('Y')
        expect(stored).toEqual({ S: 'Y' })
    })

    it('is the value of the entity at each depth where the entry has no codec', () => {
        type Weighed =
            | {
                  petId: string
                  species: 'CAT'
                  status: 'IN' | 'OUT'
                  weight: number
              }
            | { petId: string; species: 'DOG'; status: 'IN'; weight: number }
        const Plain = tableEntry<Weighed>()({
            PK: ['petId'],
            SK: {
                discriminator: 'species',
                spec: {
                    CAT: {
                        discriminator: 'status',
                        spec: { IN: 'weight', OUT: null },
                    },
                    DOG: null,
                },
            },
        })
        const weighed: Weighed = {
            petId: 'p1',
            species: 'CAT',
            status: 'IN',
            weight: 5,
        }
        const key = Plain.unsafeKey('SK', weighed)
        expectTypeOf(key).toEqualTypeOf<number | undefined>()
        expect(key).toBe(5)
    })
})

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

describe('the type walk and the runtime walk agree', () => {
    /**
     * Only the runtime walk takes `given`, because narrowing needs a value and the type has none.
     * That is a deliberate asymmetry rather than a drift: with the discriminant known, the walk
     * returns a subset of what the type asks for, and asking for more than is needed is the safe
     * direction.
     */
    it('narrows to one variant when the discriminant is known, and never widens', () => {
        const spec = {
            discriminator: 'type',
            spec: { CARD: ['vendorId'], PICKUP: ['storeId'] },
        } as const

        const wide = keyComponents(spec).map((path) => path.join('.'))
        const narrow = keyComponents(spec, { type: 'CARD' }).map((path) =>
            path.join('.'),
        )

        expect([...narrow].sort()).toEqual(['type', 'vendorId'])
        for (const component of narrow) expect(wide).toContain(component)
    })

    /**
     * The discriminator of a key can name a path below the top level. The change holds the value at
     * that path, so the type asks for the components of the variant that the value selects, as the
     * run time builds the key from them.
     */
    it('asks for the components of the variant that a dotted discriminant selects', () => {
        type Pet =
            | { petId: string; meta: { kind: 'DOG' }; collar: string }
            | { petId: string; meta: { kind: 'CAT' }; bell: string }
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            GSI1PK: {
                discriminator: ['meta', 'kind'],
                spec: { DOG: ['collar'], CAT: ['bell'] },
            },
        })
        expect(
            Pets.unsafeKeyUpdates({ meta: { kind: 'DOG' }, collar: 'red' }).set,
        ).toEqual({ GSI1PK: { S: 'COLLAR#red' } })
        expect(() =>
            // @ts-expect-error `collar` is a component of the variant that the write selects
            Pets.unsafeKeyUpdates({ meta: { kind: 'DOG' } }),
        ).toThrow(/'collar' is not given/)
    })
})

describe('the components that the runtime walk gives are paths of names', () => {
    it('gives a name as a path of one name, and a path as its names', () => {
        expect(keyComponents(['petId', { at: ['owner', 'name'] }])).toEqual([
            ['petId'],
            ['owner', 'name'],
        ])
    })

    it('keeps a name that holds a dot apart from the path of two names, because the text joined by a dot is no identity', () => {
        expect(
            keyComponents([
                { at: ['owner.name', 'x'] },
                { at: ['owner', 'name', 'x'] },
            ]),
        ).toEqual([
            ['owner.name', 'x'],
            ['owner', 'name', 'x'],
        ])
    })
})

describe('A schema that holds a malformed key path is refused where the schema is read', () => {
    type Pet = {
        petId: string
        kind: 'DOG' | 'CAT'
        ownerId: string
    }

    const declare = (schema: object): void => {
        ;(tableEntry<Pet>() as (schema: object) => unknown)(schema)
    }

    const refusal =
        /is a path of two names or more: the name 1 has no character/

    describe('a schema that holds a malformed key path', () => {
        it('refuses the path of a whole spec', () => {
            expect(() => declare({ PK: { at: ['a', ''] } })).toThrow(refusal)
        })

        it('refuses the path of a list of names', () => {
            expect(() => declare({ PK: ['petId', { at: ['a', ''] }] })).toThrow(
                refusal,
            )
        })

        it('refuses the path at the head of a transform tuple', () => {
            expect(() =>
                declare({
                    PK: [{ at: ['a', ''], value: (value: unknown) => value }],
                }),
            ).toThrow(refusal)
        })

        it('refuses the discriminator of a match', () => {
            expect(() =>
                declare({
                    PK: { discriminator: ['a', ''], spec: { DOG: ['petId'] } },
                }),
            ).toThrow(refusal)
        })

        it('refuses the path in an arm of a match, whether or not an item selects the arm', () => {
            expect(() =>
                declare({
                    PK: {
                        discriminator: 'kind',
                        spec: { DOG: ['petId'], CAT: [{ at: ['a', ''] }] },
                    },
                }),
            ).toThrow(refusal)
        })

        it('refuses the path in a grouped case of a match', () => {
            expect(() =>
                declare({
                    PK: {
                        discriminator: 'kind',
                        cases: [[['DOG', 'CAT'], [{ at: ['a', ''] }]]],
                    },
                }),
            ).toThrow(refusal)
        })

        it('refuses an empty name, because a name has a character', () => {
            expect(() => declare({ PK: '' })).toThrow(
                /a name of one character or more/,
            )
            expect(() => declare({ PK: [''] })).toThrow(
                /a name of one character or more/,
            )
        })

        it('admits a well formed path in each position', () => {
            expect(() =>
                declare({
                    PK: ['petId'],
                    SK: {
                        discriminator: 'kind',
                        spec: {
                            DOG: ['ownerId'],
                            CAT: [{ at: ['owner', 'id'] }],
                        },
                    },
                }),
            ).not.toThrow()
        })
    })
})

describe('**A tag at a path takes a default, as a transform does.** The default stands for a value that is `undefined`, and for an object above the path that is absent', () => {
    type Pet = { petId: string; owner?: { id: string } }

    type Housed = { petId: string; shelter: { code: string } | null }

    type Leaf = { petId: string; shelter: { code: string | null } }

    describe('a tag at a path takes a default', () => {
        const Pets = tableEntry<Pet>()({
            PK: ['petId'],
            SK: [{ at: ['owner', 'id'], tag: 'ID', default: 'none' }],
        })

        it('prints the default under the tag where the object above the path is absent', () => {
            const pet: Pet = { petId: 'p1' }
            expect(Pets.unsafeKey('SK', pet)).toBe('ID#none')
            expect(Pets.unsafeToEntry(pet).SK).toBe('ID#none')
            expect(Pets.unsafeKey('SK', pet, { allowPartial: true })).toBe(
                'ID#none',
            )
        })

        it('states the key as the tag and the default where the object is absent, and as the tag and the value where it may be present', () => {
            const absent = Pets.unsafeKey('SK', {})
            expectTypeOf(absent).toEqualTypeOf<'ID#none'>()
            const present = Pets.unsafeKey('SK', { owner: { id: 'o1' } })
            expectTypeOf(present).toEqualTypeOf<'ID#none' | 'ID#o1'>()
            expectTypeOf(
                Pets.unsafeKey('SK', {}, { allowPartial: true }),
            ).toEqualTypeOf<'ID#none'>()
            const held: Pet = { petId: 'p1' }
            const either = Pets.unsafeKey('SK', held)
            expectTypeOf(either).toEqualTypeOf<`ID#${string}`>()
            expectTypeOf(Pets.key('SK', held)).toEqualTypeOf<
                typeof either | CodecError
            >()
        })

        it('does not stand for an empty text: the value is present and prints nothing', () => {
            const refused = Pets.key('SK', { owner: { id: '' } })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Attribute owner\.id not found/)
        })

        it('refuses a default of another type on the element that holds it', () => {
            tableEntry<Pet>()({
                PK: ['petId'],
                // @ts-expect-error the value at `owner.id` is a string, so the default is a string
                SK: [{ at: ['owner', 'id'], tag: 'ID', default: 5 }],
            })
        })
    })

    describe('a tag with a default meets the rules of a component with no transform', () => {
        it('stands for the value where the object above the path is null, because the path reads nothing there', () => {
            const Houses = tableEntry<Housed>()({
                PK: ['petId'],
                SK: [{ at: ['shelter', 'code'], tag: 'AT', default: 'x' }],
            })
            expect(Houses.unsafeKey('SK', { shelter: null })).toBe('AT#x')
            expect(Houses.unsafeKey('SK', { shelter: { code: 'c1' } })).toBe(
                'AT#c1',
            )
        })

        it('refuses a value that can be null, because a default stands for an absent value only', () => {
            const Leaves = tableEntry<Leaf>()({
                PK: ['petId'],
                // @ts-expect-error the value can be null, and a default does not stand for a null
                SK: [{ at: ['shelter', 'code'], tag: 'AT', default: 'x' }],
            })
            const refused = Leaves.key('SK', { shelter: { code: null } })
            expect(refused).toBeInstanceOf(CodecError)
        })

        it('is the same rule at a top level name, in the type and at run time', () => {
            const Notes = tableEntry<{ petId: string; note?: string }>()({
                PK: ['petId'],
                SK: [{ at: 'note', tag: 'DOSE', default: 'x' }],
            })
            const none: { note?: string } = {}
            expectTypeOf(
                Notes.unsafeKey('SK', none),
            ).toEqualTypeOf<`DOSE#${string}`>()
            expect(Notes.unsafeKey('SK', none)).toBe('DOSE#x')
            expect(Notes.unsafeKey('SK', { note: 'z' })).toBe('DOSE#z')
        })
    })
})
