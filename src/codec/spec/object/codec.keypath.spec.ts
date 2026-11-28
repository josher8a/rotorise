/**
 * A key component and a discriminator read a path.
 *
 * A path joins names with `.` and reads into objects only. The name that a path prints is its last
 * name, and a tag in an options object prints in place of the name. The key input is the deep pick of
 * the paths that the key reads: a sibling of a path is not required. A position in brackets is no
 * key path. An absent name anywhere on the path is an absent component, and an error names the path
 * and holds no value.
 */
import { describe, expect, it } from 'vitest'
import { CodecError, tableEntry } from '../../../Rotorise'

/** The untyped builder of an entry: a stored or hostile item is data. */
const untyped = (entry: { unsafeKey: unknown }) =>
    entry.unsafeKey as unknown as (
        name: string,
        item: object,
        config?: object,
    ) => unknown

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

        it('prints two components that read two names of one object', () => {
            type Review = { id: string; pet: { species: string; id: string } }
            const Reviews = tableEntry<Review>()({
                PK: [{ at: ['pet', 'species'] }, { at: ['pet', 'id'] }],
            })
            expect(
                Reviews.unsafeKey('PK', { pet: { species: 'dog', id: '42' } }),
            ).toBe('SPECIES#dog#ID#42')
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

    it('refuses a position in a path, in the type and where the entry is built', () => {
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
            GSI1PK: 'ownerId#other',
        }
        expect(Transfers.fromEntry(entry as never)).toEqual(item)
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
        expect(_lacks).toThrow(CodecError)
    })

    it('reads a write to a path as a change of each key that reads the attribute above it', () => {
        const write = () =>
            (
                Things.unsafeKeyUpdates as unknown as (
                    changed: object,
                ) => Record<string, unknown>
            )({ 'meta.kind': 'k', label: 'l' })
        // `GSI2PK` reads the whole of `meta`, and the write gives only a part of it
        expect(write).toThrow(CodecError)
    })
})
