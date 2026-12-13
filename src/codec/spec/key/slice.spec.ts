/**
 * A slice of a table item is a set of variants of its tagged codec. The item holds one variant of
 * the set, and the update does not know which. A variant of the slice reads the decided values with
 * the tag at its literal, so the change names no tag. The key update of the slice is the update that
 * every variant gives, and a refusal where two variants disagree.
 */
import { describe, expect, it } from 'vitest'
import { RotoriseError, tableItem } from '../../../Rotorise'
import {
    discriminatedUnion,
    item,
    number,
    object,
    optional,
    string,
} from '../../codec'
import { CodecError } from '../../result'

type Dog = { petId: string; kind: 'DOG'; ownerId: string; age: number }
type Cat = { petId: string; kind: 'CAT'; lives: number; age: number }
type Fish = { petId: string; kind: 'FISH'; lives: number; age: number }
type Pet = Dog | Cat | Fish

const codec = item(
    discriminatedUnion('kind', [
        object({
            petId: string,
            kind: string('DOG'),
            ownerId: string,
            age: number,
        }),
        object({
            petId: string,
            kind: string('CAT'),
            lives: number,
            age: number,
        }),
        object({
            petId: string,
            kind: string('FISH'),
            lives: number,
            age: number,
        }),
    ]),
)

const Pets = tableItem<Pet>()(
    {
        PK: ['petId'],
        SK: {
            discriminator: 'kind',
            spec: { DOG: ['ownerId'], CAT: ['lives'], FISH: ['lives'] },
        },
        GSI1PK: ['age'],
    },
    { codec },
)

/** Every variant builds `SK` from `age` and `petId`, in another order for `DOG`. */
const Ordered = tableItem<Pet>()(
    {
        PK: ['petId'],
        SK: {
            discriminator: 'kind',
            spec: {
                DOG: ['age', 'petId'],
                CAT: ['petId', 'age'],
                FISH: ['petId', 'age'],
            },
        },
    },
    { codec },
)

const fields = {
    DOG: ['ownerId', 'age'],
    CAT: ['lives', 'age'],
    FISH: ['lives', 'age'],
} as const
type Literal = keyof typeof fields

const valueOf = (name: string, seed: number): string | number =>
    name === 'ownerId' ? `o${seed}` : seed

const nonEmptySubsets = <T>(xs: readonly T[]): T[][] =>
    xs
        .reduce<T[][]>((acc, x) => acc.concat(acc.map((s) => [...s, x])), [[]])
        .filter((s) => s.length > 0)

const keyOf = (
    table: typeof Pets,
    name: 'SK' | 'GSI1PK',
    entity: Record<string, unknown>,
) => {
    const built = (table.keys as (n: readonly string[], e: unknown) => unknown)(
        [name],
        entity,
    )
    return built instanceof CodecError
        ? undefined
        : (built as Record<string, unknown>)[name]
}

describe('a slice of a table item', () => {
    it('gives the key update that every variant of the slice gives, with no tag in the change', () => {
        expect(
            Pets.slice(object({ kind: string('CAT', 'FISH') })).keyUpdates({
                lives: 3,
            }),
        ).toEqual({
            set: { SK: { S: 'LIVES#3' } },
            remove: [],
        })
        expect(
            Pets.slice(object({ kind: string('DOG') })).keyUpdates({
                ownerId: 'o2',
            }),
        ).toEqual({
            set: { SK: { S: 'OWNERID#o2' } },
            remove: [],
        })
        expect(
            Pets.slice(
                object({ kind: string('CAT', 'FISH') }),
            ).unsafeKeyUpdates({ lives: 3 }),
        ).toEqual({ set: { SK: { S: 'LIVES#3' } }, remove: [] })
        // the whole table does not know the variant, so it asks for the tag
        const whole = Pets.keyUpdates({ lives: 3 } as never)
        expect(whole).toBeInstanceOf(CodecError)
    })

    it('gives the keys of each item of the slice with the change applied, where the slice gives a patch', () => {
        let patches = 0
        let wide = 0
        for (const slice of nonEmptySubsets<Literal>(['DOG', 'CAT', 'FISH'])) {
            const shared = ['ownerId', 'lives', 'age'].filter((name) =>
                slice.every((v) =>
                    (fields[v] as readonly string[]).includes(name),
                ),
            )
            for (const names of nonEmptySubsets(shared)) {
                const change = Object.fromEntries(
                    names.map((name) => [name, valueOf(name, 7)]),
                )
                const update = (
                    Pets.slice as (pattern: unknown) => {
                        keyUpdates: (c: unknown) => unknown
                    }
                )(object({ kind: string(...slice) })).keyUpdates(change)
                if (update instanceof CodecError) continue
                patches++
                if (slice.length > 1) wide++
                const patch = update as {
                    set: Record<string, unknown>
                    remove: readonly string[]
                }
                for (const v of slice) {
                    for (const seed of [1, 2]) {
                        const x: Record<string, unknown> = {
                            petId: 'p1',
                            kind: v,
                        }
                        for (const f of fields[v]) x[f] = valueOf(f, seed)
                        const y = { ...x, ...change }
                        for (const name of ['SK', 'GSI1PK'] as const) {
                            const expected = Object.hasOwn(patch.set, name)
                                ? patch.set[name]
                                : patch.remove.includes(name)
                                  ? undefined
                                  : keyOf(Pets, name, x)
                            expect(keyOf(Pets, name, y)).toEqual(expected)
                        }
                    }
                }
            }
        }
        // the law holds over slices of more than one variant, not only over one variant
        expect(patches).toBeGreaterThan(0)
        expect(wide).toBeGreaterThan(0)
    })

    it('refuses a change where two variants of the slice give different key updates', () => {
        const fewer = Pets.slice(
            object({ kind: string('DOG', 'CAT') }),
        ).keyUpdates({ age: 4 })
        expect(fewer).toEqual({ set: { GSI1PK: { S: 'AGE#4' } }, remove: [] })
        const order = Ordered.slice(
            object({ kind: string('DOG', 'CAT') }),
        ).keyUpdates({
            age: 4,
            petId: 'p',
        })
        expect(order).toBeInstanceOf(CodecError)
        expect((order as CodecError).kind).toBe('slice')
        expect((order as CodecError).message).toContain(
            "the variants 'DOG' and 'CAT' of the slice give different key updates",
        )
        // the variants that agree give the update
        expect(
            Ordered.slice(object({ kind: string('CAT', 'FISH') })).keyUpdates({
                age: 4,
                petId: 'p',
            }),
        ).toEqual({
            set: { PK: { S: 'PETID#p' }, SK: { S: 'PETID#p#AGE#4' } },
            remove: [],
        })
    })

    it('refuses a change where one variant touches a key that another variant leaves alone', () => {
        const Split = tableItem<Pet>()(
            {
                PK: ['petId'],
                SK: {
                    discriminator: 'kind',
                    spec: { DOG: ['age'], CAT: ['lives'], FISH: ['lives'] },
                },
            },
            { codec },
        )
        // the variants of a slice follow the order of the codec, so the mirror puts the
        // variant that writes fewer keys first
        const Mirror = tableItem<Pet>()(
            {
                PK: ['petId'],
                SK: {
                    discriminator: 'kind',
                    spec: { DOG: ['ownerId'], CAT: ['age'], FISH: ['age'] },
                },
            },
            { codec },
        )
        for (const table of [Split, Mirror]) {
            const refused = table
                .slice(object({ kind: string('DOG', 'CAT') }))
                .keyUpdates({ age: 4 })
            expect(refused).toBeInstanceOf(CodecError)
            expect((refused as CodecError).kind).toBe('slice')
        }
        // a sparse key: DOG removes the key, CAT leaves it alone
        type Named =
            | { petId: string; kind: 'DOG'; nick?: string }
            | { petId: string; kind: 'CAT'; nick?: string }
        const Sparse = tableItem<Named>()(
            {
                PK: ['petId'],
                GSI2PK: {
                    discriminator: 'kind',
                    spec: { DOG: 'nick', CAT: null },
                },
            },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            petId: string,
                            kind: string('DOG'),
                            nick: optional(string),
                        }),
                        object({
                            petId: string,
                            kind: string('CAT'),
                            nick: optional(string),
                        }),
                    ]),
                ),
            },
        )
        const removal = { nick: undefined } as never
        expect(
            Sparse.slice(object({ kind: string('DOG') })).keyUpdates(removal),
        ).toEqual({
            set: {},
            remove: ['GSI2PK'],
        })
        expect(
            Sparse.slice(object({ kind: string('CAT') })).keyUpdates(removal),
        ).toEqual({
            set: {},
            remove: [],
        })
        const removed = Sparse.slice(
            object({ kind: string('DOG', 'CAT') }),
        ).keyUpdates(removal)
        expect(removed).toBeInstanceOf(CodecError)
        expect((removed as CodecError).kind).toBe('slice')
    })

    it('keeps a variant that lacks an optional name of the pattern, as extract keeps it', () => {
        type Named =
            | { petId: string; kind: 'DOG'; nick?: string }
            | { petId: string; kind: 'CAT'; nick?: string }
        const Sparse = tableItem<Named>()(
            {
                PK: ['petId'],
                GSI2PK: {
                    discriminator: 'kind',
                    spec: { DOG: 'nick', CAT: null },
                },
            },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            petId: string,
                            kind: string('DOG'),
                            nick: optional(string),
                        }),
                        object({
                            petId: string,
                            kind: string('CAT'),
                            nick: optional(string),
                        }),
                    ]),
                ),
            },
        )
        // the pattern holds a DOG with no nick, so the slice keeps DOG, and a removal of nick removes the key
        const dogs = Sparse.slice(
            object({ kind: string('DOG'), nick: optional(string) }),
        )
        expect(dogs.keyUpdates({ nick: undefined } as never)).toEqual({
            set: {},
            remove: ['GSI2PK'],
        })
        expect(dogs.preconditions).toEqual([
            { segments: ['kind'], in: [{ S: 'DOG' }] },
        ])
        // a DOG with no nick lies outside a pattern that requires nick, so no slice holds every DOG
        expect(() =>
            // @ts-expect-error a DOG with no nick lies outside the pattern, so the pattern keeps no variant whole
            Sparse.slice(object({ kind: string('DOG'), nick: string })),
        ).toThrow(RotoriseError)
    })

    it('keeps a variant that has no name that the pattern holds as optional, as extract keeps it', () => {
        type Barking =
            | { petId: string; kind: 'DOG'; nick?: string; bark: string }
            | { petId: string; kind: 'CAT'; lives: string }
        const Loud = tableItem<Barking>()(
            {
                PK: ['petId'],
                SK: {
                    discriminator: 'kind',
                    spec: { DOG: ['bark'], CAT: ['lives'] },
                },
            },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            petId: string,
                            kind: string('DOG'),
                            nick: optional(string),
                            bark: string,
                        }),
                        object({
                            petId: string,
                            kind: string('CAT'),
                            lives: string,
                        }),
                    ]),
                ),
            },
        )
        // a CAT holds no nick, so each CAT lies inside the pattern, and the slice keeps both variants
        const both = Loud.slice(object({ nick: optional(string) }))
        expect(both.preconditions).toEqual([])
        // @ts-expect-error a CAT holds no bark, so the slice of both variants refuses the name
        const refused = both.keyUpdates({ bark: 'b' })
        expect(refused).toBeInstanceOf(CodecError)
    })

    it('gives the refusal of its variants where every variant refuses alike', () => {
        const change = { lives: 'three' } as never
        const alone = Pets.slice(object({ kind: string('CAT') })).keyUpdates(
            change,
        )
        const both = Pets.slice(
            object({ kind: string('CAT', 'FISH') }),
        ).keyUpdates(change)
        expect(alone).toBeInstanceOf(CodecError)
        expect(both).toEqual(alone)
        expect((both as CodecError).message).not.toContain(
            'different key updates',
        )
    })

    it('names the refusal of a variant, where another variant of the slice gives a patch', () => {
        // a DOG holds `ownerId` and rebuilds `SK`, and a CAT holds no `ownerId`: the variants disagree
        const alone = Pets.slice(object({ kind: string('CAT') })).keyUpdates({
            ownerId: 'o',
        } as never)
        const both = Pets.slice(
            object({ kind: string('DOG', 'CAT') }),
        ).keyUpdates({ ownerId: 'o' } as never)
        expect(alone).toBeInstanceOf(CodecError)
        expect(both).toBeInstanceOf(CodecError)
        expect((both as CodecError).kind).toBe('slice')
        expect((both as CodecError).message).toContain(
            "the variant 'CAT' of the slice refuses this change",
        )
        expect((both as CodecError).message).toContain(
            (alone as CodecError).message,
        )
    })

    it('refuses a name that a variant of the slice does not hold', () => {
        const refused = Pets.slice(object({ kind: string('CAT') })).keyUpdates({
            ownerId: 'o',
        } as never)
        expect(refused).toBeInstanceOf(CodecError)
        expect((refused as CodecError).message).toContain("'ownerId'")
    })

    it('refuses a write of the tag outside the slice as a decided value', () => {
        const refused = Pets.slice(
            object({ kind: string('CAT', 'FISH') }),
        ).keyUpdates({
            kind: 'DOG',
        } as never)
        expect(refused).toBeInstanceOf(CodecError)
        expect((refused as CodecError).kind).toBe('decided')
        expect((refused as CodecError).message).toBe(
            "'kind' is decided by the slice as one of 'CAT', 'FISH', and this change writes another value.",
        )
        // a slice of one variant takes its own literal
        expect(
            Pets.slice(object({ kind: string('CAT') })).keyUpdates({
                kind: 'CAT',
                lives: 2,
            }),
        ).toEqual({
            set: { SK: { S: 'LIVES#2' } },
            remove: [],
        })
    })

    it('states the guard of the slice: the patch holds only for an item of a variant of the slice', () => {
        expect(
            Pets.slice(object({ kind: string('CAT', 'FISH') })).preconditions,
        ).toEqual([{ segments: ['kind'], in: [{ S: 'CAT' }, { S: 'FISH' }] }])
        // a slice by a name holds the variants that hold the name, and the guard reads their tags
        expect(Pets.slice(object({ lives: number })).preconditions).toEqual([
            { segments: ['kind'], in: [{ S: 'CAT' }, { S: 'FISH' }] },
        ])
    })

    it('is the table over extract: a pattern selects whole variants, by the tag or by a name', () => {
        // `lives` is a name of CAT and FISH, so the pattern keeps both
        expect(
            Pets.slice(object({ lives: number })).keyUpdates({ lives: 3 }),
        ).toEqual({
            set: { SK: { S: 'LIVES#3' } },
            remove: [],
        })
        const slice = Pets.slice as (pattern: unknown) => unknown
        expect(() => slice(object({ kind: string('BIRD') }))).toThrow(
            RotoriseError,
        )
        expect(() => slice(object({ kind: string('BIRD') }))).toThrow(
            /^a slice keeps whole variants of the codec/,
        )
        // a pattern that narrows an attribute keeps part of a variant, and a slice keeps whole variants
        expect(() =>
            slice(object({ kind: string('CAT'), lives: number(3) })),
        ).toThrow(/^a slice keeps whole variants of the codec/)
        const Flat = tableItem<{ petId: string; age: number }>()(
            { PK: ['petId'], SK: ['age'] },
            { codec: item(object({ petId: string, age: number })) },
        )
        const flat = (
            Flat as unknown as { slice: (pattern: unknown) => unknown }
        ).slice
        expect(() => flat(object({ age: number }))).toThrow(
            new RotoriseError(
                'a slice is a set of variants, so the codec of the slice is a tagged codec. This codec has no tag',
            ),
        )
    })

    it('decides the tag only through a slice: a second argument to keyUpdates decides nothing', () => {
        const update = Pets.keyUpdates as (c: unknown, d: unknown) => unknown
        const refused = update({ lives: 3 }, { kind: 'CAT' })
        expect(refused).toBeInstanceOf(CodecError)
        expect((refused as CodecError).kind).toBe('rewrite')
    })

    it('types a change as each variant of the slice types it', () => {
        expect(() =>
            // @ts-expect-error no CAT holds only the lives 3, so the pattern keeps no variant whole
            Pets.slice(object({ kind: string('CAT'), lives: number(3) })),
        ).toThrow(RotoriseError)
        expect(() => {
            // @ts-expect-error 'ownerId' is no attribute of CAT
            Pets.slice(object({ kind: string('DOG', 'CAT') })).keyUpdates({
                ownerId: 'o',
            })
            // @ts-expect-error the pattern keeps no variant
            Pets.slice(object({ kind: string('BIRD') }))
        }).toThrow(RotoriseError)
        const Flat = tableItem<{ petId: string; age: number }>()(
            { PK: ['petId'], SK: ['age'] },
            { codec: item(object({ petId: string, age: number })) },
        )
        // @ts-expect-error a codec with no tag has no slice
        void Flat.slice
    })
})

describe('the guard of a slice', () => {
    it('excludes a dropped variant that stores the value of the pattern, by the tag of the kept variants', () => {
        // a `B` holds any `x`, so an item of `B` with `x: 'a'` meets `x IN ['a']`, and the slice drops `B`
        type A = { id: string; kind: 'A'; x: 'a'; y: string }
        type B = { id: string; kind: 'B'; x: string; y: string }
        const Overlap = tableItem<A | B>()(
            {
                PK: ['id'],
                SK: { discriminator: 'kind', spec: { A: ['y'], B: ['id'] } },
            },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            id: string,
                            kind: string('A'),
                            x: string('a'),
                            y: string,
                        }),
                        object({
                            id: string,
                            kind: string('B'),
                            x: string,
                            y: string,
                        }),
                    ]),
                ),
            },
        )
        // no part of a `B` fits whole, so the type of `extract` and the run time both drop `B`
        expect(Overlap.slice(object({ x: string('a') })).preconditions).toEqual(
            [{ segments: ['kind'], in: [{ S: 'A' }] }],
        )
    })
})
