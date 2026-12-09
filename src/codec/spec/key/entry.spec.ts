/**
 * A `toEntry` of an entry with a codec returns each refusal of an item as a value, and `unsafeToEntry` throws it.
 *
 * Codecs declared where the schema is.
 *
 * A typical repository file carries a handful of marshaller calls, a cast per read, and a
 * hand-written `getKeys` — every one of them `tableEntry` and a codec each doing half the job.
 *
 *
 * `toEntry` of an entry with a codec refuses an item that the codec refuses.
 *
 * `toEntry` prints the keys from the attributes of the item, and returns the item with the keys.
 * `toItem` of the same entry refuses an item that the codec refuses, so `toEntry` asks the codec too,
 * after the keys: a refusal of a key keeps its own kind and text. The type refuses a name in excess
 * at each depth. An entry with no codec holds no codec to ask, so it checks no value.
 *
 *
 * `toEntry` returns each refusal of an item as a value, and `unsafeToEntry` throws it.
 *
 * A key that cannot print, a name of a key that the entity holds, and a numeral that the marshaller
 * cannot write are failures of the argument, so a caller that holds an item of the declared type
 * reads a `CodecError` and never a throw. The error has the kind of a key: `key` or `separator`. The twin throws the value that `toEntry` returns, so it throws a `CodecError`. The type of
 * the twin is the entry, and the type of `toEntry` is the entry or the error.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { RotoriseError, tableEntry } from '../../../Rotorise'
import {
    decimal,
    discriminatedUnion,
    held,
    item,
    item as itemOf,
    number,
    object,
    optional,
    string,
} from '../../codec'
import { CodecError } from '../../result'
import type { StandardSchemaV1 } from '../../standard'
import {
    checkEncodePaths,
    checkMembersStable,
    checkRoundTrip,
} from '../../testing'

type Pet = {
    /** Every entity in this table carries a literal TAG discriminant. */
    TAG: 'PET'
    userId: string
    salt: string
    balance: string
    status: 'ACTIVE' | 'CLOSED'
    closedAt?: string
}

const Pet = tableEntry<Pet>()(
    { PK: ['userId'], SK: ['TAG', 'salt'] },
    {
        codec: itemOf(
            object({
                TAG: string('PET'),
                userId: string,
                salt: string,
                balance: decimal,
                status: string('ACTIVE', 'CLOSED'),
                closedAt: optional(string),
            }),
        ),
    },
)

const pet: Pet = {
    TAG: 'PET',
    userId: 'u1',
    salt: 's1',
    balance: '10.5',
    status: 'ACTIVE',
}

describe('tableEntry with a codec', () => {
    it('computes the keys and encodes them without them being declared', () => {
        const item = Pet.unsafeToItem(pet)
        // key codecs are derived: a composite key is always a string
        expect(item.PK).toEqual({ S: 'USERID#u1' })
        expect(item.SK).toEqual({ S: 'TAG#PET#SALT#s1' })
        // and the entity's own attributes are encoded by the spec
        expect(item.balance).toEqual({ N: '10.5' })
        expect(item.status).toEqual({ S: 'ACTIVE' })
    })

    it('reads the entity back with no cast, and without the keys', () => {
        const back: Pet = Pet.unsafeFromItem(Pet.unsafeToItem(pet))
        expect(back).toEqual(pet)
        // fromEntry existed to *delete* the keys; fromItem never reads them
        expect(back).not.toHaveProperty('PK')
        expect(back).not.toHaveProperty('SK')
    })

    it('builds an encoded Key, replacing getKeys', () => {
        expect(
            Pet.unsafeKeys(['PK', 'SK'], {
                userId: 'u1',
                TAG: 'PET',
                salt: 's1',
            }),
        ).toEqual({
            PK: { S: 'USERID#u1' },
            SK: { S: 'TAG#PET#SALT#s1' },
        })
    })

    it('still exposes the plain entry API', () => {
        expect(Pet.unsafeToEntry(pet).PK).toBe('USERID#u1')
        expect(Pet.unsafeKey('PK', { userId: 'u9' })).toBe('USERID#u9')
    })

    it('omits the codec methods when no spec is given', () => {
        const plain = tableEntry<Pet>()({ PK: ['userId'], SK: ['salt'] })
        expect(plain).not.toHaveProperty('toItem')
        // @ts-expect-error toItem is not on the type either
        expect(plain.toItem).toBeUndefined()
    })

    /**
     * The shape this argument has always had, unchanged: a bare string is the separator.
     *
     * Adding the codec as a *second positional* would have cost this — every caller passing a
     * separator would have had to pass `undefined` before it — which is why it is a named slot.
     */
    it('keeps the separator working as a bare second argument', () => {
        const dashed = tableEntry<Pet>()(
            { PK: ['userId'], SK: ['salt'] },
            { separator: '-' },
        )
        expect(dashed.unsafeToEntry(pet).PK).toBe('USERID-u1')
    })

    it('takes the separator alongside a codec, and beside one', () => {
        const dashed = tableEntry<Pet>()(
            { PK: ['userId'], SK: ['salt'] },
            { codec: Pet.codec, separator: '-' },
        )
        expect(dashed.unsafeToEntry(pet).PK).toBe('USERID-u1')
        expect(dashed.unsafeToItem(pet).PK).toEqual({ S: 'USERID-u1' })

        const sepOnly = tableEntry<Pet>()(
            { PK: ['userId'], SK: ['salt'] },
            { separator: '-' },
        )
        expect(sepOnly.unsafeToEntry(pet).PK).toBe('USERID-u1')
    })

    /**
     * Why the codec is a named slot and not a second positional union member.
     *
     * A parameter typed `Separator | CodecSpec` gives the two one inference site, and TypeScript
     * then infers a `CodecSpec` from the separator string — so `toItem` and `codec` appear on the
     * type while the implementation never built them, and calling one is a `TypeError` that
     * compiled. Nothing else in the suite notices: every test passes with that signature in place.
     * Two properties are two inference sites, and these are the assertions that say so.
     */
    it('does not invent a codec from the separator', () => {
        const dashed = tableEntry<Pet>()(
            { PK: ['userId'], SK: ['salt'] },
            { separator: '-' },
        )
        expect(dashed).not.toHaveProperty('toItem')
        expect(dashed).not.toHaveProperty('codec')
        // @ts-expect-error a separator is not a codec, so there is nothing to encode an item with
        expect(dashed.toItem).toBeUndefined()
        // @ts-expect-error nor anything to read one with
        expect(dashed.codec).toBeUndefined()

        const sepOnly = tableEntry<Pet>()(
            { PK: ['userId'], SK: ['salt'] },
            { separator: '-' },
        )
        // @ts-expect-error naming the separator is still not giving a codec
        expect(sepOnly.toItem).toBeUndefined()
    })
})

describe('the codec option is a codec that carries the readers of a path', () => {
    const attributes = { petId: string, name: string }

    it('refuses a record of attributes at construction, and names the call that builds a codec', () => {
        expect(() =>
            tableEntry<{ petId: string; name: string }>()(
                { PK: ['petId'] },
                { codec: attributes as never },
            ),
        ).toThrow(RotoriseError)
        expect(() =>
            tableEntry<{ petId: string; name: string }>()(
                { PK: ['petId'] },
                { codec: attributes as never },
            ),
        ).toThrow('item(object({ ... }))')
    })

    it('refuses an object codec at construction, because an object codec writes an attribute and not an item', () => {
        expect(() =>
            tableEntry<{ petId: string; name: string }>()(
                { PK: ['petId'] },
                { codec: object(attributes) as never },
            ),
        ).toThrow('neither an item codec nor a tagged one')
    })

    it('refuses an item codec that carries no reader of a path, because a key component is read by path', () => {
        const built = itemOf(object(attributes))
        const { spec, rest, def, encode, decode } = built
        // a spread keeps each own property, so the copy that drops the symbol slots is built by hand
        const handBuilt = {
            [Object.getOwnPropertySymbols(built).find(
                (symbol) => symbol.description === 'item reading',
            ) as symbol]: true,
            spec,
            rest,
            def,
            encode,
            decode,
            unsafeEncode: built.unsafeEncode,
            unsafeDecode: built.unsafeDecode,
        }
        expect(() =>
            tableEntry<{ petId: string; name: string }>()(
                { PK: ['petId'] },
                { codec: handBuilt as never },
            ),
        ).toThrow('the codec passed here carries no reader of paths')
    })

    it('reads a change of a variant with the readers of the tagged codec, so a variant that carries no slot still walks', () => {
        type Dog = { kind: 'dog'; petId: string; bark: string }
        type Cat = { kind: 'cat'; petId: string; lives: number }
        // the erased form states `variantOf`, which the typed codec does not
        const tagged = itemOf(
            discriminatedUnion('kind', [
                object({ kind: string('dog'), petId: string, bark: string }),
                object({ kind: string('cat'), petId: string, lives: number }),
            ]),
        ) as unknown as {
            readonly variantOf: (
                item: Partial<Dog | Cat>,
            ) => object | CodecError
        }
        // a spread keeps the symbol slots, so the variant that carries no slot is built by deleting the slot
        const bare = <V extends object>(variant: V): V => {
            const copy = { ...variant }
            for (const symbol of Object.getOwnPropertySymbols(copy))
                if (symbol.description === 'read')
                    delete (copy as Record<symbol, unknown>)[symbol]
            return copy
        }
        const wrapped = {
            ...tagged,
            variantOf: (item: Partial<Dog | Cat>) => {
                const variant = tagged.variantOf(item)
                return variant instanceof CodecError ? variant : bare(variant)
            },
        }
        const Pets = tableEntry<Dog | Cat>()(
            { PK: ['petId'] },
            { codec: wrapped as never },
        )
        expect(
            Pets.keyUpdates({ kind: 'dog', bark: 'woof' } as never),
        ).not.toBeInstanceOf(CodecError)
    })
})

describe('the law, over generated pets', () => {
    it('decode ∘ encode = id for the entity attributes', () => {
        // `Pet.codec` is the attribute half; keys are computed by the schema, not generated
        checkRoundTrip(Pet.codec, { count: 300, seed: 20260826 })
    })
    it('and the three encode paths agree', () => {
        checkEncodePaths(Pet.codec, { count: 200, seed: 20260826 })
    })

    it('and a read-modify-write preserves every member, keys included', () => {
        checkMembersStable(
            {
                unsafeEncode: Pet.unsafeToItem,
                unsafeDecode: Pet.unsafeFromItem,
            },
            [Pet.unsafeToItem(pet)],
        )
    })
})

describe('the separator is a slot of the options, and the default is in the type', () => {
    it('an entry whose options name no separator joins with the default, in the value and the type', () => {
        const Pets = tableEntry<{ petId: string }>()(
            { PK: ['petId'] },
            { codec: itemOf(object({ petId: string })) },
        )
        const entry = Pets.unsafeToEntry({ petId: 'p1' } as const)
        expect(entry.PK).toBe('PETID#p1')
        expectTypeOf(entry.PK).toEqualTypeOf<'PETID#p1'>()
    })

    it('the separator that the options name is in the value and the type', () => {
        const Pets = tableEntry<{ petId: string }>()(
            { PK: ['petId'] },
            { separator: '-' },
        )
        const entry = Pets.unsafeToEntry({ petId: 'p1' } as const)
        expect(entry.PK).toBe('PETID-p1')
        expectTypeOf(entry.PK).toEqualTypeOf<'PETID-p1'>()
    })

    it('refuses a bare string separator, which would otherwise join with the default', () => {
        const untyped = tableEntry<{ petId: string }>() as unknown as (
            schema: object,
            options: string,
        ) => unknown
        expect(() => untyped({ PK: ['petId'] }, '-')).toThrow(
            'tableEntry takes the separator in the options',
        )
    })

    it('refuses an empty separator, because the key could not be read back', () => {
        expect(() =>
            tableEntry<{ petId: string }>()(
                { PK: ['petId'] },
                // @ts-expect-error an empty separator joins no segments apart
                { separator: '' },
            ),
        ).toThrow('Separator must not be an empty string')
    })
})

describe('a codec entry decodes to the entity: it declares every attribute, with a type that the entity admits', () => {
    type Owner = { petId: string; name: string; age: number; nick?: string }

    it('refuses a spec that omits an attribute and types another as a string', () => {
        const Owners = tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                // @ts-expect-error age decodes to a string, and the entity holds a number
                codec: itemOf(
                    object({
                        petId: string,
                        age: string,
                    }),
                ),
            },
        )
        // the run time builds the entry, and reads a number as the string that the codec decodes
        const read = Owners.unsafeFromItem({
            petId: { S: 'p1' },
            age: { S: '3' },
        } as never)
        expect(read).toEqual({ petId: 'p1', age: '3' })
    })

    it('refuses an omitted attribute', () => {
        tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                // @ts-expect-error the codec omits name
                codec: itemOf(
                    object({
                        petId: string,
                        age: number,
                        nick: optional(string),
                    }),
                ),
            },
        )
    })

    it('refuses a field that decodes to a type that the entity does not admit', () => {
        tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                // @ts-expect-error age decodes to a string
                codec: itemOf(
                    object({
                        petId: string,
                        name: string,
                        age: string,
                        nick: optional(string),
                    }),
                ),
            },
        )
    })

    it('refuses a name that the entity lacks', () => {
        tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                // @ts-expect-error the entity has no attribute extra
                codec: itemOf(
                    object({
                        petId: string,
                        name: string,
                        age: number,
                        nick: optional(string),
                        extra: string,
                    }),
                ),
            },
        )
    })

    it('refuses a field that the codec reads as optional where the entity requires it', () => {
        tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                // @ts-expect-error name is optional in the codec and required in the entity
                codec: itemOf(
                    object({
                        petId: string,
                        name: optional(string),
                        age: number,
                        nick: optional(string),
                    }),
                ),
            },
        )
    })

    it('accepts a complete spec', () => {
        const Owners = tableEntry<Owner>()(
            { PK: ['petId'] },
            {
                codec: itemOf(
                    object({
                        petId: string,
                        name: string,
                        age: number,
                        nick: optional(string),
                    }),
                ),
            },
        )
        expect(
            Owners.unsafeToItem({ petId: 'p1', name: 'Rex', age: 3 }),
        ).toEqual(expect.objectContaining({ petId: { S: 'p1' } }))
    })

    it('accepts a codec that is narrower than the entity, and refuses an encode outside it as a value', () => {
        type Role = { id: string; role: 'admin' | 'user' }
        const Roles = tableEntry<Role>()(
            { PK: ['id'] },
            {
                codec: itemOf(object({ id: string, role: string('admin') })),
            },
        )
        expect(Roles.toItem({ id: 'a', role: 'admin' })).not.toBeInstanceOf(
            Error,
        )
        expect(Roles.toItem({ id: 'a', role: 'user' })).toBeInstanceOf(
            CodecError,
        )
    })

    it('reads the decoded type of a held field', () => {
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
        const at = held(string, dateSchema, {
            encode: (day: Date) => day.toISOString(),
            decode: (text: string) => new Date(text),
        })
        tableEntry<{ petId: string; at: Date }>()(
            { PK: ['petId'] },
            { codec: itemOf(object({ petId: string, at })) },
        )
        tableEntry<{ petId: string; at: string }>()(
            { PK: ['petId'] },
            // @ts-expect-error the held field decodes to a Date, and the entity holds a string
            { codec: itemOf(object({ petId: string, at })) },
        )
    })
})

describe('`toEntry` of an entry with a codec refuses an item that the codec refuses', () => {
    type Pet = {
        petId: string
        note: string
        owner: { name: string; nick: string }
    }

    const spec = {
        petId: string,
        note: string,
        owner: object({ name: string, nick: string }),
    }

    const Coded = tableEntry<Pet>()(
        { PK: ['petId'], GSI1PK: [{ at: ['owner', 'name'] }] },
        { codec: item(object(spec)) },
    )

    const Plain = tableEntry<Pet>()({
        PK: ['petId'],
        GSI1PK: [{ at: ['owner', 'name'] }],
    })

    const pet: Pet = { petId: 'p', note: 'n', owner: { name: 'b', nick: 'k' } }

    /** The item with a name in excess below the owner. */
    const ghosted = { ...pet, owner: { name: 'b', nick: 'k', ghost: 'g' } }

    type Dog = { kind: 'dog'; petId: string; bark: string }

    type Cat = { kind: 'cat'; petId: string; lives: number }

    const Animals = tableEntry<Dog | Cat>()(
        { PK: ['petId'] },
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
                        lives: number,
                    }),
                ]),
            ),
        },
    )

    /** An item that the type refuses, as a caller with no type check writes it. */
    const through = (given: Record<string, unknown>) => given as never

    const refusalOf = (given: unknown): CodecError => {
        expect(given).toBeInstanceOf(CodecError)
        return given as CodecError
    }

    describe('toEntry of an entry with a codec refuses an item that the codec refuses', () => {
        it('refuses an object with a name that the codec does not declare', () => {
            const refusal = refusalOf(Coded.toEntry(through(ghosted)))
            expect(refusal.kind).toBe('refused')
            expect(refusal.reason).toBe(
                "'ghost' is not an attribute this codec declares",
            )
        })

        it('refuses an object that lacks a required name', () => {
            const refusal = refusalOf(
                Coded.toEntry(through({ ...pet, owner: { name: 'b' } })),
            )
            expect(refusal.reason).toBe("'nick' is required and was not given")
        })

        it('refuses a name in excess at the top level', () => {
            refusalOf(Coded.toEntry(through({ ...pet, ghost: 1 })))
        })

        it('refuses a value of another type at a name that no key reads', () => {
            refusalOf(Coded.toEntry(through({ ...pet, note: 5 })))
        })

        it('keeps the kind and the text of a refusal of a key, where the codec refuses the item too', () => {
            const refusal = refusalOf(
                Coded.toEntry(through({ ...pet, petId: '', note: 5 })),
            )
            expect(refusal.kind).toBe('key')
        })

        it('throws the same refusal from the twin that throws', () => {
            expect(() => Coded.unsafeToEntry(through(ghosted))).toThrow(
                "'ghost' is not an attribute this codec declares",
            )
        })

        it('builds the entry of an item that the codec admits, with the keys', () => {
            expect(Coded.unsafeToEntry(pet)).toEqual({
                ...pet,
                PK: 'PETID#p',
                GSI1PK: 'NAME#b',
            })
        })
    })

    describe('toEntry of an entry with a tagged codec reads the variant that the item chooses', () => {
        it('refuses an item that the chosen variant refuses', () => {
            refusalOf(
                Animals.toEntry(
                    through({ kind: 'cat', petId: 'p', bark: 'x' }),
                ),
            )
        })

        it('builds the entry of an item that the chosen variant admits', () => {
            expect(
                Animals.unsafeToEntry({ kind: 'dog', petId: 'p', bark: 'x' }),
            ).toEqual({ kind: 'dog', petId: 'p', bark: 'x', PK: 'PETID#p' })
        })
    })

    describe('toEntry of an entry with no codec checks no value of the item', () => {
        it('builds the entry of an item that no codec reads, because there is no codec to ask', () => {
            expect(Plain.unsafeToEntry(through(ghosted))).toMatchObject({
                PK: 'PETID#p',
                GSI1PK: 'NAME#b',
            })
        })
    })

    describe('the type of the item of toEntry of an entry with no codec refuses a name in excess at each depth', () => {
        it('refuses a name in excess below an object, in a fresh literal and in a variable, and at the top level', () => {
            const extra = {
                petId: 'p',
                note: 'n',
                owner: { name: 'b', nick: 'k', ghost: 'g' },
            }
            const refused = () => {
                Plain.toEntry({
                    ...pet,
                    // @ts-expect-error the owner holds no name ghost
                    owner: { name: 'b', nick: 'k', ghost: 'g' },
                })
                // @ts-expect-error the same name, read from a variable
                Plain.toEntry(extra)
                // @ts-expect-error the item holds no name ghost
                Plain.toEntry({ ...pet, ghost: 1 })
                // @ts-expect-error the twin that throws reads the same type
                Plain.unsafeToEntry(extra)
            }
            void refused
        })
    })
})

describe('`toEntry` returns each refusal of an item as a value, and `unsafeToEntry` throws it', () => {
    type Pet = { petId: string; nick: string }

    const Pets = tableEntry<Pet>()({ PK: ['petId'], SK: 'nick' })

    const Coded = tableEntry<Pet>()(
        { PK: ['petId'], SK: 'nick' },
        { codec: itemOf(object({ petId: string, nick: string })) },
    )

    const Weights = tableEntry<{ id: string; weight: string }>()(
        { PK: ['id'], SK: 'weight' },
        { codec: itemOf(object({ id: string, weight: decimal })) },
    )

    const rex: Pet = { petId: 'p1', nick: 'rex' }

    describe('toEntry returns the refusal of an item as a value', () => {
        it('returns the refusal of an empty key, with and without a codec, and names the attribute', () => {
            const check = (refused: unknown) => {
                expect(refused).toBeInstanceOf(CodecError)
                if (refused instanceof CodecError)
                    expect(refused.kind).toBe('key')
                if (refused instanceof CodecError)
                    expect([
                        'key',
                        'separator',
                        'decided',
                        'rewrite',
                    ]).toContain(refused.kind)
                if (refused instanceof CodecError)
                    expect(refused.message).toContain(
                        "the attribute 'nick' is empty",
                    )
            }
            check(Pets.toEntry({ ...rex, nick: '' }))
            check(Coded.toEntry({ ...rex, nick: '' }))
        })

        it('returns the refusal of a separator in a key part with the kind separator', () => {
            const refused = Pets.toEntry({ ...rex, petId: 'a#b' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.kind).toBe('separator')
        })

        it('returns the refusal of an entity that holds the name of a key', () => {
            const refused = Pets.toEntry({ ...rex, PK: 'stale' } as never)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /^'PK' is a key of the schema, and the entity holds an attribute of that name/,
                )
        })

        it('returns the refusal of a numeral that the marshaller cannot write, and points to toItem', () => {
            const refused = Weights.toEntry({
                id: 'w1',
                weight: '12345678901234567890.123',
            })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toContain('Read the key from toItem')
        })

        it('never throws for an item of the declared type', () => {
            for (const given of [
                rex,
                { ...rex, nick: '' },
                { ...rex, petId: '' },
                { ...rex, petId: '#', nick: '#' },
            ])
                expect(() => Pets.toEntry(given)).not.toThrow()
        })

        it('gives the entry where the item has no refusal', () => {
            expect(Pets.toEntry(rex)).toEqual({
                petId: 'p1',
                nick: 'rex',
                PK: 'PETID#p1',
                SK: 'rex',
            })
        })
    })

    describe('unsafeToEntry throws what toEntry returns', () => {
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
                { ...rex, PK: 'stale' } as never,
            ]) {
                const returned = Pets.toEntry(given)
                const thrown = thrownBy(() => Pets.unsafeToEntry(given))
                expect(returned).toBeInstanceOf(CodecError)
                expect(thrown).toBeInstanceOf(CodecError)
                if (
                    returned instanceof CodecError &&
                    thrown instanceof CodecError
                ) {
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
        })

        it('gives the entry where toEntry gives the entry', () => {
            expect(Pets.unsafeToEntry(rex)).toEqual(Pets.toEntry(rex))
        })

        it('has the type of the entry, and toEntry has the entry or the error', () => {
            const entry = Pets.unsafeToEntry(rex)
            expectTypeOf(entry.PK).toEqualTypeOf<`PETID#${string}`>()
            expectTypeOf(entry.SK).toEqualTypeOf<string>()
            expectTypeOf(Pets.toEntry(rex)).toEqualTypeOf<
                typeof entry | CodecError
            >()
        })
    })
})
