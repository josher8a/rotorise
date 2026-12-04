/**
 * The row is the key part joined over the row without its key names, and the keys of an entry follow the model of a derived key.
 *
 * The row is the key part joined over the row without its key names, and a key is the segments that
 * the parts print.
 *
 * A key that builds no value is no attribute of the row, also where the entity holds `undefined` at
 * the name of the key. Every route that holds a row gives that key no value. The refusal of a key that
 * cannot print is the refusal of the first rule that fails in the model order: an absent part first,
 * then a separator in a part that is printed.
 *
 *
 * The keys of an entry follow the model of a derived key.
 *
 * The codec writes no key name, the components that the codec decides are no vertex of a key, a
 * default stands for an undefined value only, and each key value has one owner of its rule.
 *
 *
 * The boundary of a derived key.
 *
 * A key is the segments of its components, joined by the separator. A component prints one or two
 * segments: a name and a value, a tag and a value, or a value alone, where a transform gives an
 * object with no tag. `enforceBoundary` appends one empty segment, so a trailing separator, where
 * the print stops before the last component. A prefix match on a partial key then selects the items
 * that agree on the components, and no item whose component only begins with the same characters.
 *
 *
 * A read never reads a derived key, and a key build refuses a segment that holds the separator.
 *
 * A key is the join of its segments. Two lists of segments give one key where a segment holds the
 * separator, so a key with such a segment reads back as another list. The build refuses the segment
 * and names the component, so that two items never share one key. The key adds no information to the
 * attributes, so a row with a correct key, a stale key or no key decodes to one item.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import {
    CodecError,
    failed,
    RotoriseError,
    tableEntry,
} from '../../../Rotorise'
import {
    item,
    item as itemOf,
    legacy,
    number,
    object,
    optional,
    string,
    union,
} from '../../codec'
import { keyValueOf } from '../../nativeWrite'

/** The entry, without the types that a cast would otherwise ask for. */
const loose = (schema: unknown, options?: unknown) =>
    (tableEntry as unknown as () => (...a: unknown[]) => any)()(schema, options)

type Row = { a: string; b: string }

type User = { orgId: string; id: string; role: string; email: string }

const Users = tableEntry<User>()(
    { PK: ['orgId', 'id'], SK: ['role'], GSI1PK: ['role'], GSI1SK: ['email'] },
    {
        codec: itemOf(
            object({ orgId: string, id: string, role: string, email: string }),
        ),
    },
)

const user: User = { orgId: 'acme', id: '1', role: 'admin', email: 'a@b.c' }

/** The untyped read of an entry: a stored row is data that another writer wrote. */
const read = Users.fromEntry as (entry: object) => unknown

describe('a key that builds no value', () => {
    type Pet = { petId: string; status: 'ADOPTED' | 'AVAILABLE' }
    // an open entry: the rest of the codec admits a name that no field declares, a key name included
    const Pets = tableEntry<Pet>()(
        {
            PK: ['petId'],
            GSI1PK: {
                discriminator: 'status',
                spec: { ADOPTED: null, AVAILABLE: ['petId'] },
            },
        } as never,
        {
            codec: item(
                object(
                    { petId: string, status: string('ADOPTED', 'AVAILABLE') },
                    [string, optional(string)],
                ) as never,
            ) as never,
        } as never,
    ) as unknown as {
        unsafeToItem: (item: object) => Record<string, unknown>
        toItem: (item: object) => unknown
        toEntry: (item: object) => Record<string, unknown> | CodecError
        unsafeToEntry: (item: object) => Record<string, unknown>
        unsafeKeyUpdates: (changed: object) => {
            set: Record<string, unknown>
            remove: string[]
        }
        fromItem: (row: object) => unknown
    }
    const stale = { petId: 'p1', status: 'ADOPTED', GSI1PK: 'stale' }
    const clean = { petId: 'p1', status: 'ADOPTED' }

    it('is no attribute of the row that toItem writes', () => {
        expect(Pets.unsafeToItem(clean)).not.toHaveProperty('GSI1PK')
        expect(Pets.unsafeToItem(clean)).toHaveProperty('PK', { S: 'PETID#p1' })
    })

    it('is no attribute of the entry that toEntry writes', () => {
        expect(Pets.unsafeToEntry(clean)).not.toHaveProperty('GSI1PK')
        expect(Pets.unsafeToEntry(clean)).toHaveProperty('PK', 'PETID#p1')
    })

    it('is removed and not set by keyUpdates, which builds its own keys', () => {
        const { set, remove } = Pets.unsafeKeyUpdates(stale)
        expect(remove).toEqual(['GSI1PK'])
        expect(set).not.toHaveProperty('GSI1PK')
    })

    it('drops the key attributes of the row before the read, so the entity reads back without them', () => {
        expect(Pets.fromItem(Pets.unsafeToItem(clean))).toEqual(clean)
    })

    it('is refused, as a value, by toItem where the write of the codec holds the name of the key', () => {
        const refused = Pets.toItem(stale)
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError)
            expect(refused.message).toMatch(
                /^'GSI1PK' is a key of the schema, and the write of the codec holds an attribute of that name/,
            )
    })

    it('is refused by toEntry for the same entity', () => {
        {
            const refused = Pets.toEntry(stale)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
        {
            const refused = Pets.toEntry(stale)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /^'GSI1PK' is a key of the schema, and the entity holds an attribute of that name/,
                )
        }
    })
})

describe('a key that cannot print', () => {
    type Pet = { petId: string; species: string }
    const Pets = tableEntry<Pet>()({
        PK: ['petId'],
        GSI1SK: ['species', 'petId'],
    })
    const kindOf = (run: () => unknown) => {
        try {
            run()
        } catch (thrown) {
            if (thrown instanceof CodecError || thrown instanceof RotoriseError)
                return thrown.kind
            return expect.unreachable()
        }
        return expect.unreachable()
    }

    it('refuses an absent part before it tests the separator of a part that precedes it', () => {
        // species holds the separator and petId is absent: the print stops at the absent part
        const run = () =>
            Pets.unsafeKey('GSI1SK', { species: 'CAT#1' } as never)
        expect(kindOf(run)).toBe('key')
        expect(run).toThrow(/Attribute petId not found/)
    })

    it('refuses the separator of a part that is printed, once the print has stopped at the absent part', () => {
        expect(
            kindOf(() =>
                Pets.unsafeKey('GSI1SK', { species: 'CAT#1' } as never, {
                    allowPartial: true,
                }),
            ),
        ).toBe('separator')
    })

    it('refuses the separator of a complete key', () => {
        expect(
            kindOf(() =>
                Pets.unsafeKey('GSI1SK', { species: 'CAT#1', petId: 'p1' }),
            ),
        ).toBe('separator')
    })
})

describe('a step that cannot rebuild a key names the key', () => {
    type Pet = { petId: string; species: string; name: string }
    const Pets = tableEntry<Pet>()({
        PK: ['petId'],
        GSI1SK: ['species', 'name'],
    })

    it('puts the key first and keeps the kind of the refusal that the builder gave', () => {
        const refused = (Pets.keyUpdates as (changed: object) => unknown)({
            species: 'CAT#1',
            name: 'Rex',
        })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError) {
            expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                refused.kind,
            )
            expect(refused.message).toMatch(
                /^'GSI1SK' cannot be rebuilt from this change: buildCompositeKey: the print of species holds the separator/,
            )
            expect(refused.kind).toBe('separator')
        }
    })
})

describe('a discriminator that holds null', () => {
    type Pet = { petId: string; status: string | null }
    const Pets = tableEntry<Pet>()({
        PK: ['petId'],
        GSI1PK: {
            discriminator: 'status',
            spec: { null: ['petId'], A: ['petId'] },
        },
    } as never) as unknown as {
        key: (name: string, item: object) => unknown
        unsafeKey: (name: string, item: object) => unknown
    }

    it('selects no arm, as an absent discriminator selects none', () => {
        const run = () =>
            Pets.unsafeKey('GSI1PK', { petId: 'p1', status: null })
        expect(run).toThrow(CodecError)
        expect(run).toThrow(/Discriminator status not found in the attributes/)
    })
})

describe('a key named __proto__', () => {
    const Pets = tableEntry<{ petId: string }>()(
        { PK: ['petId'], ['__proto__']: ['petId'] } as never,
        { codec: item(object({ petId: string })) } as never,
    ) as unknown as {
        toEntry: (item: object) => Record<string, unknown> | CodecError
        unsafeToEntry: (item: object) => Record<string, unknown>
        unsafeToItem: (item: object) => Record<string, unknown>
    }

    it('is an own attribute of the entry and of the row', () => {
        expect(
            Object.hasOwn(Pets.unsafeToEntry({ petId: 'p1' }), '__proto__'),
        ).toBe(true)
        expect(
            Object.hasOwn(Pets.unsafeToItem({ petId: 'p1' }), '__proto__'),
        ).toBe(true)
    })
})

describe('an entity that holds the name of a key', () => {
    type Pet = { petId: string; status: string }
    const keys = {
        PK: ['petId'],
        GSI1PK: {
            discriminator: 'status',
            spec: { ADOPTED: null, AVAILABLE: ['petId'] },
        },
    } as never
    const closed = tableEntry<Pet>()(keys, {
        codec: item(object({ petId: string, status: string })),
    } as never) as unknown as {
        toItem: (item: object) => unknown
        toEntry: (item: object) => Record<string, unknown> | CodecError
        unsafeToEntry: (item: object) => Record<string, unknown>
    }
    const bare = tableEntry<Pet>()(keys) as unknown as {
        toEntry: (item: object) => Record<string, unknown> | CodecError
        unsafeToEntry: (item: object) => Record<string, unknown>
    }
    const open = tableEntry<Pet>()(keys, {
        codec: item(
            object({ petId: string, status: string }, [
                string,
                optional(string),
            ] as never) as never,
        ) as never,
    } as never) as unknown as {
        toItem: (item: object) => unknown
        toEntry: (item: object) => Record<string, unknown> | CodecError
        unsafeToEntry: (item: object) => Record<string, unknown>
    }
    const stale = { petId: 'p1', status: 'AVAILABLE', GSI1PK: 'mine' }

    it('is refused by toEntry where the codec is closed, as toItem refuses it', () => {
        expect(closed.toItem(stale)).toBeInstanceOf(CodecError)
        {
            const refused = closed.toEntry(stale)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
        {
            const refused = closed.toEntry(stale)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /^'GSI1PK' is a key of the schema, and the entity holds an attribute of that name/,
                )
        }
    })

    it('is refused by toEntry where the entry has no codec, so the entity value is not lost', () => {
        {
            const refused = bare.toEntry(stale)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /^'GSI1PK' is a key of the schema, and the entity holds an attribute of that name/,
                )
        }
    })

    it('is refused by toEntry where the open entry refuses the value, as toItem refuses it', () => {
        const number = { petId: 'p1', status: 'AVAILABLE', GSI1PK: 42 }
        expect(open.toItem(number)).toBeInstanceOf(CodecError)
        {
            const refused = open.toEntry(number)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
    })

    it('holds no attribute at the name of a key that builds no value, where the entity holds undefined', () => {
        const entry = closed.unsafeToEntry({
            petId: 'p1',
            status: 'ADOPTED',
            GSI1PK: undefined,
        })
        expect(entry).not.toHaveProperty('GSI1PK')
    })
})

describe('a key whose discriminator is null', () => {
    const Pets = tableEntry<{
        petId: string
        shelter: string
        status: string | null
    }>()({
        PK: ['petId'],
        GSI1PK: {
            discriminator: 'status',
            spec: { ADOPTED: ['petId'], AVAILABLE: ['shelter'] },
        },
    } as never) as unknown as {
        keyUpdates: (changed: object) => unknown
    }

    it('names the components of every arm in the refusal of keyUpdates, as an absent discriminator does', () => {
        // a null is no value, so the change selects no arm and each arm is a candidate
        const refused = Pets.keyUpdates({ status: null })
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError) {
            expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                refused.kind,
            )
            expect(refused.message).toMatch(/petId/)
            expect(refused.message).toMatch(/shelter/)
        }
    })
})

describe('a codec writes no key name', () => {
    it('refuses a codec that declares a name that the schema computes as a key, at construction', () => {
        const build = () =>
            loose(
                { PK: ['petId'] },
                { codec: itemOf(object({ PK: string, petId: string })) },
            )
        expect(build).toThrow(RotoriseError)
        expect(build).toThrow(
            /'PK' is a key of the schema and a field of the codec/,
        )
    })

    it('refuses the same declaration at the type, on the key', () => {
        expect(() =>
            tableEntry<{ PK: string; petId: string }>()(
                // @ts-expect-error the codec declares PK, which the schema computes
                { PK: ['petId'] },
                { codec: itemOf(object({ PK: string, petId: string })) },
            ),
        ).toThrow(RotoriseError)
    })
})

describe('the codec decides a component, so no caller passes it', () => {
    type Pet = { TAG: 'PET'; petId: string; createdAt: string }
    const Pets = tableEntry<Pet>()(
        { PK: ['TAG', 'petId'], SK: ['TAG', 'createdAt'] },
        {
            codec: itemOf(
                object({
                    TAG: string('PET'),
                    petId: string,
                    createdAt: string,
                }),
            ),
            key: { partition: 'PK', sort: 'SK' },
        },
    )

    it('builds the partition key from the attributes without the constant, as keyUpdates does', () => {
        expect(
            Pets.unsafeKeyCondition({ petId: 'p1', createdAt: '2026' }),
        ).toEqual({
            partition: { name: 'PK', value: { S: 'TAG#PET#PETID#p1' } },
            sort: { name: 'SK', equals: { S: 'TAG#PET#CREATEDAT#2026' } },
        })
    })

    it('gives the prefix of the decided component and the tag of the next component where the attributes give no other part of the sort key', () => {
        expect(Pets.unsafeKeyCondition({ petId: 'p1' }).sort).toEqual({
            name: 'SK',
            beginsWith: { S: 'TAG#PET#CREATEDAT#' },
        })
    })

    it('refuses a value other than the constant in keys and in keyCondition, as keyUpdates refuses it', () => {
        const other = { TAG: 'OTHER', petId: 'p1', createdAt: 'c' } as never
        {
            const refused = Pets.keys(other)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /'TAG' is decided by the codec as 'PET'/,
                )
        }
        {
            const refused = Pets.keyCondition(other)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /'TAG' is decided by the codec as 'PET'/,
                )
        }
        {
            const refused = Pets.keyUpdates(other)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(
                    /'TAG' is decided by the codec as 'PET'/,
                )
        }
        expect(
            Pets.unsafeKeys({ TAG: 'PET', petId: 'p1', createdAt: 'c' }),
        ).toEqual({
            PK: { S: 'TAG#PET#PETID#p1' },
            SK: { S: 'TAG#PET#CREATEDAT#c' },
        })
    })

    it('reads the key of keys over the decided values, and names the component that is still absent', () => {
        {
            const refused = Pets.keys({ petId: 'p1' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/createdAt not found/)
        }
        // the call above compiles: the type of keys asks for no constant
        expectTypeOf(
            Pets.unsafeKeys({ petId: 'p1', createdAt: '2026' }),
        ).toBeObject()
    })
})

describe('a default stands for an undefined value only', () => {
    type Pet = { petId: string; nickname?: string | null }
    const Pets = tableEntry<Pet>()({
        PK: ['petId'],
        GSI1SK: [
            {
                at: 'nickname',
                value: (n: string | null) => n ?? 'NONE',
                default: 'ANON',
            },
        ],
    })

    it('gives the transform a null value, which the type of the transform admits', () => {
        expect(Pets.unsafeKey('GSI1SK', { nickname: null })).toBe(
            'NICKNAME#NONE',
        )
    })

    it('gives the default where the value is undefined', () => {
        expect(Pets.unsafeKey('GSI1SK', {})).toBe('NICKNAME#ANON')
    })
})

describe('a sort condition reads the parts that print', () => {
    const Pets = tableEntry<{
        petId: string
        shelterId: string
        status: string
        nickname?: string | null
        updatedAt: string
    }>()(
        {
            PK: ['petId'],
            GSI1PK: ['shelterId'],
            GSI1SK: ['status', 'updatedAt'],
            GSI2SK: [
                {
                    at: 'nickname',
                    value: (n: string | null) => n ?? 'NONE',
                    default: 'ANON',
                },
            ],
        },
        {
            key: { partition: 'PK' },
            indexes: {
                GSI1: { partition: 'GSI1PK', sort: 'GSI1SK' },
                GSI2: { partition: 'GSI1PK', sort: 'GSI2SK' },
            },
        },
    )

    it('gives the prefix of the first tag where the only given component is empty, because an empty value does not print and no component is given', () => {
        const condition = Pets.unsafeKeyCondition('GSI1', {
            shelterId: 's1',
            status: '',
        })
        expect(condition.sort).toEqual({
            name: 'GSI1SK',
            beginsWith: { S: 'STATUS#' },
        })
    })

    it('gives equals where the only given component has a transform and a null value, because the transform prints', () => {
        expect(
            Pets.unsafeKeyCondition('GSI2', { shelterId: 's1', nickname: null })
                .sort,
        ).toEqual({ name: 'GSI2SK', equals: { S: 'NICKNAME#NONE' } })
    })
})

describe('a key value has one owner of its rule', () => {
    it('refuses a key value that is no S, N or B in an entry, as asKey refuses it', () => {
        const Pets = loose({ PK: ['id'], GSI1PK: 'flag' })
        {
            const refused = Pets.toEntry({ flag: true, id: 'a' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/cannot store as a key/)
        }
    })

    it('refuses a number outside the safe range as a key, because a key is written with the default options', () => {
        expect(keyValueOf(2 ** 60)).toBeUndefined()
        expect(keyValueOf(5)).toBeDefined()
    })
})

describe('the label of a key attribute that stores two members', () => {
    it('names one field stored as more than one type, where one slot stores both', () => {
        const build = () =>
            loose(
                { PK: 'id' },
                { codec: itemOf(object({ id: union([string, number]) })) },
            )
        expect(build).toThrow(/stored as more than one type \(S and N\)/)
        expect(build).not.toThrow(/another variant/)
    })
})

describe('a key component that reads a legacy', () => {
    // the literals are disjoint, so the declaration builds at run time
    const status = legacy({
        current: string('new'),
        older: { from: string('old'), decode: () => 'new' },
    } as never)
    const codec = itemOf(object({ id: string, status } as never))
    const refusal = /reads a `legacy`.*one identity splits across two items/

    it('is refused, because one identity would split across two items: table PK', () => {
        expect(() =>
            loose({ PK: ['status'] }, { key: { partition: 'PK' }, codec }),
        ).toThrow(refusal)
    })

    it('is refused, because one identity would split across two items: table SK', () => {
        expect(() =>
            loose(
                { PK: ['id'], SK: ['status'] },
                { key: { partition: 'PK', sort: 'SK' }, codec },
            ),
        ).toThrow(refusal)
    })

    it('is refused, because one identity would split across two items: index PK', () => {
        expect(() =>
            loose(
                { PK: ['id'], GSI1PK: ['status'] },
                {
                    key: { partition: 'PK' },
                    indexes: { GSI1: { partition: 'GSI1PK' } },
                    codec,
                },
            ),
        ).toThrow(refusal)
    })

    it('is refused where the key names the whole attribute, and where a transform prints it', () => {
        expect(() => loose({ PK: 'status' }, { codec })).toThrow(refusal)
        expect(() =>
            loose(
                { PK: [{ at: 'status', value: (v: string) => v }] },
                { codec },
            ),
        ).toThrow(refusal)
    })

    it('leaves a field of the same item that is no legacy as a key', () => {
        expect(() =>
            loose({ PK: ['id'], GSI1PK: ['id'] }, { codec }),
        ).not.toThrow()
    })
})

describe('a key with enforceBoundary', () => {
    const Mixed = tableEntry<Row>()({
        K: [{ at: 'a', tag: false, value: (x: string) => x }, 'b'],
        L: [{ at: 'a', tag: false, value: (x: string) => x }],
        M: [{ at: 'a', tag: 'T', value: (x: string) => x }, 'b'],
        N: ['a', 'b'],
    })
    const row = { a: '1', b: '2' }

    it('has no trailing separator on a full key with a tagless transform', () => {
        expect(Mixed.unsafeKey('K', row, { enforceBoundary: true })).toBe(
            '1#B#2',
        )
        expect(
            Mixed.unsafeKey('L', { a: '1' }, { enforceBoundary: true }),
        ).toBe('1')
    })

    it('ends a partial key with the tag of the next component and the separator, where the first component has a tagless transform', () => {
        expect(
            Mixed.unsafeKey(
                'K',
                { a: '1' },
                { allowPartial: true, enforceBoundary: true },
            ),
        ).toBe('1#B#')
        expect(
            Mixed.unsafeKey('K', row, { depth: 1, enforceBoundary: true }),
        ).toBe('1#B#')
    })

    it('prints the tag of the next component after the cut of a spec with no tagless transform, and leaves the full key as it was', () => {
        expect(Mixed.unsafeKey('M', row, { enforceBoundary: true })).toBe(
            'T#1#B#2',
        )
        expect(Mixed.unsafeKey('N', row, { enforceBoundary: true })).toBe(
            'A#1#B#2',
        )
        expect(
            Mixed.unsafeKey('N', row, { depth: 1, enforceBoundary: true }),
        ).toBe('A#1#B#')
    })

    it('adds nothing where the option is absent', () => {
        expect(Mixed.unsafeKey('K', row)).toBe('1#B#2')
        expect(Mixed.unsafeKey('K', row, { depth: 1 })).toBe('1')
    })
    it('reads the same option in the type of the key', () => {
        const as = { a: '1', b: '2' } as const
        const full: 'A#1#B#2' = Mixed.unsafeKey('N', as, {
            enforceBoundary: true,
        })
        const cut: 'A#1#B#' = Mixed.unsafeKey('N', as, {
            depth: 1,
            enforceBoundary: true,
        })
        const plain: 'A#1' = Mixed.unsafeKey('N', as, { depth: 1 })
        const partial: 'A#1#B#' | 'A#1#B#2' = Mixed.unsafeKey('N', as, {
            allowPartial: true,
            enforceBoundary: true,
        })
        // a key that stops before the last component ends with the separator, and a full key does not
        // @ts-expect-error the key stops before the last component, so the separator ends it
        const wrong: 'A#1' = Mixed.unsafeKey('N', as, {
            depth: 1,
            enforceBoundary: true,
        })
        expect([full, cut, plain, partial, typeof wrong]).toEqual([
            'A#1#B#2',
            'A#1#B#',
            'A#1',
            'A#1#B#2',
            'string',
        ])
    })
})

describe('a key of a path component with enforceBoundary', () => {
    type Nested = { a: { x: string }; b: string }
    const Paths = tableEntry<Nested>()({ P: [{ at: ['a', 'x'] }, 'b'] })
    const as = { a: { x: '1' }, b: '2' } as const

    it('ends a full key with no separator, and a cut key with the separator, in the type and at run time', () => {
        const full: 'X#1#B#2' = Paths.unsafeKey('P', as, {
            enforceBoundary: true,
        })
        const cut: 'X#1#B#' = Paths.unsafeKey('P', as, {
            depth: 1,
            enforceBoundary: true,
        })
        expect([full, cut]).toEqual(['X#1#B#2', 'X#1#B#'])
    })
})

describe('a read of an entry', () => {
    const entry = Users.unsafeToEntry(user)
    const { email: _gone, ...unbuildable } = entry

    it('returns no failure for a row that lacks an attribute that a key reads', () => {
        const out = read(unbuildable)
        expect(failed(out)).toBe(false)
        expect(out).not.toBeInstanceOf(CodecError)
    })
})

describe('a read of a stored item', () => {
    const item = Users.toItem(user)

    it('still fails where the attributes do not decode, and names no key', () => {
        if (failed(item)) throw item
        const { email: _gone, ...row } = item
        const out = Users.fromItem(row)
        expect(failed(out)).toBe(true)
        expect((out as CodecError).path).not.toContain('GSI1SK')
    })
})

describe('a key build', () => {
    it('refuses a value that holds the separator, and the message holds no value', () => {
        const bad = { ...user, orgId: 'a#secret' }
        const build = () => Users.unsafeKey('PK', bad)
        expect(build).toThrow(CodecError)
        expect(build).toThrow(/orgId/)
        expect(build).not.toThrow(/secret/)
        {
            const refused = Users.toEntry(bad)
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
    })

    it('refuses a tag that holds the separator where the schema is read, and names the tag and no value', () => {
        const build = () =>
            tableEntry<User>()({
                PK: [{ at: 'orgId', tag: 'T#X', value: (x: string) => x }],
            })
        expect(build).toThrow(RotoriseError)
        expect(build).toThrow(/the tag of orgId holds the separator/)
    })

    it('refuses a transform whose value holds the separator', () => {
        const Prefixed = tableEntry<User>()({
            PK: [{ at: 'orgId', value: (x: string) => `ORG#${x}` }],
        })
        {
            const refused = Prefixed.key('PK', { orgId: 'acme' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/orgId/)
        }
    })

    it('refuses a separator of more than one character, which reads two lists as one key', () => {
        expect(() =>
            tableEntry<User>()(
                { PK: ['orgId'] },
                // @ts-expect-error a literal of two characters is no separator
                { separator: '::' },
            ),
        ).toThrow('Separator must be one character')
    })

    it('does not read a component that a depth cuts off', () => {
        expect(
            Users.unsafeKey('PK', { ...user, id: 'a#b' }, { depth: 1 }),
        ).toBe('ORGID#acme')
    })
})
