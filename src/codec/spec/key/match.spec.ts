/**
 * An arm of a key match groups several literals, reads each option that can hold its literal, and nests.
 *
 * A key match nests: an arm of a match is a match.
 *
 * A key spec chooses the components of a key from the item. A match reads one discriminator and
 * selects an arm by its value, and the arm can match on an attribute that only the selected variant
 * has. The case: `tag` is `OBJECT` or `ANIMAL`. Under `ANIMAL` the attribute `specie` is `CAT`,
 * `DOG` or `HORSE`, and under `DOG` the attribute `breed` is `LAB` or `PUG`. `specie` does not
 * exist on `OBJECT`, and `breed` does not exist on `CAT`.
 *
 * The builder reads an arm as an own property at each level, so a literal that names a property of
 * the prototype names no arm. An error names the discriminator and holds no attribute value.
 *
 *
 * An arm of a key match groups several literals.
 *
 * A match takes `cases` in place of `spec`. A case is a non-empty list of literals and the arm that
 * they share. The cases are an unordered partition of the literals of the discriminator: no literal
 * is in two cases, and the cases cover each literal. A grouped match is another way to write the
 * map from a literal to an arm, so each key is the key of the ungrouped form.
 *
 *
 * An arm of a match reads each option that can hold its literal.
 *
 * The run time selects the arm by the value of the item at the discriminator. So the arm of a
 * literal reads each option of the entity whose value at the discriminator can be that literal. An
 * option that holds two literals is an option of each of the two arms. A discriminator that an item
 * can lack selects no arm, and the run time throws for that item. The type refuses such a match at
 * construction, and the refusal names the discriminator.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import {
    CodecError,
    keyComponents,
    RotoriseError,
    tableEntry,
} from '../../../Rotorise'
import { native } from '../../native'

type Creature =
    | { tag: 'OBJECT'; id: string; name: string }
    | { tag: 'ANIMAL'; id: string; specie: 'CAT'; name: string }
    | { tag: 'ANIMAL'; id: string; specie: 'HORSE'; name: string }
    | {
          tag: 'ANIMAL'
          id: string
          specie: 'DOG'
          breed: 'LAB' | 'PUG'
          name: string
      }

const Creatures = tableEntry<Creature>()({
    PK: ['id'],
    SK: {
        discriminator: 'tag',
        spec: {
            OBJECT: ['name'],
            ANIMAL: {
                discriminator: 'specie',
                spec: {
                    CAT: null,
                    HORSE: ['id', 'name'],
                    DOG: {
                        discriminator: 'breed',
                        spec: { LAB: ['breed', 'name'], PUG: 'name' },
                    },
                },
            },
        },
    },
})

const object = { tag: 'OBJECT', id: 'o1', name: 'lamp' } as const

const cat = { tag: 'ANIMAL', id: 'c1', specie: 'CAT', name: 'tom' } as const

const horse = {
    tag: 'ANIMAL',
    id: 'h1',
    specie: 'HORSE',
    name: 'bolt',
} as const

const lab = {
    tag: 'ANIMAL',
    id: 'd1',
    specie: 'DOG',
    breed: 'LAB',
    name: 'rex',
} as const

const pug = { ...lab, id: 'd2', breed: 'PUG', name: 'mo' } as const

/** The untyped builder: a stored or hostile item is data, and the type refuses what it can. */
const build = Creatures.unsafeKey as unknown as (
    name: 'SK',
    item: object,
    config?: object,
) => unknown

type OwnerId = string

type Owner = { ownerId: OwnerId; name: string }

type Handoff =
    | { type: 'INTAKE'; id: string; to: Owner }
    | { type: 'ADOPTION'; id: string; to: Owner; from: Owner }
    | { type: 'FOSTER'; id: string; to: Owner; from: Owner }
    | { type: 'RELEASE'; id: string; from: Owner }

const ownerId = (x: Pick<Owner, 'ownerId'>) => x.ownerId

/** A handoff of a pet: one transform arm under three literals. */
const Grouped = tableEntry<Handoff>()({
    PK: ['id'],
    GSI1PK: {
        discriminator: 'type',
        cases: [
            [
                ['INTAKE', 'ADOPTION', 'FOSTER'],
                [{ at: 'to', tag: 'ownerId', value: ownerId }],
            ],
            [['RELEASE'], null],
        ],
    },
    GSI2PK: {
        discriminator: 'type',
        cases: [
            [['INTAKE'], null],
            [
                ['ADOPTION', 'FOSTER', 'RELEASE'],
                [{ at: 'from', tag: 'ownerId', value: ownerId }],
            ],
        ],
    },
})

const Ungrouped = tableEntry<Handoff>()({
    PK: ['id'],
    GSI1PK: {
        discriminator: 'type',
        spec: {
            INTAKE: [{ at: 'to', tag: 'ownerId', value: ownerId }],
            ADOPTION: [{ at: 'to', tag: 'ownerId', value: ownerId }],
            FOSTER: [{ at: 'to', tag: 'ownerId', value: ownerId }],
            RELEASE: null,
        },
    },
    GSI2PK: {
        discriminator: 'type',
        spec: {
            INTAKE: null,
            ADOPTION: [{ at: 'from', tag: 'ownerId', value: ownerId }],
            FOSTER: [{ at: 'from', tag: 'ownerId', value: ownerId }],
            RELEASE: [{ at: 'from', tag: 'ownerId', value: ownerId }],
        },
    },
})

const alice: Owner = { ownerId: 'alice', name: 'Alice' }

const bob: Owner = { ownerId: 'bob', name: 'Bob' }

const handoffs: Handoff[] = [
    { type: 'INTAKE', id: 'o1', to: alice },
    { type: 'ADOPTION', id: 'o2', to: alice, from: bob },
    { type: 'FOSTER', id: 'o3', to: bob, from: alice },
    { type: 'RELEASE', id: 'o4', from: bob },
]

/** The untyped builder: a hostile spec or item is data, and the type refuses what it can. */
const untypedEntry = (schema: object) =>
    (
        tableEntry as unknown as () => (schema: object) => {
            key: (name: string, item: object) => unknown
            unsafeKey: (name: string, item: object) => unknown
            toEntry: (item: object) => unknown
        }
    )()(schema)

type Boarder = {
    petId: string
    status: 'IN' | 'OUT'
    kennel: string
    owner: { id: string }
}

const boarder: Boarder = {
    petId: 'p1',
    status: 'IN',
    kennel: 'k1',
    owner: { id: 'o1' },
}

type Optional =
    | { petId: string; kind?: 'CAT'; kennel: string }
    | { petId: string; kind: 'DOG'; ownerId: string }

type Lacking =
    | { petId: string; kind: 'CAT'; kennel: string }
    | { petId: string; ownerId: string }

describe('a nested key match', () => {
    it('gives the key of the arm that the path of literals selects', () => {
        expect(Creatures.unsafeKey('SK', object)).toBe('NAME#lamp')
        expect(Creatures.unsafeKey('SK', horse)).toBe('ID#h1#NAME#bolt')
        expect(Creatures.unsafeKey('SK', lab)).toBe('BREED#LAB#NAME#rex')
        const typed: 'BREED#LAB#NAME#rex' = Creatures.unsafeKey('SK', lab)
        expect(typed).toBe('BREED#LAB#NAME#rex')
    })

    it('reads the attribute of an arm that names one as a raw copy, with no join', () => {
        expect(Creatures.unsafeKey('SK', pug)).toBe('mo')
    })

    it('reads no `specie` under `OBJECT`', () => {
        expect(build('SK', { ...object, specie: 'DOG' })).toBe('NAME#lamp')
    })

    it('refuses a dog with no `breed`, and names the discriminator', () => {
        const { breed: _breed, ...dog } = lab
        const run = () => build('SK', dog)
        expect(run).toThrow(CodecError)
        expect(run).toThrow(/Discriminator breed not found/)
    })

    it('gives no key at a `null` arm below the first level', () => {
        expect(Creatures.unsafeKey('SK', cat)).toBeUndefined()
    })

    it('refuses a literal that names a property of the prototype, at each level', () => {
        for (const name of [
            'constructor',
            'toString',
            '__proto__',
            'hasOwnProperty',
        ]) {
            expect(() => build('SK', { tag: name }), `tag ${name}`).toThrow(
                CodecError,
            )
            expect(
                () => build('SK', { tag: 'ANIMAL', specie: name }),
                `specie ${name}`,
            ).toThrow(CodecError)
            expect(
                () =>
                    build('SK', { tag: 'ANIMAL', specie: 'DOG', breed: name }),
                `breed ${name}`,
            ).toThrow(CodecError)
        }
    })

    it('holds no attribute value in the error of a discriminator that names no arm or is absent', () => {
        const secret = 'secret-value'
        const items = [
            { tag: secret, id: secret },
            { id: secret, name: secret },
            { tag: 'ANIMAL', specie: secret, id: secret },
            { tag: 'ANIMAL', specie: 'DOG', id: secret, name: secret },
            { tag: 'ANIMAL', specie: 'DOG', breed: secret, id: secret },
        ]
        for (const item of items) {
            let message = ''
            try {
                build('SK', item)
            } catch (thrown) {
                if (!(thrown instanceof CodecError)) throw thrown
                message = thrown.message
            }
            expect(message).not.toBe('')
            expect(message).not.toContain(secret)
        }
    })

    it('reads the same entry back for each path of the case', () => {
        for (const item of [object, horse, lab, pug, cat]) {
            const entry = Creatures.unsafeToEntry(item)
            expect(Creatures.fromEntry(entry)).toEqual(item)
        }
    })

    it('reads a stale key of a path as the item, because a read never reads a key', () => {
        const entry = { ...Creatures.unsafeToEntry(lab), SK: 'NAME#other' }
        expect(Creatures.fromEntry(entry as never)).toEqual(lab)
    })
})

describe('the type of a nested key match', () => {
    it('refuses an inner arm that names an attribute of another variant', () => {
        type Schema = {
            PK: ['id']
            SK: {
                discriminator: 'tag'
                spec: {
                    OBJECT: ['name']
                    ANIMAL: {
                        discriminator: 'specie'
                        spec: { CAT: null; HORSE: ['breed']; DOG: ['name'] }
                    }
                }
            }
        }
        // @ts-expect-error `breed` exists only on a dog
        tableEntry<Creature>()<Schema>
    })

    it('refuses a dead arm of an inner match, on the arm, because the inner match reads the options that its literal selects', () => {
        tableEntry<Creature>()({
            PK: ['id'],
            SK: {
                discriminator: 'tag',
                spec: {
                    OBJECT: ['name'],
                    ANIMAL: {
                        discriminator: 'specie',
                        spec: {
                            CAT: null,
                            HORSE: ['name'],
                            DOG: ['name'],
                            // @ts-expect-error `specie` never holds 'BIRD'
                            BIRD: ['name'],
                        },
                    },
                },
            },
        })
    })

    it('refuses an inner match that lacks a literal', () => {
        type Schema = {
            PK: ['id']
            SK: {
                discriminator: 'tag'
                spec: {
                    OBJECT: ['name']
                    ANIMAL: {
                        discriminator: 'specie'
                        spec: { CAT: null; DOG: ['name'] }
                    }
                }
            }
        }
        // @ts-expect-error `HORSE` has no arm
        tableEntry<Creature>()<Schema>
    })

    it('refuses a match on an attribute that the variant does not have', () => {
        tableEntry<Creature>()({
            PK: ['id'],
            SK: {
                discriminator: 'tag',
                spec: {
                    OBJECT: {
                        discriminator: 'specie',
                        // @ts-expect-error `specie` does not exist on an object, so no match reads it
                        spec: { CAT: null },
                    },
                    ANIMAL: ['name'],
                },
            },
        })
    })

    it('says which attribute a key needs, down the path', () => {
        expect(
            keyComponents(
                {
                    discriminator: 'tag',
                    spec: {
                        ANIMAL: {
                            discriminator: 'specie',
                            spec: { DOG: ['breed'], CAT: null },
                        },
                    },
                },
                { tag: 'ANIMAL', specie: 'DOG' },
            ),
        ).toEqual([['tag'], ['specie'], ['breed']])
    })
})

describe('the change of a key that a nested match builds', () => {
    it('gives the key of the variant that the change selects', () => {
        expect(Creatures.unsafeKeyUpdates(lab).set.SK).toEqual({
            S: 'BREED#LAB#NAME#rex',
        })
    })

    it('needs `breed` where the new `specie` reads it', () => {
        const _needsBreed = () =>
            // @ts-expect-error `breed` is a component of a dog
            Creatures.unsafeKeyUpdates({
                tag: 'ANIMAL',
                specie: 'DOG',
                name: 'rex',
            })
        expect(typeof _needsBreed).toBe('function')
    })

    it('reads every inner variant where the change carries the outer discriminator only', () => {
        const names = keyComponents(
            {
                discriminator: 'tag',
                spec: {
                    ANIMAL: {
                        discriminator: 'specie',
                        spec: { DOG: ['breed'], HORSE: ['id'] },
                    },
                },
            },
            { tag: 'ANIMAL' },
        )
        expect(names.map((path) => path.join('.')).sort()).toEqual([
            'breed',
            'id',
            'specie',
            'tag',
        ])
    })

    it('reads no variant for a value that names a property of the prototype', () => {
        const names = keyComponents(
            {
                discriminator: 'tag',
                spec: { ANIMAL: ['name'] },
            },
            { tag: 'constructor' },
        )
        expect(names).toEqual([['tag']])
    })
})

describe('a grouped match', () => {
    it('gives the key of the ungrouped form for each literal of the group', () => {
        for (const handoff of handoffs) {
            expect(Grouped.unsafeToEntry(handoff)).toEqual(
                Ungrouped.unsafeToEntry(handoff),
            )
        }
        const key = Grouped.unsafeKey('GSI1PK', handoffs[1] as never)
        expect(key).toBe('ownerId#alice')
        expect(Grouped.unsafeKey('GSI2PK', handoffs[3] as never)).toBe(
            'ownerId#bob',
        )
    })

    it('gives no key at a `null` case that groups literals', () => {
        const none = tableEntry<
            | { s: 'A'; id: string }
            | { s: 'B'; id: string }
            | { s: 'C'; id: string }
        >()({
            PK: ['id'],
            SK: {
                discriminator: 's',
                cases: [
                    [['A', 'B'], null],
                    [['C'], ['id']],
                ],
            },
        })
        expect(none.unsafeKey('SK', { s: 'A', id: 'x' })).toBeUndefined()
        expect(none.unsafeKey('SK', { s: 'B', id: 'x' })).toBeUndefined()
        expect(none.unsafeKey('SK', { s: 'C', id: 'x' })).toBe('ID#x')
    })

    it('reads the entry back for each item of the group', () => {
        for (const handoff of handoffs) {
            expect(Grouped.fromEntry(Grouped.unsafeToEntry(handoff))).toEqual(
                handoff,
            )
        }
    })

    it('treats the discriminator of a group as a component of the key, as a match does', () => {
        const { set: updates } = Grouped.unsafeKeyUpdates({
            type: 'ADOPTION',
            to: alice,
            from: bob,
        })
        expect(updates).toEqual(
            Ungrouped.unsafeKeyUpdates({
                type: 'ADOPTION',
                to: alice,
                from: bob,
            }).set,
        )
        const _lacks = () =>
            // @ts-expect-error a transfer reads `from` in `GSI2PK`
            Grouped.unsafeKeyUpdates({ type: 'ADOPTION', to: alice })
        expect(typeof _lacks).toBe('function')
    })

    it('names an item that no case selects, and the name holds no value', () => {
        const entry = untypedEntry({
            SK: {
                discriminator: 'type',
                cases: [[['A', 'B'], ['id']]],
            },
        })
        const run = () =>
            entry.unsafeKey('SK', { type: 'secret-value', id: 'x' })
        expect(run).toThrow(CodecError)
        expect(run).toThrow(/Discriminator value of type not found/)
        expect(run).not.toThrow(/secret-value/)
    })

    it('reads a literal that names a property of the prototype as an own arm, and no other', () => {
        const entry = untypedEntry({
            SK: {
                discriminator: 'type',
                cases: [[['__proto__', 'constructor'], ['id']]],
            },
        })
        expect(entry.unsafeKey('SK', { type: '__proto__', id: 'x' })).toBe(
            'ID#x',
        )
        expect(entry.unsafeKey('SK', { type: 'constructor', id: 'x' })).toBe(
            'ID#x',
        )
        {
            const refused = entry.key('SK', { type: 'toString', id: 'x' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    refused.kind,
                )
        }
    })
})

describe('an order of the store', () => {
    type Order =
        | { status: 'PLACED'; id: string; updatedAt: number }
        | { status: 'APPROVED'; id: string; updatedAt: number }
        | { status: 'DELIVERED'; id: string; updatedAt: number }

    const GroupedOrder = tableEntry<Order>()({
        PK: ['id'],
        GSI3SK: {
            discriminator: 'status',
            cases: [
                [['APPROVED', 'DELIVERED'], null],
                [['PLACED'], 'updatedAt'],
            ],
        },
        GSI2PK: {
            discriminator: 'status',
            cases: [
                [['APPROVED', 'DELIVERED'], null],
                [['PLACED'], ['status']],
            ],
        },
    })
    const UngroupedOrder = tableEntry<Order>()({
        PK: ['id'],
        GSI3SK: {
            discriminator: 'status',
            spec: { APPROVED: null, DELIVERED: null, PLACED: 'updatedAt' },
        },
        GSI2PK: {
            discriminator: 'status',
            spec: { APPROVED: null, DELIVERED: null, PLACED: ['status'] },
        },
    })

    it('gives the keys of the ungrouped specs for each status, and none for a settled order', () => {
        for (const status of ['PLACED', 'APPROVED', 'DELIVERED'] as const) {
            const order = { status, id: 'r1', updatedAt: 7 }
            expect(GroupedOrder.unsafeToEntry(order)).toEqual(
                UngroupedOrder.unsafeToEntry(order),
            )
        }
        const pending = GroupedOrder.unsafeToEntry({
            status: 'PLACED',
            id: 'r1',
            updatedAt: 7,
        })
        expect(native.encode(pending.GSI3SK)).toEqual({ N: '7' })
        expect(pending.GSI2PK).toBe('STATUS#PLACED')
        expect(
            GroupedOrder.unsafeToEntry({
                status: 'APPROVED',
                id: 'r1',
                updatedAt: 7,
            }),
        ).not.toHaveProperty('GSI2PK')
    })
})

describe('the construction of a grouped match', () => {
    const refused = (cases: unknown, extra: object = {}) =>
        untypedEntry({ SK: { discriminator: 'type', cases, ...extra } })

    it('refuses a literal that two cases name, and names the discriminator and the literal', () => {
        const run = () =>
            refused([
                [['A', 'B'], ['id']],
                [['B', 'C'], null],
            ])
        expect(run).toThrow(RotoriseError)
        expect(run).toThrow('Match on type: the literal B is in two cases')
    })

    it('refuses a literal that one case names twice', () => {
        expect(() => refused([[['A', 'A'], ['id']]])).toThrow(
            'the literal A is in two cases',
        )
    })

    it('refuses a case that names no literal, or is no pair of literals and an arm', () => {
        const message =
            'Match on type: a case names no literal, or is no pair of literals and an arm'
        expect(() => refused([[[], ['id']]])).toThrow(message)
        expect(() => refused([[['A'], ['id'], 'extra']])).toThrow(message)
    })

    it.each([
        ['an object', {}],
        ['a string', 'ADOPTION'],
    ])(
        'refuses cases that is %s, because a match reads a list of cases',
        (_, cases) => {
            const run = () => refused(cases)
            expect(run).toThrow(RotoriseError)
            expect(run).toThrow('Match on type: cases is no list of cases')
        },
    )

    it('refuses a match that holds both spec and cases', () => {
        expect(() =>
            refused([[['A'], ['id']]], { spec: { A: ['id'] } }),
        ).toThrow('holds both spec and cases')
    })

    it('refuses a literal that is no string and no number', () => {
        expect(() => refused([[[{}], ['id']]])).toThrow(RotoriseError)
    })

    it('reads a grouped match at each level of a nested match', () => {
        type Pet =
            | { tag: 'OBJECT'; id: string; name: string }
            | { tag: 'ANIMAL'; id: string; specie: 'CAT'; name: string }
            | { tag: 'ANIMAL'; id: string; specie: 'HORSE'; name: string }
            | { tag: 'ANIMAL'; id: string; specie: 'DOG'; name: string }
        const Pets = tableEntry<Pet>()({
            PK: ['id'],
            SK: {
                discriminator: 'tag',
                cases: [
                    [['OBJECT'], ['name']],
                    [
                        ['ANIMAL'],
                        {
                            discriminator: 'specie',
                            cases: [
                                [['CAT', 'HORSE'], null],
                                [['DOG'], ['name']],
                            ],
                        },
                    ],
                ],
            },
        })
        expect(
            Pets.unsafeKey('SK', { tag: 'ANIMAL', specie: 'DOG', name: 'rex' }),
        ).toBe('NAME#rex')
        expect(
            Pets.unsafeKey('SK', { tag: 'ANIMAL', specie: 'CAT', name: 'tom' }),
        ).toBeUndefined()
        expect(
            Pets.unsafeKey('SK', {
                tag: 'ANIMAL',
                specie: 'HORSE',
                name: 'bolt',
            }),
        ).toBeUndefined()
    })

    it('gives a grouped key the role that the key option names', () => {
        const Marked = tableEntry<
            { s: 'A'; id: string } | { s: 'B'; id: string }
        >()(
            {
                PK: {
                    discriminator: 's',
                    cases: [[['A', 'B'], ['id']]],
                },
            },
            { key: { partition: 'PK' } },
        )
        expect(Marked.unsafeKeys({ s: 'A', id: 'x' })).toEqual({
            PK: { S: 'ID#x' },
        })
    })
})

describe('the type of a grouped match', () => {
    type Row =
        | { s: 'A'; id: string; n: number }
        | { s: 'B'; id: string }
        | { s: 'C'; id: string }

    it('refuses a literal that two cases name, on the literal of the second case', () => {
        expect(() =>
            tableEntry<Row>()({
                PK: ['id'],
                SK: {
                    discriminator: 's',
                    cases: [
                        [['A', 'B'], ['id']],
                        // @ts-expect-error `B` is in two cases
                        [['B', 'C'], ['id']],
                    ],
                },
            }),
        ).toThrow(RotoriseError)
    })

    it('refuses a literal that no case names, on the discriminator', () => {
        tableEntry<Row>()({
            PK: ['id'],
            SK: {
                // @ts-expect-error `C` has no case
                discriminator: 's',
                cases: [[['A', 'B'], ['id']]],
            },
        })
    })

    it('refuses a literal that the discriminator never holds', () => {
        tableEntry<Row>()({
            PK: ['id'],
            SK: {
                discriminator: 's',
                cases: [
                    // @ts-expect-error `D` is no literal of `s`
                    [['A', 'B', 'C', 'D'], ['id']],
                ],
            },
        })
    })

    it('refuses a case with an empty list of literals', () => {
        type Schema = {
            PK: ['id']
            SK: {
                discriminator: 's'
                cases: [[[], ['id']], [['A', 'B', 'C'], ['id']]]
            }
        }
        // @ts-expect-error a case names a literal
        tableEntry<Row>()<Schema>
        const untyped = tableEntry<Row>() as (schema: object) => unknown
        expect(() =>
            untyped({
                PK: ['id'],
                SK: {
                    discriminator: 's',
                    cases: [
                        [[], ['id']],
                        [['A', 'B', 'C'], ['id']],
                    ],
                },
            }),
        ).toThrow(RotoriseError)
    })

    it('refuses a match that holds both spec and cases', () => {
        expect(() =>
            tableEntry<Row>()({
                PK: ['id'],
                SK: {
                    discriminator: 's',
                    // @ts-expect-error a match holds spec or cases
                    spec: { A: ['id'], B: ['id'], C: ['id'] },
                    cases: [[['A', 'B', 'C'], ['id']]],
                },
            }),
        ).toThrow(RotoriseError)
    })

    it('refuses an arm that reads what an option of its group does not hold', () => {
        tableEntry<Handoff>()({
            PK: ['id'],
            SK: {
                discriminator: 'type',
                cases: [
                    // `from` is on a transfer and not on a mint
                    [
                        ['INTAKE', 'ADOPTION'],
                        // @ts-expect-error a mint holds no `from`
                        [{ at: 'from', tag: 'ownerId', value: ownerId }],
                    ],
                    [['FOSTER', 'RELEASE'], null],
                ],
            },
        })
    })

    it('gives the key type of the ungrouped form', () => {
        const key = Grouped.unsafeKey('GSI1PK', { type: 'INTAKE', to: alice })
        key satisfies string | undefined
        const ungrouped = Ungrouped.unsafeKey('GSI1PK', {
            type: 'INTAKE',
            to: alice,
        })
        const same: typeof key = ungrouped
        expect(same).toBe('ownerId#alice')
    })

    it('reads a grouped match under a path discriminator', () => {
        type Event =
            | { id: string; meta: { kind: 'A'; a: string } }
            | { id: string; meta: { kind: 'B'; b: string } }
            | { id: string; meta: { kind: 'C'; c: string } }
        const Events = tableEntry<Event>()({
            PK: ['id'],
            SK: {
                discriminator: ['meta', 'kind'],
                cases: [
                    [['A', 'B'], [{ at: ['meta', 'kind'] }]],
                    [['C'], [{ at: ['meta', 'c'], tag: 'c' }]],
                ],
            },
        })
        expect(Events.unsafeKey('SK', { meta: { kind: 'A' } })).toBe('KIND#A')
        expect(Events.unsafeKey('SK', { meta: { kind: 'C', c: 'x' } })).toBe(
            'c#x',
        )
    })

    it('refuses a path that an option of its group does not hold, under a path discriminator', () => {
        type Event =
            | { id: string; meta: { kind: 'A'; a: string } }
            | { id: string; meta: { kind: 'B'; b: string } }
            | { id: string; meta: { kind: 'C' } }
        tableEntry<Event>()({
            PK: ['id'],
            SK: {
                discriminator: ['meta', 'kind'],
                cases: [
                    // @ts-expect-error `meta.b` is on a `B` and not on an `A`
                    [['A', 'B'], [{ at: ['meta', 'b'] }]],
                    [['C'], null],
                ],
            },
        })
    })
})

describe('an arm of a match for an option that holds two literals', () => {
    it('reads the attributes of the option, in the form with `spec` and a path', () => {
        const Boarders = tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                spec: {
                    IN: ['kennel', { at: ['owner', 'id'] }],
                    OUT: ['petId'],
                },
            },
        })
        expect(Boarders.unsafeToEntry(boarder).SK).toBe('KENNEL#k1#ID#o1')
    })

    it('reads the attributes of the option, in the form with `cases`', () => {
        const Boarders = tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                cases: [
                    [['IN'], ['kennel']],
                    [['OUT'], ['petId']],
                ],
            },
        })
        expect(Boarders.unsafeToEntry(boarder).SK).toBe('KENNEL#k1')
    })

    it('reads the attributes of the option, in a match on a path', () => {
        type Placed = {
            petId: string
            meta: { status: 'IN' | 'OUT' }
            kennel: string
        }
        const Placeds = tableEntry<Placed>()({
            PK: ['petId'],
            SK: {
                discriminator: ['meta', 'status'],
                spec: { IN: ['kennel'], OUT: ['petId'] },
            },
        })
        const placed: Placed = {
            petId: 'p1',
            meta: { status: 'IN' },
            kennel: 'k1',
        }
        expectTypeOf(Placeds.unsafeToEntry(placed).SK).toEqualTypeOf<
            `KENNEL#${string}` | `PETID#${string}`
        >()
        expect(Placeds.unsafeToEntry(placed).SK).toBe('KENNEL#k1')
        const placedIn = {
            petId: 'p1',
            meta: { status: 'IN' },
            kennel: 'k1',
        } as const
        expectTypeOf(
            Placeds.unsafeKey('SK', placedIn),
        ).toEqualTypeOf<'KENNEL#k1'>()
        expect(Placeds.unsafeKey('SK', placedIn)).toBe('KENNEL#k1')
    })

    it('reads only the options that hold the literal, in a match on a path', () => {
        type Pathed =
            | { petId: string; meta: { kind: 'CAT' }; kennel: string }
            | { petId: string; meta: { kind: 'DOG' }; ownerId: string }
        const Patheds = tableEntry<Pathed>()({
            PK: ['petId'],
            SK: {
                discriminator: ['meta', 'kind'],
                spec: { CAT: ['kennel'], DOG: ['ownerId'] },
            },
        })
        const cat = {
            petId: 'p1',
            meta: { kind: 'CAT' },
            kennel: 'k1',
        } as const
        expectTypeOf(Patheds.unsafeKey('SK', cat)).toEqualTypeOf<'KENNEL#k1'>()
        expect(Patheds.unsafeKey('SK', cat)).toBe('KENNEL#k1')
        const bare = { meta: { kind: 'CAT' } } as const
        // @ts-expect-error the arm CAT reads `kennel`, and the argument holds none
        const refused = () => Patheds.unsafeKey('SK', bare)
        expect(refused).toThrow(/Attribute kennel not found/)
    })

    it('refuses a name that the option of the arm lacks', () => {
        tableEntry<Boarder>()({
            PK: ['petId'],
            // @ts-expect-error the option of the arm IN holds no attribute `cage`
            SK: {
                discriminator: 'status',
                spec: { IN: ['cage'], OUT: ['petId'] },
            },
        })
        const Cages = tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                spec: { IN: ['kennel'], OUT: ['petId'] },
            },
        })
        expect(Cages.unsafeToEntry(boarder).SK).toBe('KENNEL#k1')
    })

    it('refuses an arm that the discriminator never holds, on the arm, because the arm reads no option', () => {
        tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                spec: {
                    IN: ['kennel'],
                    OUT: ['petId'],
                    // @ts-expect-error `status` never holds 'HELD'
                    HELD: ['petId'],
                },
            },
        })
    })

    it('refuses an arm of no key that the discriminator never holds, on the match, because `null` cannot carry the message', () => {
        tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                // @ts-expect-error `status` never holds 'HELD'
                spec: {
                    IN: ['kennel'],
                    OUT: ['petId'],
                    HELD: null,
                },
            },
        })
    })

    it('refuses an arm of no key that the discriminator never holds, on the match, where another arm reads a path', () => {
        tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                // @ts-expect-error `status` never holds 'HELD'
                spec: {
                    IN: [{ at: ['owner', 'id'] }],
                    OUT: ['petId'],
                    HELD: null,
                },
            },
        })
    })

    it('refuses a dead literal in the form with `spec` as the form with `cases` does, because the two forms state one rule', () => {
        tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                spec: {
                    IN: ['kennel'],
                    OUT: ['petId'],
                    // @ts-expect-error `status` never holds 'HELD'
                    HELD: ['petId'],
                },
            },
        })
        tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                cases: [
                    [['IN'], ['kennel']],
                    // @ts-expect-error `status` never holds 'HELD'
                    [['OUT', 'HELD'], ['petId']],
                ],
            },
        })
    })

    it('admits a match whose arms are the literals of the discriminator, so a schema with no dead arm is not refused', () => {
        const Boarders = tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                spec: { IN: ['kennel'], OUT: null },
            },
        })
        expect(Boarders.unsafeToEntry(boarder).SK).toBe('KENNEL#k1')
    })

    it('refuses a call of key with the discriminator alone, because the arm needs the attribute', () => {
        const Boarders = tableEntry<Boarder>()({
            PK: ['petId'],
            SK: {
                discriminator: 'status',
                spec: { IN: ['kennel'], OUT: ['petId'] },
            },
        })
        const tagOnly: { status: 'IN' } = { status: 'IN' }
        // @ts-expect-error the arm IN reads `kennel`, and the argument holds none
        const refused = () => Boarders.unsafeKey('SK', tagOnly)
        expect(refused).toThrow(/Attribute kennel not found/)
    })
})

describe('a discriminator that an item can lack', () => {
    it('is refused in the form with `spec`', () => {
        tableEntry<Optional>()({
            PK: ['petId'],
            SK: {
                discriminator: 'kind',
                // @ts-expect-error 'kind' can be absent, and a match selects its arm by the value
                spec: { CAT: ['kennel'], DOG: ['ownerId'] },
            },
        })
        const Pets = tableEntry<Optional>()({ PK: ['petId'] })
        expect(() =>
            Pets.unsafeToEntry({ petId: 'p4', kennel: 'k4' }),
        ).not.toThrow()
    })

    it('is refused in the form with `cases`, and the error lands on the discriminator', () => {
        tableEntry<Optional>()({
            PK: ['petId'],
            SK: {
                // @ts-expect-error 'kind' can be absent, and a match selects its arm by the value
                discriminator: 'kind',
                cases: [
                    [['CAT'], ['kennel']],
                    [['DOG'], ['ownerId']],
                ],
            },
        })
    })

    it('is refused where one option does not hold the discriminator at all', () => {
        tableEntry<Lacking>()({
            PK: ['petId'],
            SK: {
                // @ts-expect-error 'kind' can be absent, and a match selects its arm by the value
                discriminator: 'kind',
                cases: [[['CAT'], ['kennel']]],
            },
        })
    })

    it('throws at run time for an item with no value at the discriminator', () => {
        const Strays = tableEntry<Record<string, unknown>>()({
            PK: ['petId'],
            SK: {
                discriminator: 'kind',
                cases: [[['CAT'], ['kennel']]],
            },
        } as never)
        {
            const refused = Strays.toEntry({ petId: 'p4', ownerId: 'u4' })
            expect(refused).toBeInstanceOf(CodecError)
            if (refused instanceof CodecError)
                expect(refused.message).toMatch(/Discriminator kind not found/)
        }
    })
})
