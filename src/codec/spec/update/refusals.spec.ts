/**
 * `keyUpdates` refuses a change that the entry cannot write: a name, a value, and what it returns as a value.
 *
 * `keyUpdates` refuses a change at a name that the entry cannot write.
 *
 * The type refuses a name that the entity does not hold, and a call through a cast reaches the run
 * time. With a codec, the codec states the names, so the run time returns the refusal of the codec.
 * With no codec, the run time holds no fact that tells `note` from `ghost`, so the entry refuses only
 * a name that is no path.
 *
 *
 * `keyUpdates` refuses a change at a value that the codec refuses.
 *
 * A change at a name writes the value at the name, so the codec of the name must admit the value. The
 * run time asks the codec at each changed name, and the type refuses a name in excess at each depth.
 * A write of `undefined` is a removal, as the model states `changed: name → none`, so the codec
 * checks no value for it.
 *
 *
 * `keyUpdates` returns each refusal of a change as a value, and `unsafeKeyUpdates` throws it.
 *
 * A change that writes a decided attribute at another value, a change that touches a key and lacks a
 * component of the key, and a change that would rewrite a key of the table are failures of the
 * argument, so a caller that holds a change of the declared type reads a `CodecError` and never a
 * throw. The error has the kind `decided` or the kind `rewrite`. The type of a literal change refuses some of these calls, and
 * a change in a variable of type `Partial<Entity>` reaches the run time, so the failure is a value.
 * The twin throws the value that the method returns, so it throws a `CodecError`.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { tableEntry, tableItem } from '../../../Rotorise'
import {
    array,
    CodecError,
    discriminatedUnion,
    item,
    item as itemOf,
    number,
    object,
    opaque,
    optional,
    string,
} from '../../codec'

type Owned = { petId: string; note: string; owner: { name: string } }

const Plain = tableEntry<Owned>()({
    PK: ['petId'],
    GSI1PK: [{ at: ['owner', 'name'] }],
})

const Coded = tableItem<Owned>()(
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

type Dog = { kind: 'dog'; petId: string; bark: string }

type Cat = { kind: 'cat'; petId: string; lives: number }

const Animals = tableItem<Dog | Cat>()(
    { PK: ['petId'] },
    {
        codec: item(
            discriminatedUnion('kind', [
                object({ kind: string('dog'), petId: string, bark: string }),
                object({ kind: string('cat'), petId: string, lives: number }),
            ]),
        ),
    },
)

/** A change that the type refuses, as a caller with no type check writes it. */
const through = (change: Record<string, unknown>) => change as never

const refusalOf = (given: unknown): CodecError => {
    expect(given).toBeInstanceOf(CodecError)
    return given as CodecError
}

type Pet = { petId: string; shelterId: string; nick: string }

const Pets = tableEntry<Pet>()(
    {
        PK: ['petId'],
        GSI1PK: ['shelterId'],
        GSI1SK: ['nick', 'shelterId'],
    },
    { key: { partition: 'PK' } },
)

type Decided = { TAG: 'PET'; id: string }

const Tagged = tableItem<Decided>()(
    { PK: ['TAG', 'id'] },
    { codec: itemOf(object({ TAG: string('PET'), id: string })) },
)

// a change in a variable of the declared type, so no literal check of the type refuses it
const change = (given: Partial<Pet>): never => given as never

describe('keyUpdates of an entry with a codec refuses a name that the codec does not write', () => {
    it('refuses a change at a name that the codec does not declare, with the kind of the codec', () => {
        const refusal = refusalOf(Coded.keyUpdates(through({ ghost: 1 })))
        expect(refusal.kind).toBe('vacant')
        expect(refusal.reason).toBe("no attribute is declared at 'ghost'")
    })

    it('refuses a dotted name below a declared object that the object does not declare, as a path', () => {
        const refusal = refusalOf(
            Coded.keyUpdates(through({ 'owner.nick': 'bob' })),
        )
        expect(refusal.kind).toBe('vacant')
        expect(refusal.reason).toBe("no attribute is declared at 'owner.nick'")
    })

    it('refuses the empty name, because no attribute is declared there', () => {
        expect(
            refusalOf(Coded.keyUpdates(through({ '': 1 }))).reason,
        ).toContain("no attribute is declared at ''")
    })

    it('throws the same refusal from the twin that throws', () => {
        expect(() => Coded.unsafeKeyUpdates(through({ ghost: 1 }))).toThrow(
            "no attribute is declared at 'ghost'",
        )
    })

    it('accepts a declared name that no key reads, and gives the empty patch', () => {
        expect(Coded.unsafeKeyUpdates({ note: 'n' })).toEqual({
            set: {},
            remove: [],
        })
    })

    it('accepts the object that holds the path of a key, and rebuilds the key', () => {
        expect(Coded.unsafeKeyUpdates({ owner: { name: 'bob' } })).toEqual({
            set: { GSI1PK: { S: 'NAME#bob' } },
            remove: [],
        })
    })
})

describe('keyUpdates of an entry with a tagged codec refuses a name that every variant refuses', () => {
    it('refuses a name that no variant declares', () => {
        const refusal = refusalOf(Animals.keyUpdates(through({ ghost: 1 })))
        expect(refusal.kind).toBe('vacant')
    })

    it('accepts a name that one variant declares, where the change holds no discriminator', () => {
        expect(Animals.unsafeKeyUpdates({ bark: 'x' })).toEqual({
            set: {},
            remove: [],
        })
    })

    it('refuses a change whose names no one variant holds, where the change holds no discriminator', () => {
        const refusal = refusalOf(
            Animals.keyUpdates(through({ bark: 'x', lives: 1 })),
        )
        expect(refusal.kind).toBe('vacant')
        expect(refusal.message).toContain('no variant of the codec admits')
    })

    it('refuses a change whose values no one variant admits, where each value passes in some variant', () => {
        // 'zero' passes only at `x` of `b`, and 'three' passes only at `y` of `a`
        const Split = tableItem<
            | { kind: 'a'; id: string; x: 'one'; y: string }
            | { kind: 'b'; id: string; x: string; y: 'two' }
        >()(
            { PK: ['id'] },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            kind: string('a'),
                            id: string,
                            x: string('one'),
                            y: string,
                        }),
                        object({
                            kind: string('b'),
                            id: string,
                            x: string,
                            y: string('two'),
                        }),
                    ]),
                ),
            },
        )
        expect(Split.keyUpdates(through({ x: 'one', y: 'two' }))).toEqual({
            set: {},
            remove: [],
        })
        const refusal = refusalOf(
            Split.keyUpdates(through({ x: 'zero', y: 'three' })),
        )
        expect(refusal.message).toContain('no variant of the codec admits')
    })

    it('refuses a name of another variant where the discriminator chooses the variant', () => {
        const refusal = refusalOf(
            Animals.keyUpdates(through({ kind: 'dog', lives: 1 })),
        )
        expect(refusal.kind).toBe('vacant')
        expect(refusal.reason).toBe("no attribute is declared at 'lives'")
    })

    it('accepts a name of the chosen variant, and rebuilds the key from a name that both variants hold', () => {
        expect(Animals.unsafeKeyUpdates({ kind: 'dog', bark: 'x' })).toEqual({
            set: {},
            remove: [],
        })
        expect(Animals.unsafeKeyUpdates({ kind: 'cat', petId: 'p' })).toEqual({
            set: { PK: { S: 'PETID#p' } },
            remove: [],
        })
    })
})

describe('keyUpdates of an entry with no codec refuses no name', () => {
    it('gives the empty patch for a well formed name that no key reads, because the run time holds no fact about the name', () => {
        expect(Plain.unsafeKeyUpdates({ note: 'n' })).toEqual({
            set: {},
            remove: [],
        })
        expect(Plain.keyUpdates(through({ ghost: 1 }))).toEqual({
            set: {},
            remove: [],
        })
    })
})

describe('the type of a change reads a name with a dot as an attribute', () => {
    type Dotted = { id: string; 'a.b': string }
    const Flat = tableEntry<Dotted>()({ PK: ['id'] })

    it('accepts a flat name with a dot, because the name is an attribute', () => {
        expect(Flat.unsafeKeyUpdates({ 'a.b': 'x' })).toEqual({
            set: {},
            remove: [],
        })
    })
})

describe('keyUpdates returns the refusal of a change as a value', () => {
    it('returns the refusal of a change that would rewrite a key of the table, with the kind rewrite', () => {
        const refused = Pets.keyUpdates(change({ petId: 'p2' }))
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError) {
            expect(refused.kind).toBe('rewrite')
            expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                refused.kind,
            )
            expect(refused.message).toContain("is the table's own key")
        }
    })

    it('returns the refusal of a change that touches a key and lacks a component of it', () => {
        const refused = Pets.keyUpdates(change({ nick: 'rex' }))
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError) {
            expect(refused.kind).toBe('rewrite')
            expect(refused.message).toContain('has to be rebuilt')
        }
    })

    it('returns the refusal of a decided attribute that the change writes at another value', () => {
        const refused = Tagged.keyUpdates({ TAG: 'OTHER' } as never)
        expect(refused).toBeInstanceOf(CodecError)
        if (refused instanceof CodecError) {
            expect(refused.kind).toBe('decided')
            expect(refused.message).toContain("'TAG' is decided by the codec")
        }
    })

    it('gives the patch where the change rebuilds each key that it touches', () => {
        expect(Pets.keyUpdates({ shelterId: 's2', nick: 'rex' })).toEqual({
            set: {
                GSI1PK: { S: 'SHELTERID#s2' },
                GSI1SK: { S: 'NICK#rex#SHELTERID#s2' },
            },
            remove: [],
        })
    })
})

describe('keyUpdates never throws for a change of the declared type', () => {
    it('returns a value for each partial entity of a list', () => {
        const given: Partial<Pet>[] = [
            {},
            { petId: 'p1' },
            { nick: 'rex' },
            { shelterId: 's1' },
            { nick: '', shelterId: '' },
            { nick: '#', shelterId: '#' },
        ]
        for (const one of given)
            expect(() => Pets.keyUpdates(change(one))).not.toThrow()
    })
})

describe('unsafeKeyUpdates throws what keyUpdates returns', () => {
    const thrownBy = (run: () => unknown): unknown => {
        try {
            run()
        } catch (thrown) {
            return thrown
        }
        return undefined
    }

    it('throws a CodecError with the kind and the reason of the value', () => {
        const calls: [() => unknown, () => unknown][] = [
            [
                () => Pets.keyUpdates(change({ petId: 'p2' })),
                () => Pets.unsafeKeyUpdates(change({ petId: 'p2' })),
            ],
            [
                () => Pets.keyUpdates(change({ nick: 'rex' })),
                () => Pets.unsafeKeyUpdates(change({ nick: 'rex' })),
            ],
            [
                () => Tagged.keyUpdates({ TAG: 'OTHER' } as never),
                () => Tagged.unsafeKeyUpdates({ TAG: 'OTHER' } as never),
            ],
        ]
        for (const [method, twin] of calls) {
            const returned = method()
            const thrown = thrownBy(twin)
            expect(returned).toBeInstanceOf(CodecError)
            expect(thrown).toBeInstanceOf(CodecError)
            if (
                returned instanceof CodecError &&
                thrown instanceof CodecError
            ) {
                expect(thrown.kind).toBe(returned.kind)
                expect(thrown.reason).toBe(returned.reason)
                expect(['key', 'separator', 'decided', 'rewrite']).toContain(
                    thrown.kind,
                )
            }
        }
    })

    it('gives the patch where keyUpdates gives the patch', () => {
        expect(Pets.unsafeKeyUpdates({ shelterId: 's2', nick: 'rex' })).toEqual(
            Pets.keyUpdates({ shelterId: 's2', nick: 'rex' }),
        )
    })

    it('has the type that the method had, and the method has that type or the error', () => {
        const patch = Pets.unsafeKeyUpdates({ shelterId: 's2', nick: 'rex' })
        expectTypeOf(
            Pets.keyUpdates({ shelterId: 's2', nick: 'rex' }),
        ).toEqualTypeOf<typeof patch | CodecError>()
        expectTypeOf(patch.remove).toEqualTypeOf<readonly never[]>()
    })
})

describe('`keyUpdates` refuses a change at a value that the codec refuses', () => {
    type Pet = {
        petId: string
        note: string
        nick?: string
        owner: { name: string; alias?: string }
        address: { street: string; zip: string }
        legs: { id: number }[]
    }

    const Coded = tableItem<Pet>()(
        { PK: ['petId'], GSI1PK: [{ at: ['owner', 'name'] }] },
        {
            codec: item(
                object({
                    petId: string,
                    note: string,
                    nick: optional(string),
                    owner: object({ name: string, alias: optional(string) }),
                    address: object({ street: string, zip: string }),
                    legs: array(object({ id: number })),
                }),
            ) as never,
        },
    )

    const Plain = tableEntry<Pet>()({
        PK: ['petId'],
        GSI1PK: [{ at: ['owner', 'name'] }],
    })

    type Dog = { kind: 'dog'; petId: string; bark: string }

    type Cat = { kind: 'cat'; petId: string; bark: number }

    const Animals = tableItem<Dog | Cat>()(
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
                        bark: number,
                    }),
                ]),
            ),
        },
    )

    type MetaKeys = { TAG: 'META'; id: string }

    type Meta = MetaKeys & { [key: string]: unknown }

    const Open = tableItem<Meta, never, MetaKeys>()(
        { PK: ['id'] },
        {
            codec: item(
                object({ TAG: string('META'), id: string }, [
                    string,
                    optional(opaque('lossy')),
                ]),
            ),
        },
    )

    /** A change that the type refuses, as a caller with no type check writes it. */
    const through = (change: Record<string, unknown>) => change as never

    const refusalOf = (given: unknown): CodecError => {
        expect(given).toBeInstanceOf(CodecError)
        return given as CodecError
    }

    describe('keyUpdates refuses an object that the codec refuses', () => {
        it('refuses an object with a name that the codec does not declare', () => {
            const refusal = refusalOf(
                Coded.keyUpdates(
                    through({ owner: { name: 'b', alias: 'k', ghost: 'n' } }),
                ),
            )
            expect(refusal.kind).toBe('refused')
            expect(refusal.reason).toBe(
                "'ghost' is not an attribute this codec declares",
            )
        })

        it('refuses an object that lacks a required name, at an attribute that no key reads', () => {
            const refusal = refusalOf(
                Coded.keyUpdates(through({ address: { street: 's' } })),
            )
            expect(refusal.reason).toBe("'zip' is required and was not given")
        })

        it('refuses an object with a name that the codec does not declare, at an attribute that no key reads', () => {
            const refusal = refusalOf(
                Coded.keyUpdates(
                    through({ address: { street: 's', zip: 'z', ghost: 'n' } }),
                ),
            )
            expect(refusal.reason).toBe(
                "'ghost' is not an attribute this codec declares",
            )
        })

        it('refuses a value of another type at a path that a key reads, with the refusal of the key', () => {
            refusalOf(Coded.keyUpdates(through({ 'owner.name': 5 })))
        })

        it('refuses a value of another type at a top-level name that no key reads', () => {
            refusalOf(Coded.keyUpdates(through({ note: 5 })))
        })

        it('names the path of the change in the refusal, as toItem names the attribute', () => {
            const nested = { owner: { name: 'b', alias: 'k', ghost: 'n' } }
            expect(refusalOf(Coded.keyUpdates(through(nested))).path).toEqual([
                'owner',
            ])
            expect(
                refusalOf(
                    Coded.keyUpdates(through({ legs: [{ id: 1, ghost: 1 }] })),
                ).path,
            ).toEqual(['legs', 0])
            expect(
                refusalOf(Coded.keyUpdates(through({ address: { zip: 5 } })))
                    .path,
            ).toEqual(['address'])
        })

        it('throws the same refusal from the twin that throws', () => {
            expect(() =>
                Coded.unsafeKeyUpdates(
                    through({ owner: { name: 'b', ghost: 'n' } }),
                ),
            ).toThrow("'ghost' is not an attribute this codec declares")
        })

        it('accepts an object that the codec admits, and rebuilds the key', () => {
            expect(
                Coded.unsafeKeyUpdates({ owner: { name: 'b', alias: 'k' } }),
            ).toEqual({ set: { GSI1PK: { S: 'NAME#b' } }, remove: [] })
        })
    })

    describe('keyUpdates reads a write of undefined as a removal, which is no value for the codec', () => {
        it('gives the removal at a required name, as the model states changed: name → none', () => {
            expect(
                Coded.unsafeKeyUpdates(through({ note: undefined })),
            ).toEqual({
                set: {},
                remove: [],
            })
        })

        it('gives the removal at an optional name', () => {
            expect(
                Coded.unsafeKeyUpdates(through({ nick: undefined })),
            ).toEqual({
                set: {},
                remove: [],
            })
        })
    })

    describe('keyUpdates of a tagged codec refuses a value that no variant at the name admits', () => {
        it('accepts a value that one variant admits, where the change holds no discriminator', () => {
            expect(Animals.unsafeKeyUpdates(through({ bark: 'x' }))).toEqual({
                set: {},
                remove: [],
            })
            expect(Animals.unsafeKeyUpdates(through({ bark: 3 }))).toEqual({
                set: {},
                remove: [],
            })
        })

        it('refuses a value that no variant admits', () => {
            refusalOf(Animals.keyUpdates(through({ bark: true })))
        })

        it('reads only the chosen variant where the change holds the discriminator', () => {
            refusalOf(Animals.keyUpdates(through({ kind: 'dog', bark: 3 })))
            expect(Animals.unsafeKeyUpdates({ kind: 'cat', bark: 3 })).toEqual({
                set: {},
                remove: [],
            })
        })
    })

    describe('keyUpdates of an entry with a rest asks the codec of the rest', () => {
        it('accepts a value that the codec of the rest admits', () => {
            expect(Open.unsafeKeyUpdates({ extra: 'x' })).toEqual({
                set: {},
                remove: [],
            })
        })
    })

    describe('keyUpdates of an entry with no codec checks no value', () => {
        it('gives the patch for an object that no codec reads, because the run time holds no fact about the value', () => {
            expect(
                Plain.keyUpdates(
                    through({ owner: { name: 'b', alias: 'k', ghost: 'n' } }),
                ),
            ).toEqual({ set: { GSI1PK: { S: 'NAME#b' } }, remove: [] })
        })
    })

    describe('the type of a change refuses a name in excess at each depth', () => {
        const owner = { name: 'b', ghost: 'n' }
        const deep = { name: 'b', alias: 'k' }

        it('refuses a name in excess below an object, in a fresh literal and in a variable', () => {
            const refused = () => {
                // @ts-expect-error the owner holds no name ghost
                Coded.keyUpdates({ owner: { name: 'b', ghost: 'n' } })
                // @ts-expect-error the same name, read from a variable
                Coded.keyUpdates({ owner })
            }
            void refused
        })

        it('accepts a name that the object holds, a list of objects and a record', () => {
            const accepted = () => {
                Coded.keyUpdates({ owner: deep })
                Coded.keyUpdates({ legs: [{ id: 1 }] })
            }
            void accepted
        })
    })
})
