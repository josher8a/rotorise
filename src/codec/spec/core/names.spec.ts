/**
 * An attribute name has a character, and a name like a member of `Object.prototype` is data like any other name.
 *
 * An attribute name has a character.
 *
 * DynamoDB refuses an item that holds an attribute name of no character, at the top of the item
 * and inside a map, and refuses a document path that holds one. A field of `object` is declared in
 * the code, so the declaration is refused. An open key is data, so `encode` gives a refusal at the
 * key. `decode` reads the stored names as they are, because DynamoDB never stores an empty one.
 *
 *
 * An attribute named like a member of `Object.prototype` is data like any other name.
 *
 * The names of an object codec are the own keys of its body, and a value at a name is an own
 * property of the item or of the value. `in` and a plain index read the prototype chain, so each
 * of them answers true for `constructor`, `toString` and `valueOf` at a record that holds none.
 *
 *
 * A declared attribute named `__proto__` is an own attribute.
 *
 * `JSON.parse` and a spec literal hold `__proto__` as an own data property. A plain assignment of
 * that name runs the setter of `Object.prototype`, so each builder of a declared name writes the
 * name as an own key.
 */

import { describe, expect, it } from 'vitest'
import { tableEntry } from '../../../Rotorise'
import { DynamoNumber } from '../../attribute'
import {
    array,
    at,
    at as atOf,
    CodecError,
    discriminatedUnion,
    exclude,
    item,
    item as itemOf,
    meet,
    number,
    object,
    opaque,
    optional,
    partial,
    scope,
    string,
    undefinable,
    union,
} from '../../codec'
import { native } from '../../native'
import { dynamoNumber } from '../../prisms'
import { failed, orThrow } from '../../result'

const Vaccines = item(object({ petId: string }, [string, optional(string)]))

const Litter = item(object({ petId: string, litter: array(string) }))

const Kennel = item(
    object({ petId: string, vaccines: object({}, [string, optional(string)]) }),
)

const loose = (codec: unknown) =>
    itemOf(codec as never) as unknown as {
        encode: (value: unknown) => unknown
        decode: (item: unknown) => unknown
    }

const inherited = ['constructor', 'toString', 'valueOf'] as const

describe('a field of an object has a character in its name', () => {
    it('refuses the field at construction, and names the field', () => {
        expect(() => object({ petId: string, '': string })).toThrow(CodecError)
        expect(() => object({ petId: string, '': string })).toThrow(
            /declares the field ''/,
        )
    })

    it('refuses a field of no name inside an object', () => {
        expect(() =>
            object({ petId: string, owner: object({ '': string }) }),
        ).toThrow(/declares the field ''/)
    })

    it('refuses a field of no name that an entry of a literal key declares', () => {
        expect(() => object([string(''), string])).toThrow(
            /declares the field ''/,
        )
    })

    it('admits a field with one character in its name', () => {
        expect(() => object({ petId: string, a: string })).not.toThrow()
    })
})

describe('an open key has a character in its name', () => {
    it('refuses the key at the top of the item, with the key as the place of the refusal', () => {
        const written = Vaccines.encode({ petId: 'p1', '': '2024-01-01' })
        expect(failed(written)).toBe(true)
        if (!failed(written)) return
        expect(written.path).toEqual([''])
        expect(written.reason).toMatch(/open key has no character/)
    })

    it('refuses the key inside a map, with the whole path of the refusal', () => {
        const written = Kennel.encode({
            petId: 'p1',
            vaccines: { '': '2024-01-01' },
        })
        expect(failed(written)).toBe(true)
        if (!failed(written)) return
        expect(written.path).toEqual(['vaccines', ''])
    })

    it('throws the refusal from unsafeEncode', () => {
        expect(() =>
            Vaccines.unsafeEncode({ petId: 'p1', '': '2024-01-01' }),
        ).toThrow(CodecError)
    })

    it('writes a key with one character', () => {
        expect(Vaccines.unsafeEncode({ petId: 'p1', r: '2024-01-01' })).toEqual(
            {
                petId: { S: 'p1' },
                r: { S: '2024-01-01' },
            },
        )
    })

    it('accepts an undefinable open entry, and refuses an entry that is neither optional nor undefinable', () => {
        expect(() => object([string, undefinable(string)])).not.toThrow()
        expect(() => object([string, string as never])).toThrow(
            /must be optional/,
        )
    })
})

describe('a document path has a character in each name', () => {
    it('refuses an empty segment of a path at an open key in the type, and at run time', () => {
        // @ts-expect-error a name has a character, so the open key does not offer the empty name
        const closing = () => at(Kennel, ['vaccines', ''])
        expect(closing).toThrow(/a name has a character/)
        // @ts-expect-error a name has a character
        const between = () => at(Kennel, ['vaccines', '', 'rabies'])
        expect(between).toThrow(/a name has a character/)
        // @ts-expect-error a name has a character
        const opening = () => at(Kennel, ['', 'vaccines'])
        expect(opening).toThrow(/a name has a character/)
    })

    it('reads a position with no name at the start of a path, where the codec is a list', () => {
        expect(() => at(array(string), [0])).not.toThrow()
    })

    it('admits a path at an open key with a name of one character', () => {
        expect(() => at(Kennel, ['vaccines', 'r'])).not.toThrow()
    })
})

describe('native and opaque write a map key with a character in its name', () => {
    it.each([
        ['native', native],
        ['opaque', opaque],
    ])(
        '%s refuses the key at the top of a map, with the key as the place of the refusal',
        (_name, codec) => {
            const written = codec.encode({ petId: 'p1', '': 'v' })
            expect(failed(written)).toBe(true)
            if (!failed(written)) return
            expect(written.path).toEqual([''])
            expect(written.reason).toMatch(/no character/)
        },
    )

    it.each([
        ['native', native],
        ['opaque', opaque],
    ])(
        '%s refuses the key inside a nested map, with the whole path of the refusal',
        (_name, codec) => {
            const written = codec.encode({ vaccines: { '': '2024-01-01' } })
            expect(failed(written)).toBe(true)
            if (!failed(written)) return
            expect(written.path).toEqual(['vaccines', ''])
        },
    )

    it.each([
        ['native', native],
        ['opaque', opaque],
    ])('%s throws the refusal from unsafeEncode', (_name, codec) => {
        expect(() => codec.unsafeEncode({ '': 'v' })).toThrow(CodecError)
    })

    it.each([
        ['native', native],
        ['opaque', opaque],
    ])('%s writes a key with one character', (_name, codec) => {
        expect(codec.unsafeEncode({ r: 'v' })).toEqual({ M: { r: { S: 'v' } } })
    })

    it('native refuses the key of a Map that it writes as a map', () => {
        const written = native.encode(new Map([['', 'v']]))
        expect(failed(written)).toBe(true)
    })
})

describe('the tuple form of at has a character in each name', () => {
    it('refuses an empty name at an open key at run time, and names the segment', () => {
        // @ts-expect-error a name has a character
        const run = () => at(Kennel, ['vaccines', ''])
        expect(run).toThrow(CodecError)
        expect(run).toThrow(/segment 1 of the path is no name/)
    })

    it('refuses an empty name at the first segment', () => {
        // @ts-expect-error a name has a character
        const run = () => at(Kennel, [''])
        expect(run).toThrow(/a name has a character/)
    })

    it('admits a name of one character and a position', () => {
        expect(() => at(Kennel, ['vaccines', 'r'])).not.toThrow()
        expect(() => at(Litter, ['litter', 0])).not.toThrow()
    })
})

describe('an attribute named like a member of Object.prototype is data like any other name', () => {
    describe.each(inherited)('the name %s', (name) => {
        it('is written by the open entry of a pet', () => {
            const Pet = loose(object([string, optional(string)]))
            expect(Pet.encode({ [name]: 'Rex' })).toEqual({
                [name]: { S: 'Rex' },
            })
        })

        it('is addressed by a path as the open entry of a pet that declares none', () => {
            const Pet = object([string, optional(number)])
            const located = atOf(Pet, [name] as never) as unknown as {
                encode: (value: unknown) => unknown
            }
            expect(located.encode(3)).toEqual({ N: '3' })
        })

        it('is addressed by a path as the name that a pet declares', () => {
            const Pet = object({ [name]: string }, [string, optional(number)])
            const located = atOf(Pet, [name] as never) as unknown as {
                encode: (value: unknown) => unknown
            }
            expect(located.encode('Rex')).toEqual({ S: 'Rex' })
        })

        it('is refused on decode as an undeclared name of a closed pet', () => {
            const Pet = loose(object({ petId: string }))
            expect(
                Pet.decode({ petId: { S: '1' }, [name]: { S: '2' } }),
            ).toBeInstanceOf(Error)
        })

        it('is absent from a pet that declares it optional and holds none', () => {
            const Pet = loose(object({ [name]: optional(string) }))
            expect(Pet.encode({})).toEqual({})
            expect(Pet.decode({})).toEqual({})
        })

        it('is written and read when a pet declares it optional and holds one', () => {
            const Pet = loose(object({ [name]: optional(string) }))
            expect(Pet.encode({ [name]: 'Rex' })).toEqual({
                [name]: { S: 'Rex' },
            })
            expect(Pet.decode({ [name]: { S: 'Rex' } })).toEqual({
                [name]: 'Rex',
            })
        })
    })

    it('rewrites an index key built from valueOf when the change names valueOf', () => {
        const Pets = tableEntry<{ petId: string; valueOf: string }>()({
            PK: ['petId'],
            GSI1PK: ['valueOf'],
        } as never) as unknown as {
            unsafeKeyUpdates: (change: Record<string, unknown>) => unknown
        }
        expect(Pets.unsafeKeyUpdates({ valueOf: 'x' })).toEqual({
            set: { GSI1PK: { S: 'VALUEOF#x' } },
            remove: [],
        })
    })

    describe.each(inherited)(
        'a key of the pet that reads the name %s',
        (name) => {
            // the type refuses a schema that names an attribute the entity lacks, so the schema is cast
            const entity = (keys: Record<string, unknown>) =>
                tableEntry<{ petId: string }>()({
                    PK: ['petId'],
                    ...keys,
                } as never) as unknown as {
                    key: (
                        name: string,
                        item: Record<string, unknown>,
                    ) => unknown
                    unsafeKey: (
                        name: string,
                        item: Record<string, unknown>,
                    ) => unknown
                    unsafeToEntry: (item: Record<string, unknown>) => unknown
                }

            it('refuses a composite key when the pet lacks a component, as for any other name', () => {
                const Pets = entity({ GSI1SK: ['petId', name] })
                {
                    const refused = Pets.key('GSI1SK', { petId: 'p1' })
                    expect(refused).toBeInstanceOf(CodecError)
                    if (refused instanceof CodecError)
                        expect(refused.message).toContain(
                            `Attribute ${name} not found`,
                        )
                }
            })

            it('writes no key of one attribute when the pet lacks the attribute', () => {
                const Pets = entity({ GSI1PK: name })
                expect(
                    Pets.unsafeKey('GSI1PK', { petId: 'p1' }),
                ).toBeUndefined()
                expect(Pets.unsafeToEntry({ petId: 'p1' })).toEqual({
                    petId: 'p1',
                    PK: 'PETID#p1',
                })
            })

            it('refuses to rewrite a key when the pet lacks the attribute that tells the match', () => {
                const Pets = tableEntry<{ petId: string }>()({
                    PK: ['petId'],
                    GSI1PK: {
                        discriminator: name,
                        spec: { ADOPTED: ['owner'], AVAILABLE: ['shelter'] },
                    },
                } as never) as unknown as {
                    keyUpdates: (change: Record<string, unknown>) => unknown
                }
                {
                    const refused = Pets.keyUpdates({ shelter: 's1' })
                    expect(refused).toBeInstanceOf(CodecError)
                    if (refused instanceof CodecError)
                        expect(refused.message).toContain('has to be rebuilt')
                }
            })
        },
    )

    it('names no variant for an item that holds no tag, whatever the tag is called', () => {
        const Pet = discriminatedUnion('valueOf', [
            object({ valueOf: string('dog'), age: number }),
        ])
        expect(loose(Pet).decode({ age: { N: '3' } })).toBeInstanceOf(Error)
    })
})

describe('an object that declares an attribute named __proto__', () => {
    const spec = JSON.parse('{"__proto__":{}}') as Record<string, unknown>
    Object.defineProperty(spec, '__proto__', {
        value: string,
        enumerable: true,
        configurable: true,
        writable: true,
    })

    it('builds, and reads the attribute back as an own key', () => {
        const build = () => item(object(spec as never))
        expect(build).not.toThrow()
        const row = JSON.parse('{"__proto__":{"S":"Rex"}}')
        const read = build().decode(row)
        expect(Object.hasOwn(read as object, '__proto__')).toBe(true)
        expect(Object.getOwnPropertyDescriptor(read, '__proto__')?.value).toBe(
            'Rex',
        )
    })

    it('writes the attribute back as an own key', () => {
        const written = item(object(spec as never)).unsafeEncode(
            JSON.parse('{"__proto__":"Rex"}') as never,
        )
        expect(Object.hasOwn(written, '__proto__')).toBe(true)
    })

    it('builds where the field may be absent', () => {
        const absent = JSON.parse('{"__proto__":{}}') as Record<string, unknown>
        Object.defineProperty(absent, '__proto__', {
            value: optional(string),
            enumerable: true,
            configurable: true,
            writable: true,
        })
        expect(() => item(object(absent as never))).not.toThrow()
    })

    it('keeps an entry key named __proto__ as an own field', () => {
        const entry = object([string('__proto__'), string])
        const fields = (entry.def as { body: { fields: object } }).body.fields
        expect(Object.hasOwn(fields, '__proto__')).toBe(true)
    })
})

describe('a scope that names an entry __proto__', () => {
    it('keeps the entry as an own entry', () => {
        const entries = JSON.parse('{"__proto__":{}}') as Record<
            string,
            unknown
        >
        Object.defineProperty(entries, '__proto__', {
            value: string,
            enumerable: true,
            configurable: true,
            writable: true,
        })
        const built = scope(entries as never) as unknown as object
        expect(Object.hasOwn(built, '__proto__')).toBe(true)
    })
})

/**
 * Each builder that writes a declared name writes an own key, so a name `__proto__` survives a meet,
 * a slice and a partial write. A plain assignment of the name sets the prototype of the record, and
 * the record then lacks the field.
 */
describe('a pattern or a meet over an attribute named __proto__', () => {
    const named = (value: unknown) => {
        const spec = JSON.parse('{"__proto__":{}}') as Record<string, unknown>
        Object.defineProperty(spec, '__proto__', {
            value,
            enumerable: true,
            configurable: true,
            writable: true,
        })
        return spec
    }
    type Decoder = { unsafeDecode: (row: unknown) => unknown }
    const own = (value: unknown) => Object.hasOwn(value as object, '__proto__')
    const pet = () =>
        object({
            kind: string('dog', 'cat'),
            ...named(string('a', 'b')),
        } as never)
    const row = (text: string) => JSON.parse(text)

    it('keeps the name as an own key in the write of a derived patch', () => {
        const written = (
            item(partial(object(named(string) as never))) as unknown as {
                encode: (patch: unknown) => unknown
            }
        ).encode(row('{"__proto__":"a"}'))
        expect(own(written)).toBe(true)
    })

    it('keeps the name as an own key in the meet of two objects that differ', () => {
        const met = meet(
            object({ kind: string('dog', 'cat'), ...named(string) } as never),
            object({ ...named(string) } as never),
        ) as unknown as Decoder
        expect(
            own(
                met.unsafeDecode(
                    row('{"M":{"kind":{"S":"dog"},"__proto__":{"S":"a"}}}'),
                ),
            ),
        ).toBe(true)
    })

    it('keeps the name as an own key in the opening of an exclude pattern', () => {
        const pattern = () => object({ ...named(string('a')) } as never)
        const excluded = exclude(
            pet() as never,
            pattern() as never,
        ) as unknown as Decoder
        expect(
            own(
                excluded.unsafeDecode(
                    row('{"M":{"kind":{"S":"dog"},"__proto__":{"S":"b"}}}'),
                ),
            ),
        ).toBe(true)
    })
})

describe('a key named __proto__', () => {
    const Pets = tableEntry<{ petId: string }>()({
        PK: ['petId'],
        ['__proto__']: ['petId'],
    } as never) as unknown as {
        unsafeKeyUpdates: (changed: object) => { set: Record<string, unknown> }
        unsafeKeys: (names: string[], given: object) => Record<string, unknown>
    }

    it('is an own attribute of the update that keyUpdates writes', () => {
        const { set } = Pets.unsafeKeyUpdates({ petId: 'p2' })
        expect(Object.hasOwn(set, '__proto__')).toBe(true)
    })

    it('is an own attribute of the keys that keys writes', () => {
        const out = Pets.unsafeKeys(['__proto__'], { petId: 'p2' })
        expect(Object.hasOwn(out, '__proto__')).toBe(true)
    })
})

describe('an entry key of an object is a string or a set of string literals', () => {
    const one = orThrow(DynamoNumber.from('1'))
    // a key that the type refuses, as a caller reaches it past a cast
    const make = object as unknown as (...entries: unknown[]) => unknown

    it('refuses a key that is a literal of another base', () => {
        expect(() => make([dynamoNumber(one), string])).toThrow(
            /must be `string` or a string literal key set/,
        )
    })

    it('refuses a union key that holds an option that is no string literal', () => {
        expect(() =>
            make([union([string('a'), dynamoNumber(one)]), string]),
        ).toThrow(/must be `string` or a string literal key set/)
        expect(() => make([union([string('a'), number]), string])).toThrow(
            /must be `string` or a string literal key set/,
        )
    })
})
