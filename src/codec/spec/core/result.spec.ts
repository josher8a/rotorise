/**
 * A refusal is one value, whatever route reaches it: failures are values, and a throw of a check names what the codec threw.
 *
 * A refusal is one value, whatever route reaches it.
 *
 * A refusal states where the item went wrong (`path`) and why (`reason`). Two routes that refuse one
 * value must state one refusal, or a caller reads a different answer from a write and from a patch.
 * Each law below compares the whole refusal, not only whether a route refused:
 *
 * - **place**: a foreign value at one name gives a refusal at that name. An absent name and an
 *   undeclared name are refusals of the item itself, so their path is empty, as the error path spec
 *   states.
 * - **route**: `encode` and the write of the codec that `partial` derives refuse one foreign value
 *   with one path and one reason. `partial` derives from an object, so the law reads the object entry.
 * - **value**: each route returns a refusal, and throws nothing.
 * - **names**: a codec whose names are names of `Object.prototype` answers each row as the same codec
 *   with plain names.
 *
 * The pool holds one codec per constructor that refuses a name or a tag, and the codecs of the
 * refusals that a review found. It is no random draw of codecs.
 *
 *
 * Failures as values, with the throwing pair behind an `unsafe` prefix.
 *
 * Reading a row is not exceptional. A table holds every shape it has ever held, and a row that no
 * longer matches the schema is an ordinary outcome — so `decode` returns the failure and
 * `unsafeDecode` throws it, rather than the other way round. Naming the throwing one is what makes
 * choosing it deliberate.
 *
 * `Result<T> = T | CodecError` is a bare union, which is the same shape `flow`'s `Result<T, E>`
 * has: nothing to unwrap, nothing allocated, and `instanceof Error` tells the two apart.
 *
 *
 * A check that a codec fails names what the codec threw, and a value that is no `Error` names its
 * own text. `error.message` of a thrown string is `undefined`, which hides the failure.
 */

import { describe, expect, it } from 'vitest'
import { set, tableEntry } from '../../../Rotorise'
import {
    array,
    CodecError,
    discriminatedUnion,
    held,
    item,
    legacy,
    list,
    nullable,
    number,
    object,
    opaque,
    optional,
    partial,
    ref,
    refine,
    scope,
    string,
    union,
} from '../../codec'
import { restated } from '../../result'
import type { Checkable } from '../../testing'
import { arbitraryOf, checkDecodesAreWritable, rngFrom } from '../../testing'

type Routes = {
    readonly encode: (value: unknown) => unknown
    readonly decode: (row: unknown) => unknown
}

type Entry = {
    readonly codec: Routes
    readonly tags: readonly string[]
    readonly patch?: Routes['encode']
}

const Plain = object({
    name: string,
    age: number,
    tags: array(string),
    kind: string('a', 'b'),
    nick: optional(string),
})

const routes = (codec: unknown): Routes => codec as Routes

const Dog = held(string('D'), string('dog'), {
    encode: (_: 'dog') => 'D' as const,
    decode: (_: 'D') => 'dog' as const,
})

const only = (tag: string, text: 'D' | 'C') =>
    held(string(text), string, {
        encode: (v: string) =>
            v === tag ? text : new CodecError(`only ${tag}`),
        decode: () => tag,
        arbitrary: () => tag,
    })

const pool: Record<string, Entry> = {
    'an object with a literal, a list and an optional name': {
        codec: routes(item(Plain)),
        tags: [],
        patch: routes(item(partial(Plain))).encode,
    },
    'a discriminated union': {
        codec: routes(
            item(
                discriminatedUnion('species', [
                    object({ species: string('cat'), name: string }),
                    object({ species: string('dog'), name: string }),
                ]),
            ),
        ),
        tags: ['species'],
    },
    'a tag under a caller adapter': {
        codec: routes(
            item(
                discriminatedUnion('kind', [
                    object({ kind: Dog, bark: string }),
                    object({ kind: string('cat'), lives: number }),
                ]),
            ),
        ),
        tags: ['kind'],
    },
    'a tag that two adapters refuse': {
        codec: routes(
            item(
                discriminatedUnion('kind', [
                    object({ kind: only('dog', 'D'), bark: string }),
                    object({ kind: only('cat', 'C'), lives: number }),
                ] as never),
            ),
        ),
        tags: ['kind'],
    },
    'a union of two tags': {
        codec: routes(
            item(
                discriminatedUnion(['kind', 'size'], [
                    object({ kind: Dog, size: string('small'), bark: string }),
                    object({
                        kind: string('cat'),
                        size: string('large'),
                        lives: number,
                    }),
                ] as never) as never,
            ),
        ),
        tags: ['kind', 'size'],
    },
}

const FOREIGN: readonly unknown[] = [
    42,
    'bird',
    true,
    null,
    [1],
    { q: 1 },
    Object.create(null),
]

const UNDECLARED = 'undeclaredName'

type Outcome =
    | { readonly kind: 'written'; readonly value: unknown }
    | {
          readonly kind: 'refused'
          readonly path: readonly (string | number)[]
          readonly reason: string
      }
    | { readonly kind: 'threw'; readonly what: string }

const outcome = (run: () => unknown): Outcome => {
    try {
        const value = run()
        return value instanceof CodecError
            ? { kind: 'refused', path: value.path, reason: value.reason }
            : { kind: 'written', value }
    } catch (thrown) {
        return { kind: 'threw', what: String(thrown) }
    }
}

const drawn = (codec: Routes, count: number): Record<string, unknown>[] => {
    const rng = rngFrom(17)
    const out: Record<string, unknown>[] = []
    while (out.length < count) {
        out.push(arbitraryOf(codec as never, rng, 3) as Record<string, unknown>)
    }
    return out
}

/** Each case: the entity with one name replaced, the patch of that name, and both outcomes. */
const cases = ({ codec, tags, patch }: Entry) =>
    drawn(codec, 20).flatMap((entity) =>
        [...Object.keys(entity), UNDECLARED].flatMap((name) =>
            (name === UNDECLARED ? ['x'] : FOREIGN).map((value) => {
                const own = Object.fromEntries(tags.map((t) => [t, entity[t]]))
                return {
                    name,
                    value,
                    whole: outcome(() =>
                        codec.encode({ ...entity, [name]: value }),
                    ),
                    patch:
                        patch &&
                        outcome(() => patch({ ...own, [name]: value })),
                }
            }),
        ),
    )

type Pet = { TAG: 'PET'; id: string; name: string }

const Pet = item(object({ TAG: string('PET'), id: string, name: string }))

const pet: Pet = { TAG: 'PET', id: 'p1', name: 'Rex' }

const { Tree } = scope({
    Tree: object({ name: string, children: optional(array(ref('Tree'))) }),
})

const Visits = item(
    discriminatedUnion('type', [
        object({ type: string('CHECKUP'), petId: string }),
    ]),
)

const Lines = item(
    union([object({ petId: string }), object({ petIds: array(string) })]),
)

/** What a consumer writes — the same narrowing `flow`'s `isError` does. */
const isError = (value: unknown): value is CodecError => value instanceof Error

const codec = item(object({ a: string }))

/**
 * A subject that writes as the codec writes until it has read an item, and then throws `thrown`. The
 * read accepts each mutated item, so the check writes the read value again.
 */
const throwingAfterRead = (thrown: unknown): Checkable<{ a: string }> => {
    let read = false
    return {
        def: codec.def,
        unsafeDecode: (item) => {
            read = true
            return { a: String(item) }
        },
        unsafeEncode: (value) => {
            if (!read) return codec.unsafeEncode(value)
            throw thrown
        },
    }
}

describe('a refusal is one value, whatever route reaches it', () => {
    for (const [what, entry] of Object.entries(pool)) {
        const all = cases(entry)

        it(`refuses at the name that holds the foreign value, for ${what}`, () => {
            const misplaced = all.flatMap(({ name, value, whole, patch }) =>
                [whole, ...(patch ? [patch] : [])].flatMap((o) =>
                    o.kind === 'refused' &&
                    name !== UNDECLARED &&
                    o.path[0] !== name
                        ? [
                              `${name} = ${JSON.stringify(value)}: ${JSON.stringify(o)}`,
                          ]
                        : [],
                ),
            )
            expect(all.length).toBeGreaterThan(0)
            expect(misplaced).toEqual([])
        })

        if (entry.patch)
            it(`gives one refusal on a write and on a patch, for ${what}`, () => {
                const apart = all.flatMap(({ name, value, whole, patch }) =>
                    patch === undefined ||
                    (whole.kind === 'written' && patch.kind === 'written')
                        ? []
                        : JSON.stringify(whole) === JSON.stringify(patch) ||
                            (whole.kind === 'refused' &&
                                patch.kind === 'refused' &&
                                JSON.stringify([whole.path, whole.reason]) ===
                                    JSON.stringify([patch.path, patch.reason]))
                          ? []
                          : [
                                `${name} = ${JSON.stringify(value)}: ${JSON.stringify(whole)} / ${JSON.stringify(patch)}`,
                            ],
                )
                expect(apart).toEqual([])
            })

        it(`returns each refusal as a value, for ${what}`, () => {
            const thrown = all.flatMap(({ whole, patch }) =>
                [whole, ...(patch ? [patch] : [])].filter(
                    (o) => o.kind === 'threw',
                ),
            )
            expect(thrown).toEqual([])
        })
    }

    it('restates a refusal of no path with the reason alone, and keeps its path in order', () => {
        const bare = new CodecError('a')
        expect(restated(bare, 'b').message).toBe('b')
        const deep = bare.under('x').under(0)
        expect(restated(deep, 'c').message).toBe('at [0].x: c')
    })

    it('reads the stack of a refusal that has none, and gives none', () => {
        const bare = new CodecError('a')
        Object.defineProperty(bare, 'stack', { value: undefined })
        expect(bare.under(1).stack).toBeUndefined()
    })
})

describe('a name of Object.prototype is a name like any other', () => {
    const PLAIN = ['kind', 'x', 'y'] as const
    const PROTO = ['constructor', 'toString', 'valueOf'] as const
    const make = ([tag, a, b]: readonly string[]) =>
        routes(
            item(
                discriminatedUnion(
                    tag as 'kind',
                    [
                        object({
                            [tag as 'kind']: string('a'),
                            [a as 'x']: string,
                        }),
                        object({
                            [tag as 'kind']: string('b'),
                            [b as 'y']: number,
                        }),
                    ] as never,
                ),
            ),
        )
    const renamed = (
        row: Record<string, unknown>,
        from: readonly string[],
        to: readonly string[],
    ) =>
        Object.fromEntries(
            Object.entries(row).map(([k, v]) => [to[from.indexOf(k)] ?? k, v]),
        )
    const back = (text: string) =>
        PROTO.reduce(
            (s, name, i) => s.replaceAll(name, PLAIN[i] as string),
            text,
        )

    it('reads each row, and each row less one name, as the codec with plain names', () => {
        const plain = make(PLAIN)
        const proto = make(PROTO)
        const apart: string[] = []
        for (const entity of drawn(plain, 20)) {
            const row = plain.encode(entity) as Record<string, unknown>
            const rows = [
                row,
                ...Object.keys(row).map((name) =>
                    Object.fromEntries(
                        Object.entries(row).filter(([k]) => k !== name),
                    ),
                ),
            ]
            for (const one of rows) {
                const a = outcome(() => plain.decode(one))
                const b = outcome(() =>
                    proto.decode(renamed(one, PLAIN, PROTO)),
                )
                const bPlain =
                    b.kind === 'written'
                        ? {
                              kind: b.kind,
                              value: renamed(
                                  b.value as Record<string, unknown>,
                                  PROTO,
                                  PLAIN,
                              ),
                          }
                        : b
                if (JSON.stringify(a) !== back(JSON.stringify(bPlain))) {
                    apart.push(
                        `${JSON.stringify(one)}: ${JSON.stringify(a)} / ${JSON.stringify(b)}`,
                    )
                }
            }
        }
        expect(apart).toEqual([])
    })
})

/**
 * A required name that the item lacks is a refusal of the item. `encode` states it with the empty
 * path and one text, as `decode` does, and the field codec of the name is never asked: it would
 * refuse `undefined` with another text at the path of the name.
 */
describe('a missing required name is refused by the object that requires it', () => {
    const Pet = routes(item(object({ name: string, age: number })))

    it('names the item, not the field, and says that the name was not given', () => {
        const refused = outcome(() => Pet.encode({ age: 3 }))
        expect(refused).toEqual({
            kind: 'refused',
            path: [],
            reason: "'name' is required and was not given",
        })
    })
})

describe('the safe pair returns the failure', () => {
    it('gives the value when it works', () => {
        const encoded = Pet.encode(pet)
        expect(isError(encoded)).toBe(false)
        if (isError(encoded)) return
        expect(encoded.id).toEqual({ S: 'p1' })
    })

    it('gives the error when it does not, and does not throw', () => {
        const decoded = Pet.decode({ TAG: { S: 'PET' }, id: { N: '1' } })
        expect(isError(decoded)).toBe(true)
        if (!isError(decoded)) return
        expect(decoded).toBeInstanceOf(CodecError)
        expect(decoded.path).toEqual(['id'])
    })

    it('narrows to the entity once the error is ruled out', () => {
        const decoded = Pet.decode(Pet.unsafeEncode(pet))
        if (isError(decoded)) return expect.unreachable()
        // `decoded` is Pet here, with no cast and no unwrapping
        expect(decoded.name).toBe('Rex')
    })

    // PINS A FACT NO LAW HAS, deliberately: that the safe pair reports the *same* assembled
    // message as the throwing one is the claim, so the string is the subject here too. It stays.
    it('carries the path through nesting, as the thrown one does', () => {
        const Order = item(
            object({
                lines: array(object({ note: string })),
            }),
        )
        const decoded = Order.decode({
            lines: { L: [{ M: { note: { N: '7' } } }] },
        })
        if (!isError(decoded)) return expect.unreachable()
        expect(decoded.message).toBe(
            "at lines[0].note: expected attribute member 'S', found 'N'",
        )
    })
})

describe('the unsafe pair throws, and is the one composition uses', () => {
    it('throws where the safe one returns', () => {
        expect(() => Pet.unsafeDecode({ id: { N: '1' } })).toThrow(CodecError)
    })

    it('agrees with the safe one on success', () => {
        expect(Pet.encode(pet)).toEqual(Pet.unsafeEncode(pet))
    })

    /**
     * The reason composition throws: a nested decode returning a union would have to be unwrapped
     * at every point one codec reaches into the next, and the unwrapping is the part that gets
     * forgotten. Here the nested codec's failure still arrives intact.
     */
    it('lets a nested failure reach the boundary unchanged', () => {
        const Outer = item(
            object({
                inner: object({ note: string }),
            }),
        )
        const decoded = Outer.decode({ inner: { M: { note: { N: '1' } } } })
        if (!isError(decoded)) return expect.unreachable()
        expect(decoded.path).toEqual(['inner', 'note'])
    })
})

describe('a throw of caller code is a refusal', () => {
    it('refuses the value where the predicate of a refinement throws, as an adapter does', () => {
        // a read of a stored row is data from outside, so a throw of the predicate of the caller
        // returns as a `CodecError` and a union reads the next option
        const broken = refine(
            string,
            (_value): _value is string => {
                throw new TypeError('a bug, not a bad row')
            },
            { describe: 'a predicate with a bug in it' },
        )
        const refused = broken.encode('x')
        expect(refused).toBeInstanceOf(CodecError)
        expect(isError(refused) && refused.message).toBe(
            'the predicate of this refinement threw: a bug, not a bad row',
        )
    })
})

describe('tableEntry has the same pair', () => {
    const Pets = tableEntry<Pet>()(
        { PK: ['TAG', 'id'] },
        {
            codec: item(
                object({ TAG: string('PET'), id: string, name: string }),
            ),
        },
    )

    it('returns the item, or why it could not be written', () => {
        const written = Pets.toItem(pet)
        if (isError(written)) return expect.unreachable()
        expect(written.PK).toEqual({ S: 'TAG#PET#ID#p1' })

        const read = Pets.fromItem(written)
        if (isError(read)) return expect.unreachable()
        expect(read).toEqual(pet)
    })

    it('reports a bad row rather than throwing', () => {
        const read = Pets.fromItem({
            PK: { S: 'x' },
            TAG: { S: 'PET' },
            id: { S: 'p1' },
            name: { N: '7' },
        })
        expect(isError(read)).toBe(true)
        expect(Pets.unsafeToItem(pet).PK).toEqual({ S: 'TAG#PET#ID#p1' })
    })
})

/**
 * The property that makes "errors as values" mean anything.
 *
 * A codec whose implementation throws somewhere inside still *compiles* as one that returns a
 * failure — the union is in the type either way. Two did: `lazy` called the throwing pair, so a bad
 * row in a recursive entity escaped past the layers that add path segments, and `opaque` threw
 * through `encode` while claiming to return. Neither was caught by a test that only asked what the
 * value was.
 *
 * So this asks the other question: that nothing below `orThrow` throws at all.
 */
describe('the safe pair never throws, whatever is thrown at it', () => {
    const badly: readonly (readonly [string, () => unknown])[] = [
        ['string', () => string.decode({ N: '1' })],
        ['literal', () => string('A').decode({ N: '1' })],
        ['literal encode', () => string('A').encode('B' as 'A')],
        ['opaque encode', () => opaque.encode(1n)],
        ['opaque refuse decode', () => opaque('refuse').decode({ N: '1' })],
        ['opaque nested', () => opaque.encode({ a: [{ b: 1n }] })],
        ['set', () => set(string).encode(new Set())],
        ['array', () => array(string).decode({ L: [{ N: '1' }] })],
        ['tuple', () => list(string).decode({ L: [] })],
        [
            'open object',
            () =>
                object([string, optional(string)]).decode({
                    M: { k: { N: '1' } },
                }),
        ],
        ['map', () => object({ a: string }).decode({ M: {} })],
        ['item missing', () => object({ a: string }).encode({} as never)],
        [
            'item nested',
            () => Pet.decode({ TAG: { S: 'PET' }, id: { N: '1' } }),
        ],
        ['nullable', () => nullable(string).decode({ N: '1' })],
        [
            'refine',
            () => refine(string, (v): v is 't' => v === 't').decode({ N: '1' }),
        ],
        [
            'legacy',
            () =>
                legacy({ current: string, older: string }).decode({
                    BOOL: true,
                }),
        ],
        ['scope', () => Tree.decode({ M: { name: { N: '1' } } })],
        [
            'scope nested',
            () =>
                Tree.decode({
                    M: {
                        name: { S: 'a' },
                        children: { L: [{ M: { name: { N: '1' } } }] },
                    },
                }),
        ],
        ['tagged', () => Visits.decode({ type: { S: 'NOPE' } })],
        ['untagged', () => Lines.decode({ nothing: { S: 'x' } })],
    ]

    it.each(badly.map(([kind, run]) => ({ kind, run })))(
        '$kind returns the failure instead of throwing',
        ({ run }) => {
            let outcome: unknown
            expect(() => {
                outcome = run()
            }).not.toThrow()
            expect(outcome).toBeInstanceOf(CodecError)
        },
    )
})

describe('a check that cannot write names the thrown value', () => {
    it('a thrown string is named in the failure of the second write', () => {
        expect(() =>
            checkDecodesAreWritable(throwingAfterRead('boom'), { count: 1 }),
        ).toThrow(/encoding it again said: "boom"/)
    })

    it('a thrown object is named in the failure of the second write', () => {
        expect(() =>
            checkDecodesAreWritable(throwingAfterRead({ code: 7 }), {
                count: 1,
            }),
        ).toThrow(/encoding it again said: \{"code":7\}/)
    })

    it('a thrown cyclic object is named by its own text, and the printer does not throw', () => {
        const cyclic: Record<string, unknown> = {}
        cyclic.self = cyclic
        expect(() =>
            checkDecodesAreWritable(throwingAfterRead(cyclic), { count: 1 }),
        ).toThrow(/encoding it again said: \[object Object\]/)
    })

    it('a thrown cyclic object with no prototype is named, though String and the printer both throw on it', () => {
        const bare: Record<string, unknown> = Object.create(null)
        bare.self = bare
        expect(() => String(bare)).toThrow(TypeError)
        expect(() => JSON.stringify(bare)).toThrow(TypeError)
        expect(() =>
            checkDecodesAreWritable(throwingAfterRead(bare), { count: 1 }),
        ).toThrow(/encoding it again said: \[object Object\]/)
    })

    it('a thrown BigInt is named by its own text, and the printer does not throw', () => {
        expect(() =>
            checkDecodesAreWritable(throwingAfterRead(10n), { count: 1 }),
        ).toThrow(/encoding it again said: 10$/m)
    })

    it('a thrown Error is named by its message', () => {
        expect(() =>
            checkDecodesAreWritable(throwingAfterRead(new Error('bang')), {
                count: 1,
            }),
        ).toThrow(/encoding it again said: bang/)
    })
})
