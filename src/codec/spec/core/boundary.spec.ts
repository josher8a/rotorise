/**
 * `decode` is the boundary: a stored value that no codec of this library writes is a `CodecError` value, and never a throw.
 *
 * `decode` is the boundary: a stored value that no codec of this library writes is a `CodecError`
 * value, and never a throw.
 *
 * An attribute from outside the program is unparsed data, so each read of a member checks the
 * payload before the payload is used. Each test hands a decode a value that the type forbids, and
 * a throw out of the decode fails the test, because the call stands outside any `expect(...).toThrow`.
 *
 *
 * A decode of any stored value returns a value or a CodecError, and throws nothing.
 *
 * `decode` is the boundary. A stored value is unknown data: the caller holds no type for the value.
 * So each codec parses the value one time and refuses a value of the wrong shape with a CodecError.
 * The law runs over codecs that the constructors build, a pool of stored values that break a carrier,
 * and the stored values that the codec itself writes.
 *
 *
 * A decode takes the stored value as it comes, and a value that is no attribute is a refusal.
 *
 * The type of `decode` says `AttributeValue`, and the caller can pass `null`, `undefined`, text or a
 * number. Each union answers a CodecError for each of them. A union that reads a tag at a key path
 * does the same as a union that reads none.
 *
 *
 * A refusal is a value: `decode` of a stored row that no codec writes returns a value or a
 * `CodecError`, and never throws another error.
 *
 * `checkDecodesAreWritable` rewrites each row of the codec's own write at each position, and feeds
 * the result to `decode`: a null-prototype payload, a `null` or `undefined` list entry, `{ NULL: false }`
 * and the row itself `undefined` or `null` among them. A `CodecError` is the right answer. Any other
 * throw is a reader that used a payload before it checked it, which is the class of defect that
 * `core/boundary.spec.ts` holds one by one.
 *
 *
 * An item is a plain object of attributes, and an attribute name is a name.
 *
 * The whole-item write asks the record test that the whole-item read asks, so a class instance, an
 * array and `null` are refusals on both sides, as the `M` row refuses them. A record that a read or
 * a write builds holds each name as an own property, `__proto__` included, as `JSON.parse` and
 * `Object.fromEntries` hold it.
 */

import { describe, expect, it } from 'vitest'
import { failed } from '../../../Rotorise'
import type { AttributeMap, AttributeValue } from '../../attribute'
import type { AnyCodec } from '../../codec'
import {
    array,
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    fill,
    held,
    item,
    legacy,
    list,
    never,
    nullable,
    nullValue,
    number,
    object,
    opaque,
    optional,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    undefinable,
    union,
} from '../../codec'
import { termOf } from '../../denote'
import type { StandardSchemaV1 } from '../../standard'
import type { Rng } from '../../term'
import { arbitraryOf, checkDecodesAreWritable, rngFrom } from '../../testing'
import {
    describeShape,
    expect as expectMember,
    faultOfSet,
    namesOf,
    readTags,
    rendered,
} from '../../value'

/** The refusal that a call returns, where a call that throws fails the test. */
const refusal = (call: () => unknown): CodecError => {
    const result = call()
    expect(result).toBeInstanceOf(CodecError)
    return result as CodecError
}

/** A value with no `toString`, `valueOf` or `Symbol.toPrimitive`, which `String` cannot render. */
const bare = (): never => Object.create(null) as never

const pets = discriminatedUnion('species', [
    object({ species: string('cat'), name: string }),
    object({ species: string('dog'), name: string }),
] as never)

const A = object({ kind: string('A'), a: string })

const B = object({ kind: string('B'), b: number })

const as_ = (codec: AnyCodec): typeof string => codec as never

const { Tree } = scope({
    Tree: object({ name: string, kids: optional(array(ref('Tree'))) }),
})

const named: readonly (readonly [string, AnyCodec])[] = [
    ['string', string],
    ['number', number],
    ['decimal', decimal],
    ['boolean', boolean],
    ['binary', binary],
    ['null', nullValue],
    ['literal', string('A', 'B')],
    ['flags', boolean(true, false)],
    ['numbers', number(1, 2)],
    ['list', array(string)],
    ['set', set(string)],
    ['setOfBinary', set(binary)],
    ['tuple', list(string, number)],
    ['tail', list(string, spread(number), boolean)],
    [
        'object',
        object({ a: string, b: optional(number), c: fill(string, 'z') }),
    ],
    ['open', object({ a: string }, [string, optional(number)])],
    ['marks', object({ a: undefinable(string), b: optional(boolean) })],
    ['empty', object({})],
    ['nested', object({ inner: object({ list: array(string('A', 'B')) }) })],
    ['nullable', nullable(string)],
    ['opaque', opaque],
    ['lossy', opaque('lossy')],
    ['refuse', opaque('refuse')],
    ['refined', refine(string, (s): s is string => s.length > 1)],
    [
        'held',
        held(string, string, {
            encode: (s: string) => s.toUpperCase(),
            decode: (s: string) => s.toLowerCase(),
        }),
    ],
    [
        'legacy',
        legacy({
            current: string,
            older: {
                from: number,
                decode: (attribute: unknown) => String(attribute),
            },
        }),
    ],
    ['union', union([string, number])],
    ['objects', union([A, B])],
    ['tagged', discriminatedUnion('kind', [A, B])],
    ['multi', discriminatedUnion(['kind'], [A, B])],
    ['never', never as never],
    ['arrayOfNever', array(never as never)],
    ['unionOfNever', union([never as never, string])],
    ['tree', Tree],
]

const leaves: readonly (readonly [string, AnyCodec])[] = [
    ['string', string],
    ['number', number],
    ['boolean', boolean],
    ['binary', binary],
    ['literal', string('A', 'B')],
    ['null', nullValue],
]

const grow = (rng: Rng, depth: number): readonly [string, AnyCodec] => {
    const at = <T>(xs: readonly T[]): T =>
        xs[Math.floor(rng() * xs.length)] as T
    if (depth === 0) return at(leaves)
    const [n1, c1] = grow(rng, depth - 1)
    const [n2, c2] = grow(rng, depth - 1)
    const built: readonly (() => readonly [string, AnyCodec])[] = [
        () => [`array(${n1})`, array(as_(c1))],
        () => [`list(${n1},${n2})`, list(as_(c1), as_(c2))],
        () => [`list(${n1},spread(${n2}))`, list(as_(c1), spread(as_(c2)))],
        () => [`object(a:${n1},b:${n2})`, object({ a: as_(c1), b: as_(c2) })],
        () => [`nullable(${n1})`, nullable(as_(c1))],
        () => [`union(${n1},${n2})`, union([as_(c1), as_(c2)])],
        () => [`refine(${n1})`, refine(as_(c1), (_v): _v is never => true)],
    ]
    // a constructor refuses a combination at construction, and the draw keeps the first part
    try {
        return at(built)()
    } catch (error) {
        if (error instanceof CodecError) return [n1, c1]
        throw error
    }
}

const kindsOf = (
    term: unknown,
    out = new Set<string>(),
    seen = new Set<unknown>(),
): Set<string> => {
    if (typeof term !== 'object' || term === null || seen.has(term)) return out
    seen.add(term)
    if ('kind' in term && typeof term.kind === 'string')
        out.add(
            term.kind === 'prim' && 'base' in term
                ? 'v' in term
                    ? 'literal'
                    : `${term.base}`
                : term.kind,
        )
    for (const part of Object.values(term)) kindsOf(part, out, seen)
    return out
}

/** Each kind of the term language, from the `kind` fields of `term.ts`. */
const allKinds = [
    'literal',
    'alternatives',
    'string',
    'number',
    'boolean',
    'binary',
    'null',
    'set',
    'list',
    'held',
    'refine',
    'legacy',
    'ref',
    'opaq',
    'object',
    'union',
    'never',
]

const rng = rngFrom(20261201)

const pool: readonly (readonly [string, AnyCodec])[] = [
    ...named,
    ...Array.from({ length: 80 }, () => grow(rng, 3)).map(
        ([n, c]) => [`drawn ${n}`, c] as const,
    ),
]

const cyclic: Record<string, unknown> = {}

cyclic.M = cyclic

const nullProto = Object.assign(Object.create(null) as object, { S: 'a' })

const listCycle: unknown[] = []

listCycle.push(listCycle)

const base: readonly (readonly [string, unknown])[] = [
    ['null', null],
    ['undefined', undefined],
    ['text', 'x'],
    ['number', 5],
    ['{}', {}],
    ['foreign key', { foo: 1 }],
    ['null prototype', nullProto],
    ['S wrong kind', { S: 5 }],
    ['N wrong kind', { N: 5 }],
    ['N not a number', { N: 'abc' }],
    ['B wrong kind', { B: 'x' }],
    ['BOOL wrong kind', { BOOL: 'x' }],
    ['NULL wrong kind', { NULL: 'x' }],
    ['SS wrong kind', { SS: 'x' }],
    ['SS holds numbers', { SS: [1] }],
    ['NS holds text', { NS: ['x'] }],
    ['BS holds text', { BS: ['x'] }],
    ['L wrong kind', { L: 'x' }],
    ['L null', { L: null }],
    ['M null', { M: null }],
    ['M wrong kind', { M: 'x' }],
    ['M array', { M: [] }],
    ['cyclic M', cyclic],
    ['cyclic L', { L: listCycle }],
    ['valid S', { S: 'a' }],
    ['valid N', { N: '1' }],
    ['valid BOOL', { BOOL: true }],
    ['valid NULL', { NULL: true }],
    ['valid empty M', { M: {} }],
    ['valid empty L', { L: [] }],
]

/** Each seed at the top, and at each nesting point: a member of `M`, an element of `L`. */
const nested = (x: unknown): readonly (readonly [string, unknown])[] => [
    ['', x],
    [' in M', { M: { a: x, b: x, kind: x, name: x, kids: x, inner: x } }],
    [' in L', { L: [x, x, x] }],
]

const seeds: readonly (readonly [string, unknown])[] = base.flatMap(([n, x]) =>
    nested(x).map(([w, v]) => [`${n}${w}`, v] as const),
)

const where = (error: unknown): string => {
    const stack = error instanceof Error ? (error.stack ?? '') : ''
    const frame = stack
        .split('\n')
        .find((l) => l.includes('/src/') && !l.includes('.spec.'))
    const text = error instanceof Error ? error.message : String(error)
    return `${(frame ?? '?').trim().replace(/^at /, '')} :: ${text.slice(0, 90)}`
}

type Run = { pairs: number; thrown: Map<string, string[]>; refused: number }

const run = (
    inputs: (codec: AnyCodec) => readonly (readonly [string, unknown])[],
): Run => {
    const out: Run = { pairs: 0, thrown: new Map(), refused: 0 }
    for (const [name, codec] of pool)
        for (const [label, stored] of inputs(codec)) {
            out.pairs++
            try {
                const result = codec.decode(stored as AttributeValue)
                if (result instanceof CodecError) out.refused++
            } catch (error) {
                const key = where(error)
                const hits = out.thrown.get(key) ?? []
                hits.push(`${name} <- ${label}`)
                out.thrown.set(key, hits)
            }
        }
    return out
}

const report = (r: Run): string[] =>
    [...r.thrown].map(
        ([k, v]) => `${k}  x${v.length}  e.g. ${v.slice(0, 2).join(' | ')}`,
    )

const unions = {
    'a union of tagged objects': discriminatedUnion('k', [
        object({ k: string('a'), x: string }),
        object({ k: string('b'), y: number }),
    ]),
    'a union of literals': union([string('a'), string('b')]),
    'a union of kinds': union([string, number]),
}

class PetRow {
    name = 'Rex'
    species = 'dog' as const
}

describe('a stored tag or key is read through its payload check', () => {
    it('refuses a tag whose payload is no string, and names the tag', () => {
        const read = refusal(() =>
            (item(pets as never) as any).decode({
                species: { S: bare() },
                name: { S: 'Rex' },
            }),
        )
        expect(read.message).toMatch(/'species' chooses the variant/)
    })

    it('refuses a literal key whose payload is no string', () => {
        refusal(() => string('cat', 'dog').decode({ S: bare() } as never))
    })

    it('refuses an item that lacks one of the tags, and names the tag', () => {
        const stored = { kind: { S: 'a' } }
        const read = readTags(stored, ['kind', 'size'])
        expect(failed(read)).toBe(true)
        expect(String(read)).toMatch(/'size' chooses the variant/)
    })

    it('keeps a tag named __proto__ as an own key of the tags that it reads', () => {
        const stored = JSON.parse('{"__proto__": {"S": "x"}}') as AttributeMap
        const read = readTags(stored, ['__proto__'])
        expect(failed(read)).toBe(false)
        expect(Object.hasOwn(read as object, '__proto__')).toBe(true)
    })

    it('refuses a stored NS and a stored BS whose payload is no array', () => {
        for (const name of ['NS', 'BS'] as const) {
            const read = expectMember(name, { [name]: 'x' } as never)
            expect(failed(read)).toBe(true)
            expect(String(read)).toMatch(/holds an array/)
        }
    })
})

describe('a value that is no attribute is refused, where it sits in a list or a map', () => {
    it('refuses a null list member, and names the position', () => {
        const read = refusal(() => array(string).decode({ L: [null] } as never))
        expect(read.message).toMatch(/at \[0\]: a stored member is null/)
    })

    it('refuses an undefined list member of an untyped read', () => {
        refusal(() => opaque.decode({ L: [undefined] } as never))
    })

    it('refuses a null list member of an untyped read, and names the position', () => {
        const read = refusal(() => opaque.decode({ L: [null] } as never))
        expect(read.message).toMatch(/at \[0\]: a stored member is null/)
    })

    it('refuses a null map member of an untyped read, and names the name', () => {
        const read = refusal(() => opaque.decode({ M: { a: null } } as never))
        expect(read.message).toMatch(/at a: a stored member is null/)
    })

    it('refuses a null map member, and names the name', () => {
        const read = refusal(() =>
            item(object({ a: string })).decode({ a: null } as never),
        )
        expect(read.message).toMatch(/at a: a stored member is null/)
    })
})

describe('a whole-item decode refuses an item that is no plain object', () => {
    const entries = {
        'an object': item(object({ name: string, species: string })),
        'a union of objects': item(
            union([object({ a: string }), object({ b: string })]),
        ),
        'a dissection': item(pets as never),
    } as Record<string, { decode: (item: never) => unknown }>

    for (const [name, codec] of Object.entries(entries)) {
        for (const stored of [undefined, null, 'text', []]) {
            it(`refuses ${JSON.stringify(stored) ?? 'undefined'} for ${name}`, () => {
                const read = refusal(() => codec.decode(stored as never))
                expect(read.message).toMatch(/an item is a plain object/)
            })
        }
    }
})

describe('a value that cannot be written refuses as a value, whatever it holds', () => {
    it('refuses a bigint at the null codec, which JSON cannot render', () => {
        refusal(() => nullValue.encode(1n as never))
    })

    it('refuses a cyclic value at the null codec, which JSON cannot render', () => {
        const owner: Record<string, unknown> = {}
        owner.self = owner
        refusal(() => nullValue.encode(owner as never))
    })
})

describe('a stored set refuses two members that read to one value', () => {
    /**
     * The model's `setImage` refuses an image that is not injective. A `Set` would merge the two
     * members, and the value read would write back as one member, so the pair disagrees.
     */
    it('refuses two numerals that read to one float, and names the two positions', () => {
        const read = refusal(() =>
            set(number).decode({ NS: ['0.1', '0.10000000000000001'] }),
        )
        expect(read.message).toMatch(
            /members 0 and 1 of this NS read to one value/,
        )
    })

    it('reads two numerals that read to two values', () => {
        const read = set(number).decode({ NS: ['0.1', '0.2'] })
        expect(read).toEqual(new Set([0.1, 0.2]))
    })

    it('names the position of the first member that is of another type than the family', () => {
        expect(faultOfSet('SS', ['a', 1])).toEqual({ fault: 'mistyped', at: 1 })
        expect(faultOfSet('BS', [new Uint8Array(1), 'a'])).toEqual({
            fault: 'mistyped',
            at: 1,
        })
    })
})

describe('a throw of a value that cannot render is a refusal, and never a TypeError', () => {
    /** What `String` says of a value with no `toString`: the failure to render, and not the throw. */
    const primitive = /Cannot convert object to primitive value/

    const throwsBare: StandardSchemaV1<Date> = {
        '~standard': {
            version: 1,
            vendor: 'handwritten',
            validate: () => {
                throw bare()
            },
        },
    }

    it('refuses at a conversion of `held`', () => {
        const converted = held(string, string, {
            encode: (_text: string): string => {
                throw bare()
            },
            decode: (text: string) => text,
        })
        expect(refusal(() => converted.encode('Rex')).message).not.toMatch(
            primitive,
        )
    })

    it('refuses at the older reader of `legacy`', () => {
        const Rate = legacy({
            current: decimal,
            older: {
                from: binary,
                decode: () => {
                    throw bare()
                },
            },
        })
        expect(refusal(() => Rate.decode({ BOOL: true })).message).not.toMatch(
            primitive,
        )
    })

    it('refuses at the fill value of a codec that throws', () => {
        const strict = refine(string, (_text): _text is string => {
            throw bare()
        })
        expect(() => fill(strict, 'x')).toThrow(CodecError)
        expect(() => fill(strict, 'x')).not.toThrow(primitive)
    })

    it('refuses at the held side that is a codec which throws', () => {
        const outer = refine(string, (_text): _text is string => {
            throw bare()
        })
        const converted = held(string, outer, {
            encode: (text: string) => text,
            decode: (text: string) => text,
        })
        expect(refusal(() => converted.encode('Rex')).message).not.toMatch(
            primitive,
        )
    })

    it('refuses at the held side that is a schema which throws', () => {
        const converted = held(string, throwsBare, {
            encode: (day: Date) => day.toISOString(),
            decode: (text) => new Date(text),
        })
        expect(
            refusal(() => converted.encode(new Date(0))).message,
        ).not.toMatch(primitive)
    })

    it('renders a value that String refuses as its JSON, and names the type of a value that has no shape', () => {
        expect(rendered(bare())).toBe('{}')
        expect(describeShape(undefined)).toBe('undefined `undefined`')
    })
})

describe('a decode of any stored value returns a value or a CodecError and throws nothing', () => {
    it('the drawn pool reaches each kind of the term language', () => {
        const kinds = new Set(pool.flatMap(([, c]) => [...kindsOf(termOf(c))]))
        const missing = allKinds.filter((k) => !kinds.has(k))
        console.log(
            `kinds reached ${kinds.size}: ${[...kinds].sort().join(', ')}; missing: ${missing.join(', ') || 'none'}`,
        )
        // a constructor never builds `alternatives`: a literal choice is a union of literals
        expect(missing).toEqual(['alternatives'])
    })

    it('a stored value that breaks a carrier is refused with a CodecError', () => {
        const r = run(() => seeds)
        console.log(`seed pairs ${r.pairs}, refused ${r.refused}`)
        console.log(report(r).join('\n'))
        expect(r.pairs).toBeGreaterThanOrEqual(1000)
        expect(report(r)).toEqual([])
    })

    it('a stored value that the codec writes is read without a throw', () => {
        const r = run((codec) => {
            const r2 = rngFrom(7)
            const out: (readonly [string, unknown])[] = []
            for (let k = 0; k < 10; k++) {
                try {
                    const written = codec.encode(
                        arbitraryOf(codec, r2, 3) as never,
                    )
                    if (!(written instanceof Error))
                        out.push(['written', written])
                } catch {
                    /* the arbitrary may refuse a codec; the encode law is not under test */
                }
            }
            return out
        })
        console.log(`written pairs ${r.pairs}, refused ${r.refused}`)
        console.log(report(r).join('\n'))
        expect(r.pairs).toBeGreaterThan(0)
        expect(report(r)).toEqual([])
    })
})

describe('a union decodes a stored value that is no attribute', () => {
    for (const [name, codec] of Object.entries(unions)) {
        it(`${name} refuses null, undefined, text and a number with a CodecError, and throws no other error`, () => {
            for (const stored of [null, undefined, 'x', 5]) {
                const read = (): unknown => codec.decode(stored as never)
                expect(read).not.toThrow()
                expect(read()).toBeInstanceOf(CodecError)
            }
        })
    }
})

describe('decode returns a value or a CodecError for every mutated row', () => {
    const rows = {
        'a tag read through its payload': item(
            discriminatedUnion('species', [
                object({ species: string('cat'), name: string }),
                object({ species: string('dog'), name: string }),
            ]),
        ),
        'a literal key read through its payload': item(
            object({ species: string('cat', 'dog'), name: string }),
        ),
        'the null codec': item(object({ nothing: nullValue })),
        'a list entry that is no attribute': item(
            object({ tags: array(string) }),
        ),
        'an untyped list entry': item(object({ anything: opaque })),
        'a set of numbers': item(object({ amounts: set(number) })),
        'a row that is no map': item(object({ name: string, age: number })),
        'a conversion of a held that throws at decode': item(
            object({
                name: held(string, string, {
                    encode: (text: string) => text,
                    decode: () => {
                        throw Object.create(null)
                    },
                    // a drawn value does not go through `decode`, which throws
                    arbitrary: () => 'Rex',
                }),
            }),
        ),
    }

    for (const [name, codec] of Object.entries(rows)) {
        it(`holds for ${name}`, () => {
            expect(() =>
                checkDecodesAreWritable(codec as never, {
                    count: 60,
                    seed: 11,
                }),
            ).not.toThrow()
        })
    }
})

describe('a decode that throws another error is reported, with the mutation that made it throw', () => {
    const Pet = item(object({ name: string, age: number }))

    it('reports a TypeError at a row that is undefined', () => {
        const careless = {
            ...Pet,
            unsafeDecode: (row: AttributeMap) => {
                if (row === undefined)
                    throw new TypeError('reading a member of undefined')
                return Pet.unsafeDecode(row)
            },
        }
        expect(() => checkDecodesAreWritable(careless, { seed: 11 })).toThrow(
            /a refusal is not a value.*\n  mutation = the row is undefined\n.*\n.*\n  threw    = TypeError: reading a member of undefined/,
        )
    })

    it('accepts a CodecError at the same row', () => {
        const careful = {
            ...Pet,
            unsafeDecode: (row: AttributeMap) => {
                if (row === undefined) throw new CodecError('no row')
                return Pet.unsafeDecode(row)
            },
        }
        expect(() =>
            checkDecodesAreWritable(careful, { seed: 11 }),
        ).not.toThrow()
    })
})

describe('a read keeps the shape of the row, in the members, the sizes and the names', () => {
    const Amounts = item(object({ amounts: set(number) }))

    it('holds for a set of numbers, whose read refuses two numerals that read to one value', () => {
        expect(() =>
            checkDecodesAreWritable(Amounts, { count: 40, seed: 11 }),
        ).not.toThrow()
    })

    /**
     * The read of a set that maps two stored members to one is no injective image, as the model's
     * `setImage` states: `{ NS: ['0.1', '0.10000000000000001'] }` is two members, and the set that it
     * reads to holds one, so the row that the set writes is another row.
     */
    it('reports a read that merges two members of a set into one', () => {
        const merging = {
            ...Amounts,
            unsafeDecode: (row: AttributeMap) => {
                // a row that is no map reaches this double too, and `decode` refuses it as a value
                const numerals = row?.amounts?.NS
                const merged =
                    numerals === undefined
                        ? row
                        : {
                              ...row,
                              amounts: {
                                  NS: numerals.filter(
                                      (one, at) =>
                                          numerals.findIndex(
                                              (other) =>
                                                  Number(other) === Number(one),
                                          ) === at,
                                  ),
                              },
                          }
                return Amounts.unsafeDecode(merged)
            },
        }
        expect(() =>
            checkDecodesAreWritable(merging, { count: 40, seed: 11 }),
        ).toThrow(
            /a read keeps the shape of the row.*\n  mutation = a duplicate member in two numeral forms, at 'amounts'\n[^]*'amounts' was \["NS",2\] and is \["NS",1\]/,
        )
    })
})

describe('the shape of a read is held at every depth, and relaxed where the term says', () => {
    it('holds for a fill below the top level, where the row lacks the name', () => {
        const Pet = item(
            object({
                petId: string,
                home: object({ city: fill(string, 'Lima') }),
            }),
        )
        expect(() =>
            checkDecodesAreWritable(Pet, { count: 60, seed: 3 }),
        ).not.toThrow()
    })

    it('holds for a fill in an object that is the element of a list', () => {
        const Pet = item(
            object({
                petId: string,
                visits: array(object({ city: fill(string, 'Lima') })),
            }),
        )
        expect(() =>
            checkDecodesAreWritable(Pet, { count: 60, seed: 3 }),
        ).not.toThrow()
    })

    /**
     * A `legacy` below an object reads the older form and writes the current form, so the member at
     * that position changes by design. The row is built by hand: the codec writes the older form of
     * `rate` for a value that it did not read, and the current form for a value that it did.
     */
    it('holds for a legacy below an object, at a row that holds the older form', () => {
        const Real = item(
            object({
                petId: string,
                home: object({
                    rate: legacy({ current: decimal, older: string }),
                }),
            }),
        )
        const read = new WeakSet<object>()
        const double = {
            ...Real,
            unsafeEncode: (value: { readonly petId: string }) =>
                read.has(value)
                    ? Real.unsafeEncode(value as never)
                    : {
                          petId: { S: value.petId },
                          home: { M: { rate: { S: '1.5' } } },
                      },
            unsafeDecode: (row: AttributeMap) => {
                const value = Real.unsafeDecode(row)
                read.add(value)
                return value
            },
        }
        expect(() =>
            checkDecodesAreWritable(double as never, { count: 20, seed: 3 }),
        ).not.toThrow()
    })
})

describe('a whole-item write', () => {
    const Pet = object({ name: string, species: string('cat', 'dog') })
    const Tagged = discriminatedUnion('kind', [
        object({ kind: string('dog'), bark: string }),
        object({ kind: string('cat'), lives: number }),
    ])

    it('refuses a value that is no plain object, as the attribute write refuses it', () => {
        expect(Pet.encode(new PetRow())).toBeInstanceOf(CodecError)
        const Either = item(union([Pet, A]))
        for (const Whole of [item(Pet), item(Tagged), Either]) {
            for (const bad of [new PetRow(), ['x'], 's', null, undefined]) {
                // the reason names the item, so a union reads no option of a value that is no item
                expect(
                    refusal(() => Whole.encode(bad as never)).message,
                ).toMatch(/^an item is a plain object of attributes/)
            }
        }
    })

    it('still writes a plain object', () => {
        expect(item(Pet).encode({ name: 'Rex', species: 'dog' })).toEqual({
            name: { S: 'Rex' },
            species: { S: 'dog' },
        })
        expect(item(Tagged).encode({ kind: 'dog', bark: 'w' })).toEqual({
            kind: { S: 'dog' },
            bark: { S: 'w' },
        })
    })
})

describe('an attribute named __proto__', () => {
    const Open = object({}, [string, optional(string)])

    it('is read as an own attribute, not dropped', () => {
        const read = opaque.decode(JSON.parse('{"M":{"__proto__":{"S":"x"}}}'))
        expect(failed(read)).toBe(false)
        expect(Object.hasOwn(read as object, '__proto__')).toBe(true)
        const open = Open.decode(JSON.parse('{"M":{"__proto__":{"S":"x"}}}'))
        expect(Object.hasOwn(open as object, '__proto__')).toBe(true)
        const whole = item(object({ a: string }, [string, optional(string)]))
        const row = whole.decode(
            JSON.parse('{"a":{"S":"x"},"__proto__":{"S":"y"}}'),
        )
        expect(Object.keys(row as object).sort()).toEqual(['__proto__', 'a'])
    })

    it('is written as an own attribute, not dropped', () => {
        const written = Open.encode(JSON.parse('{"__proto__":"x"}')) as {
            M: object
        }
        expect(Object.hasOwn(written.M, '__proto__')).toBe(true)
        const whole = item(object({ a: string }, [string, optional(string)]))
        const row = whole.encode(JSON.parse('{"a":"x","__proto__":"y"}'))
        expect(Object.keys(row as object).sort()).toEqual(['__proto__', 'a'])
    })

    it('reads back what it wrote', () => {
        const value = JSON.parse('{"__proto__":"x"}')
        const written = Open.encode(value)
        expect(failed(written)).toBe(false)
        expect(Open.decode(written as never)).toEqual(value)
    })
})

describe('the names of a held item are the attributes that hold a value', () => {
    it('leaves out a name that holds undefined', () => {
        expect([...namesOf({ a: 1, b: undefined })]).toEqual(['a'])
    })
})
