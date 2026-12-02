/**
 * The property harness: a check that runs no case is no green run, the generator draws what a codec carries, and a counterexample shrinks to the part that fails.
 *
 * A check that runs no case is no green run.
 *
 * Each generated check reads a count. A count is a positive integer. Zero, a negative count and
 * `NaN` run no case, and a fraction is no whole number of cases, so the check refuses the count
 * and says why.
 *
 *
 * The comparator the property harness runs on.
 *
 * It exists because a comparator that walks own enumerable keys reports every `Set` as equal to
 * every other — a `Set` has none — and {@link unknown} decodes `SS`/`NS`/`BS` into one.
 * A round-trip check using such a comparator passes whatever the codec does to a native set.
 *
 *
 * `firstDifference` names the first place where two values differ, depth first, as a path.
 *
 *
 * The generator draws what a codec carries, and a failure of a law is reported as a failure of the law.
 *
 * `arbitraryOf` derives a value from the term. A `held` is read through the pair, a list stops at the
 * size bound, and a shrink goes only where the pair maps both ways.
 *
 *
 * Shrinking: reducing a counterexample to the part that actually fails.
 *
 * A generated `Listing` has forty attributes. Without this, a failure prints all forty and leaves you
 * to find the one that matters.
 *
 *
 * A value that no codec states shrinks by its own shape. `shrinkOf` reaches that case for an `opaque`
 * codec, and for a `held` codec whose held side is opaque sugar.
 *
 *
 * `copied` gives a value that shares no object with the original, so a later write to the copy leaves
 * the original as it was.
 *
 *
 * Every kind of codec can be generated from its definition alone.
 *
 * The codecs no longer carry arbitraries; `arbitraryOf` and `shrinkOf` build from the `Term`
 * instead, which is what keeps a property-testing harness out of the production bundle. That is 19
 * branches of dispatch, and a kind nobody covers here is one that throws the first time somebody
 * property-tests it.
 *
 * This replaced an equivalence test: while both implementations existed, it asserted they produced
 * the same values from the same seed. They agreed, the baked-in ones were deleted, and what is
 * worth keeping is coverage and determinism.
 */

import { isDeepStrictEqual } from 'node:util'
import { describe, expect, it } from 'vitest'
import type { Attribute } from '../../attribute'
import { DynamoNumber } from '../../attribute'
import type { AnyCodec, Rng } from '../../codec'
import {
    type AttributeCodec,
    array,
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    held,
    item,
    legacy,
    list,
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
    string,
    union,
} from '../../codec'
import { native } from '../../native'
import { failed } from '../../result'
import { kindName } from '../../term'
import {
    arbitraryOf,
    checkAgainst,
    checkDecodesAreWritable,
    checkEncodePaths,
    checkEquivalent,
    checkIso,
    checkRoundTrip,
    firstDifference,
    rngFrom,
    shrinkOf,
    structuralEquals,
} from '../../testing'
import { copied, copiedPerRead } from '../../value'

const Pet = item(object({ petId: string, age: number }))

const Named = string

const reference = { marshall: () => ({}) }

const identity = {
    encode: (value: unknown) => value,
    decode: (held: unknown) => held,
}

const checks = {
    checkRoundTrip: (count: number) => checkRoundTrip(Pet, { count }),
    checkDecodesAreWritable: (count: number) =>
        checkDecodesAreWritable(Pet, { count }),
    checkEncodePaths: (count: number) =>
        checkEncodePaths(Pet as never, { count } as never),
    checkEquivalent: (count: number) =>
        checkEquivalent(Pet as never, Pet as never, { count }),
    checkIso: (count: number) =>
        checkIso(Named, identity as never, { count } as never),
    checkAgainst: (count: number) =>
        checkAgainst(Pet, reference as never, { count }),
} as const

const cases: [string, unknown, unknown, boolean][] = [
    ['equal sets', new Set([1, 2]), new Set([2, 1]), true],
    ['different sets', new Set([1, 2]), new Set([9]), false],
    ['sets of different size', new Set([1]), new Set([1, 2]), false],
    ['sets of objects', new Set([{ a: 1 }]), new Set([{ a: 1 }]), true],
    ['equal maps', new Map([['a', 1]]), new Map([['a', 1]]), true],
    ['different maps', new Map([['a', 1]]), new Map([['a', 2]]), false],
    ['equal dates', new Date(0), new Date(0), true],
    ['different dates', new Date(0), new Date(1), false],
    ['equal bytes', Uint8Array.from([1, 2]), Uint8Array.from([1, 2]), true],
    ['different bytes', Uint8Array.from([1]), Uint8Array.from([2]), false],
    [
        'nested objects',
        { a: { b: [1, { c: 2 }] } },
        { a: { b: [1, { c: 2 }] } },
        true,
    ],
    ['missing key', { a: 1 }, { b: 1 }, false],
    ['extra key', { a: 1 }, { a: 1, b: 2 }, false],
    ['undefined vs absent', { a: undefined }, {}, false],
    ['null vs undefined', null, undefined, false],
    ['NaN is NaN', Number.NaN, Number.NaN, true],
    ['zero signs differ', 0, -0, false],
    ['array vs object', [1], { 0: 1 }, false],
]

/** A string adapter whose write refuses a long string. */
const shortOnly = () =>
    held(string, string, {
        encode: (value: string) =>
            value.length > 1 ? new CodecError('long') : value,
        decode: (value: string) => value,
    })

/**
 * The arbitrary and the shrinker, named once because three codecs here state the same two.
 *
 * They were read back off the first codec — `truncating.arbitrary` — until `arbitrary` and `shrink`
 * left the codec object. A caller states an arbitrary, the term carries it, and nothing reads it
 * back off the pair, so the way to share one is to name it.
 */
const someTruncatable = (rng: Rng) =>
    'abcdefgh'.slice(0, 1 + Math.floor(rng() * 8))

const shrinkTruncatable = (value: string): readonly string[] =>
    value === ''
        ? []
        : [
              '',
              value.slice(0, Math.floor(value.length / 2)),
              value.slice(0, -1),
          ].filter((x) => x !== value)

/**
 * Round-trips only strings of three characters or fewer.
 *
 * An adapter over `string` whose read half truncates, so the pair is partial and the derived
 * arbitrary would offer values it never makes. That is why the arbitrary and the shrinker are stated here.
 */
const truncating: AttributeCodec<string, Attribute<'S'>> = held(
    string,
    string,
    {
        encode: (value: string) => value,
        decode: (held) => held.slice(0, 3),
        arbitrary: someTruncatable,
        shrink: shrinkTruncatable,
    },
)

/**
 * Same, but empty throws — a *different* failure mode that shrinking must not drift into.
 *
 * Built from the term rather than through a constructor, because no constructor reaches this
 * shape any more. An adapter contains a throw and reports it as a refusal, which is the whole
 * point of `held`'s backstop, so an adapter cannot state "a bug that is not a decoding failure".
 * The `custom` term is the one definition that lets a throw escape, and it stays for
 * `unresolvedAt`. The rule under test is about the shrinker and not about either constructor.
 */
const truncatingButEmptyThrows: AttributeCodec<string, Attribute<'S'>> = held(
    string,
    string,
    {
        encode: (value: string) => value,
        arbitrary: someTruncatable,
        shrink: shrinkTruncatable,
        decode: (carried) => {
            // a *refusal* at the empty string, which is a different failure from the round-trip
            // mismatch the run is shrinking. The throwing form went with `custom`; an adapter
            // contains a throw and reports it as a refusal, so the two failures are still two
            if (carried === '')
                return new CodecError('a different bug entirely')
            return carried.slice(0, 3)
        },
    },
)

const messageOf = (run: () => void) => {
    try {
        run()
    } catch (error) {
        return String((error as Error).message)
    }
    throw new Error('expected a counterexample, found none')
}

const anything = opaque('lossy')

const isTag = (v: string): v is `t-${string}` => v.startsWith('t-')

const codecs: readonly (readonly [string, AnyCodec])[] = [
    ['string', string],
    ['literal', string('A', 'B', 'C')],
    ['literal(one)', string('ONLY')],
    ['decimal', decimal],
    ['number', number],
    ['literal(N)', number(0, 1, 2)],
    ['boolean', boolean],
    ['null', nullValue],
    ['binary', binary],
    ['opaque', opaque],
    ['set', set(string)],
    ['array', array(string)],
    ['list', list(string, number)],
    ['open object', object([string, optional(decimal)])],
    ['map', object({ a: string, b: number })],
    ['nullable', nullable(string)],
    ['legacy', legacy({ current: decimal, older: string })],
    ['refine', refine(string, isTag, { arbitrary: () => 't-x' as const })],
    [
        'item',
        object({
            TAG: string('PET'),
            id: string,
            name: optional(string),
        }),
    ],
    [
        'tagged',
        discriminatedUnion('type', [
            object({ type: string('CHECKUP'), petId: string }),
            object({
                type: string('SHOT'),
                petId: string,
                vaccine: string,
            }),
        ]),
    ],
    [
        'untagged',
        union([
            object({ petId: string, price: decimal }),
            object({ petIds: array(string) }),
        ]),
    ],
]

describe('a check with a count that is no whole number of one or more cases', () => {
    const refused =
        /is not a whole number of one or more cases; give a count of one or more whole cases/
    for (const [name, run] of Object.entries(checks)) {
        for (const [what, count] of [
            ['zero', 0],
            ['a negative count', -1],
            ['NaN', Number.NaN],
        ] as const)
            it(`${name} refuses ${what}, because it would test nothing`, () => {
                expect(() => run(count)).toThrow(refused)
            })
        for (const [what, count] of [
            ['a fraction below one', 0.5],
            ['a fraction above one', 1.5],
        ] as const)
            it(`${name} refuses ${what}, because a count is a whole number of cases`, () => {
                expect(() => run(count)).toThrow(refused)
            })
    }

    it('names the count that it refused', () => {
        expect(() => checkRoundTrip(Pet, { count: 0 })).toThrow(
            /^a count of 0 is not a whole number/,
        )
        expect(() => checkRoundTrip(Pet, { count: Number.NaN })).toThrow(
            /^a count of NaN is not a whole number/,
        )
    })
})

describe('structuralEquals', () => {
    for (const [name, a, b, expected] of cases) {
        it(`${expected ? 'equates' : 'separates'} ${name}`, () => {
            expect(structuralEquals(a, b)).toBe(expected)
        })
    }

    it('agrees with node:util.isDeepStrictEqual on every case', () => {
        for (const [name, a, b] of cases) {
            expect([name, structuralEquals(a, b)]).toEqual([
                name,
                isDeepStrictEqual(a, b),
            ])
        }
    })
})

describe('the first difference of two values', () => {
    it('is the position of the first element that differs, in arrays of one length', () => {
        expect(firstDifference([1, [2, 3]], [1, [2, 4]])).toEqual({
            path: [1, 1],
            ours: 3,
            theirs: 4,
        })
    })

    it('is the array itself, where the arrays hold two lengths', () => {
        expect(firstDifference([1], [1, 2])).toEqual({
            path: [],
            ours: [1],
            theirs: [1, 2],
        })
    })

    it('is the object itself, where only a key that holds undefined differs', () => {
        const ours = { a: undefined }
        const theirs = {}
        expect(firstDifference(ours, theirs)).toEqual({
            path: [],
            ours,
            theirs,
        })
    })
})

describe('a native marshaller of any configuration generates what it reads', () => {
    it('passes the round trip where the read gives back a DynamoNumber', () => {
        const exact = native(
            {},
            { readNumber: (digits) => DynamoNumber.from(digits) },
        )
        expect(() =>
            checkRoundTrip(item(object({ x: exact })) as never, { count: 100 }),
        ).not.toThrow()
    })

    it('passes the round trip of the default marshaller', () => {
        expect(() =>
            checkRoundTrip(item(object({ x: native })) as never, {
                count: 100,
            }),
        ).not.toThrow()
    })
})

describe('a held shrinks only through a pair that maps both ways', () => {
    it('reports the counterexample as a failure of the codec, where the write refuses the draw', () => {
        const run = () =>
            checkRoundTrip(item(object({ x: shortOnly() })) as never)
        expect(run).toThrow(CodecError)
        expect(run).toThrow(/unsafeDecode\(unsafeEncode\(x\)\) threw/)
    })
})

describe('a list stops at the size bound, so a recursion through a list ends', () => {
    const { Tree } = scope({ Tree: array(ref('Tree')) }) as unknown as {
        Tree: AnyCodec
    }
    const depth = (value: unknown): number =>
        Array.isArray(value) ? 1 + Math.max(0, ...value.map(depth)) : 0

    it('keeps the nesting of a draw within the bound, for a thousand seeds', () => {
        let deepest = 0
        for (let seed = 0; seed < 1000; seed++)
            deepest = Math.max(
                deepest,
                depth(arbitraryOf(Tree, rngFrom(seed), 4)),
            )
        expect(deepest).toBeLessThanOrEqual(5)
    })

    it('passes the round trip of an item that holds the recursion', () => {
        expect(() =>
            checkRoundTrip(item(object({ t: Tree })) as never),
        ).not.toThrow()
    })
})

describe('a value is attributed to the read of the pair by one condition', () => {
    it('reports (C) where the codec refuses a value that refine handed back as it was', () => {
        expect(() =>
            checkDecodesAreWritable(
                item(object({ x: shortOnly() })) as never,
                { refine: (value: unknown) => value } as never,
            ),
        ).toThrow(/\(C\) fails/)
    })

    it('does not report (C) where refine repaired the value into another one', () => {
        expect(() =>
            checkDecodesAreWritable(
                item(object({ x: shortOnly() })) as never,
                {
                    refine: (value: { x: string }) => ({ x: `${value.x}!` }),
                } as never,
            ),
        ).not.toThrow()
    })

    it('draws a declared field named __proto__ as an own key, which the encode then writes', () => {
        const Odd = object({ ['__proto__']: string } as never)
        const drawn = arbitraryOf(Odd as never, rngFrom(1), 3)
        expect(Object.hasOwn(drawn as object, '__proto__')).toBe(true)
        const write = (Odd as unknown as { encode: (v: unknown) => unknown })
            .encode
        expect(failed(write(drawn))).toBe(false)
    })
})

describe('shrinking', () => {
    it('reduces every attribute that is not the cause', () => {
        const Broken = item(
            object({
                a: string,
                b: string,
                c: optional(truncating),
            }),
        )

        const message = messageOf(() =>
            checkRoundTrip(Broken, { count: 200, seed: 1 }),
        )

        // the irrelevant attributes are gone or emptied...
        expect(message).toMatch(/"a":""/)
        expect(message).toMatch(/"b":""/)
        // ...and what remains is the shortest string that still fails: four characters
        const minimal = message.match(/"c":"([^"]*)"/)?.[1]
        expect(minimal).toHaveLength(4)
        expect(message).toMatch(/shrunk in \d+ steps? from/)
    })

    it('keeps the failing attribute rather than dropping it', () => {
        // `c` is optional, so dropping it would "fix" the failure — shrinking must not take that
        const Broken = item(
            object({
                a: string,
                c: optional(truncating),
            }),
        )
        const message = messageOf(() =>
            checkRoundTrip(Broken, { count: 200, seed: 2 }),
        )
        expect(message).toMatch(/"c":/)
    })

    it('will not trade the failure it found for a different one', () => {
        const Broken = item(
            object({
                c: truncatingButEmptyThrows,
            }),
        )

        const message = messageOf(() =>
            checkRoundTrip(Broken, { count: 200, seed: 3 }),
        )

        // `''` is the smallest candidate and it throws — a different bug, so it is refused
        expect(message).toMatch(/!== x/)
        expect(message).not.toMatch(/a different bug entirely/)
        expect(message).not.toMatch(/"c":""/)
    })

    it('reports the seed, so a counterexample reproduces', () => {
        const Broken = item(object({ c: truncating }))
        expect(messageOf(() => checkRoundTrip(Broken, { seed: 4242 }))).toMatch(
            /with seed 4242/,
        )
    })

    /**
     * Declared without a `shrink` rather than spread over one and overridden.
     *
     * This used to read `{ ...truncating, shrink: undefined }`, which worked because the field
     * beside the definition won over the definition. It does not any more: a codec's generation is
     * read from the term, so a spread that contradicts the term is a codec saying two things. The
     * rule under test is unchanged — with nothing to shrink with, the report says nothing about
     * shrinking.
     */
    it('says nothing about shrinking when the first case is already minimal', () => {
        const Broken = item(
            object({
                c: held(string, string, {
                    encode: (value: string) => value,
                    decode: (held) => held.slice(0, 3),
                    arbitrary: someTruncatable,
                }),
            }),
        )
        expect(
            messageOf(() => checkRoundTrip(Broken, { seed: 5 })),
        ).not.toMatch(/shrunk in/)
    })
})

describe('an opaque value shrinks toward a smaller value of its own shape', () => {
    it('shrinks a number toward zero, and never to a value as far from zero as the number', () => {
        expect(shrinkOf(anything, 8)).toEqual([null, 0, 4])
        expect(shrinkOf(anything, -8)).toEqual([null, 0, -4])
        expect(shrinkOf(anything, 2.5)).toEqual([null, 0, 1, 2])
    })

    it('shrinks a byte string to the empty byte string, and the empty byte string to null only', () => {
        expect(shrinkOf(anything, Uint8Array.of(1, 2))).toEqual([
            null,
            new Uint8Array(0),
        ])
        expect(shrinkOf(anything, new Uint8Array(0))).toEqual([null])
    })

    it('shrinks an object by the drop of one key', () => {
        expect(shrinkOf(anything, { a: 1, b: 2 })).toEqual([
            null,
            { b: 2 },
            { a: 1 },
        ])
    })
})

describe('structuralEquals reads a Map by its size and its entries', () => {
    it('tells two maps of one size apart, and a map from a value that is no map', () => {
        expect(structuralEquals(new Map([[1, 2]]), new Map([[1, 2]]))).toBe(
            true,
        )
        expect(
            structuralEquals(
                new Map([[1, 2]]),
                new Map([
                    [1, 2],
                    [3, 4],
                ]),
            ),
        ).toBe(false)
        expect(structuralEquals(new Map([[1, 2]]), { 1: 2 })).toBe(false)
    })
})

describe('a copy of a Map shares no object with the Map', () => {
    it('copies the keys and the values of the Map', () => {
        const key = { k: 1 }
        const value = [1, 2]
        const original = new Map<unknown, unknown>([[key, value]])
        const copy = copied(original) as Map<unknown, unknown>
        expect(copy).not.toBe(original)
        const [copiedKey, copiedValue] = [...copy][0] ?? []
        expect(copiedKey).toEqual(key)
        expect(copiedKey).not.toBe(key)
        expect(copiedValue).toEqual(value)
        expect(copiedValue).not.toBe(value)
    })
})

describe('a definition generates what the codec generated', () => {
    it.each(codecs.map(([kind, codec]) => ({ kind, codec })))(
        '$kind generates, and the same seed generates the same value',
        ({ codec }) => {
            for (const seed of [1, 7, 0x5eed, 12345]) {
                const once = arbitraryOf(codec, rngFrom(seed), 4)
                const twice = arbitraryOf(codec, rngFrom(seed), 4)
                expect(twice).toEqual(once)
                // and what it generates is something the codec can actually carry
                expect(() => codec.unsafeEncode(once as never)).not.toThrow()
            }
        },
    )

    it.each(codecs.map(([kind, codec]) => ({ kind, codec })))(
        '$kind shrinks to values it can still carry, and never to itself',
        ({ codec }) => {
            for (const seed of [1, 7, 0x5eed]) {
                const value = arbitraryOf(codec, rngFrom(seed), 4)
                for (const smaller of shrinkOf(codec, value)) {
                    // shrinking to the value itself is how a search fails to terminate
                    expect(smaller).not.toEqual(value)
                    expect(() =>
                        codec.unsafeEncode(smaller as never),
                    ).not.toThrow()
                }
            }
        },
    )

    // 19: `numeric` was removed (it was `number` with an unchecked cast, and its two call sites
    // here are now `number` and `number(0, 1, 2)`, whose kinds were already covered), and
    // `nullValue` was added, giving the `NULL` point a codec for the first time
    //
    // 17: `dunion` went. `discriminatedUnion` and `discriminatedUnion` still build a codec, and the term they
    // build is a `union` — there is one sum, and the tag table is the builder's own index rather
    // than a second kind a term can be
    //
    // PINS A FACT NO LAW HAS, deliberately: the *number* of kinds is a property of this
    // library's inventory, not of the calculus, so adding a constructor is meant to fail here
    // and be looked at. It stays as it is.
    // 16: `nullable` went the same way. It is a builder that joins the null term to its subterm
    // with a union, so the null point is one term and not a wrapper kind of its own
    //
    // 15: `array` and `tuple` became one `list`, which carries a prefix, at most one spread and a
    // suffix. Both are builders over it, and `list` says the shape neither could say
    //
    // 14: the `decimal` kind went. `dynamoNumber` is the native at the numeric base and `number`
    // and `decimal` are `held` over it, so the two carriers that used to be two ground kinds are
    // one kind under two adapters, and `held` was already counted
    it('covers every kind a codec can be', () => {
        const kinds = new Set(codecs.map(([, c]) => c.def && kindName(c.def)))
        expect(kinds.size).toBe(13)
        expect([...kinds].every(Boolean)).toBe(true)
    })
})

describe('a copy of a value shares no object with the value', () => {
    it('keeps null as null, and copies each member of a set and each value of a record', () => {
        expect(copied(null)).toBe(null)
        const member = [1]
        const set = copied(new Set([member])) as Set<unknown>
        expect([...set][0]).toEqual(member)
        expect([...set][0]).not.toBe(member)
        const inner = { n: 1 }
        const record = copied({ inner }) as { inner: unknown }
        expect(record.inner).toEqual(inner)
        expect(record.inner).not.toBe(inner)
    })

    it('copies per read a value that can be cloned, and no primitive and no null', () => {
        expect(copiedPerRead({ n: 1 })).toBe(true)
        expect(copiedPerRead(null)).toBe(false)
        expect(copiedPerRead(1)).toBe(false)
        expect(copiedPerRead(() => 1)).toBe(false)
    })
})
