/**
 * A discriminated union is a lookup from a stored tag to one option, and a tag under a caller adapter is the stored literal on both sides.
 *
 * **The lookup table a discriminated union normalizes into, and two ways it was not a lookup.**
 *
 * `discriminatedUnion(d, options)` does not keep the option list. It reads each option's own
 * literal for the values that option answers to and writes them into a table keyed by tag,
 * then hands that table to the internal `tagged`. Every later decision — which variant encodes,
 * which variant a stored item decodes as — is one read of that table. Both defects here are
 * properties of the table rather than of the options, which is why neither showed up in a
 * round-trip test: each option round-trips perfectly on its own.
 *
 * The model states neither defect, and it no longer keys anything by a tag: there is one sum. Two
 * options answering to one tag are not separated, so `Calculus.Closed.viewsDisjoint` certifies nothing about them
 * and the union gets no certificate — `Calculus.Closed.admitsAtMostOne_of_separated` is what the
 * lookup would need and is exactly what such a pair withholds. The library built it anyway and let
 * the earlier option be overwritten. The refusal below is where the host states what the
 * certificate declines to give.
 *
 *
 * `discriminatedUnion(d, options)` and `discriminatedUnion([d], options)` are one codec.
 *
 * **The delegation is the first half of this and the stronger half.** `discriminatedUnion` is
 * `discriminatedUnion` at a one-element key set and holds no code of its own, so every one-key assertion in
 * every other spec already runs through `discriminatedUnion`'s builder: there is one implementation rather
 * than two that agree.
 *
 * What that leaves is the caller's own half — that writing the other spelling changes nothing a
 * caller can observe. That is what this file pins: the same term, the same reading on both halves,
 * the same `spec`, `discriminator` and patch, and the same *type* in both directions.
 *
 *
 * A tag is the stored literal on both sides.
 *
 * A caller's adapter over a tag field writes the caller's value as the stored literal. The variant
 * lookup keys on the stored literal, in the type and at run time, so a row that carries `'D'` reads
 * as the variant that the caller names `'dog'`, and the value that the read returns writes back to
 * the same row.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { CodecError } from '../../../Rotorise'
import type { AnyObjectCodec, SpecsOf } from '../../codec'
import {
    type Decoded,
    decimal,
    discriminatedUnion,
    exclude,
    held,
    item,
    number,
    object,
    optional,
    ref,
    refine,
    scope,
    string,
    union,
} from '../../codec'
import { termOf } from '../../denote'
import { meetOfTwo } from '../../meet'
import { slicedDissection } from '../../scopeSlice'
import { asComposed, walkAt } from '../../separation'
import type { SharedAssignments } from '../../sums'
import { dissect } from '../../sums'
import type { Itemable, Term } from '../../term'

/** The constructor with its declaration-time constraint forgotten, so the runtime can be asked. */
const declare = discriminatedUnion as unknown as (
    discriminator: string,
    options: readonly AnyObjectCodec[],
) => unknown

/** One declaration per shape the one-key specs use: strings, a numeral, and an optional field. */
const cases = [
    {
        name: 'string tags',
        d: 'type',
        options: [
            object({ type: string('CHECKUP'), petId: string, vetId: string }),
            object({ type: string('SHOT'), petId: string, vaccine: string }),
        ],
        values: [
            { type: 'CHECKUP', petId: 'p1', vetId: 'v1' },
            { type: 'SHOT', petId: 'p1', vaccine: 'rabies' },
        ],
    },
    {
        name: 'a decimal tag',
        d: 'code',
        options: [
            object({ code: decimal('1'), a: string }),
            object({ code: decimal('2'), b: string }),
        ],
        values: [
            { code: '1', a: 'x' },
            { code: '2', b: 'y' },
        ],
    },
    {
        name: 'a numeric tag',
        d: 'code',
        options: [
            object({ code: number(1), a: string }),
            object({ code: number(2), b: string }),
        ],
        values: [
            { code: 1, a: 'x' },
            { code: 2, b: 'y' },
        ],
    },
    {
        name: 'an optional field inside a variant',
        d: 'type',
        options: [
            object({ type: string('A'), a: string, note: optional(string) }),
            object({ type: string('B'), b: string }),
        ],
        values: [
            { type: 'A', a: 'x' },
            { type: 'A', a: 'x', note: 'n' },
            { type: 'B', b: 'y' },
        ],
    },
] as const

/**
 * The table's declarations differ in shape, so the loop reads both codecs through one structural
 * type. The *precise* type identity is the claim of the last test in this file, where the two calls
 * are written out and `tsc` checks each against the other.
 */
type Swappable = {
    readonly def: Term
    readonly encode: (value: never) => unknown
    readonly decode: (attribute: never) => unknown
    readonly unsafeEncode: (value: never) => never
} & Itemable<{
    readonly encode: (item: never) => unknown
    readonly encodePartial: (patch: never) => unknown
    readonly discriminator: string
    readonly spec: Record<string, unknown>
}>

describe.each(cases)('$name', ({ d, options, values }) => {
    const one = discriminatedUnion(
        d as never,
        options as never,
    ) as unknown as Swappable
    const many = discriminatedUnion(
        [d] as never,
        options as never,
    ) as unknown as Swappable

    /** The term is what every other stratum reads, so two spellings of one term is the claim. */
    it('builds the same term', () => {
        expect(many.def).toEqual(one.def)
    })

    it('writes and reads every value the same way, on both halves', () => {
        for (const value of values) {
            expect(many.encode(value as never)).toEqual(
                one.encode(value as never),
            )
            const written = one.unsafeEncode(value as never)
            expect(many.decode(written)).toEqual(one.decode(written))
            expect(item(many).encode(value as never)).toEqual(
                item(one).encode(value as never),
            )
        }
    })

    it('answers the same for a value no variant carries', () => {
        const stray = { [d]: 'nothing at all' }
        expect(String(item(many).encode(stray as never))).toBe(
            String(item(one).encode(stray as never)),
        )
    })

    it('carries the same discriminator, and the same spec of each variant at each tag', () => {
        expect(item(many).discriminator).toBe(item(one).discriminator)
        expect(Object.keys(item(many).spec)).toEqual(
            Object.keys(item(one).spec),
        )
        expect(item(many).spec).toEqual(item(one).spec)
    })

    it('encodes a patch the same way', () => {
        for (const value of values) {
            const patch = { [d]: (value as Record<string, unknown>)[d] }
            expect(item(many).encodePartial(patch as never)).toEqual(
                item(one).encodePartial(patch as never),
            )
        }
    })
})

const Dog = held(string('D'), string('dog'), {
    encode: (_: 'dog') => 'D' as const,
    decode: (_: 'D') => 'dog' as const,
})

const PetUnion = discriminatedUnion('kind', [
    object({ kind: Dog, bark: string }),
    object({ kind: string('cat'), lives: number }),
])

const Pets = item(PetUnion)

describe('two options answering to the same tag', () => {
    /**
     * The table is a key written twice: the second write wins, and the first option becomes
     * unreachable. It failed later and elsewhere — `encode` of a value of the *first* variant
     * reported a required attribute of the *second* one missing, naming a field the caller had
     * never heard of.
     *
     * `union` refuses its own ambiguity where the declaration is, for the reason its docstring
     * gives: two options no value can choose between is a fact about the declaration, not about
     * any particular value. A repeated tag is more decidable than that, and was not refused.
     */
    it('is refused at the declaration', () => {
        const _wrong = () =>
            // @ts-expect-error both options answer to 'A', so a lookup reaches only one
            discriminatedUnion('type', [
                object({ type: string('A'), x: string }),
                object({ type: string('A'), y: string }),
            ])
        void _wrong
    })

    it('and the runtime refuses it too, where the declaration is', () => {
        expect(() =>
            declare('type', [
                object({ type: string('A'), x: string }),
                object({ type: string('A'), y: string }),
            ]),
        ).toThrow(/two options answer to 'type' = 'A'/)
    })

    /** The lookup keys a tag by its text, so tags at two bases that print one text are one tag. */
    it('is refused where the two tags are one text at two bases', () => {
        const _wrong = () =>
            // @ts-expect-error both options answer to '1'
            discriminatedUnion('type', [
                object({ type: number(1), x: string }),
                object({ type: decimal('1'), y: string }),
            ])
        void _wrong
        const _alsoWrong = () =>
            // @ts-expect-error both options answer to '1'
            discriminatedUnion('type', [
                object({ type: string('1'), x: string }),
                object({ type: number(1), y: string }),
            ])
        void _alsoWrong
        expect(() =>
            declare('type', [
                object({ type: number(1), x: string }),
                object({ type: decimal('1'), y: string }),
            ]),
        ).toThrow(/two options answer to 'type' = '1'/)
    })

    /**
     * **Two tests stood here and are gone, and what removed them is a premise rather than a
     * repair.** One exhibited a *partial* collision — an option covering `ACME` and `GLOBEX`
     * beside one covering `GLOBEX`, the first working at one of its own tags and shadowed at the
     * other — and the second was labelled "the feature the refusal must not take with it",
     * asserting that a multi-tag variant colliding with nothing still encodes.
     *
     * Arity one at the discriminator (`36df8e7`) makes neither expressible: a member's tag is read
     * off a required literal with exactly one alternative, so an overlap cannot be partial and
     * there is no multi-tag variant to accept. The same closure `HOpaque`'s `set []` got — a
     * witness that a case is handled is worth having exactly while the case can be written down,
     * and when the type stops admitting it the witness stops being a theorem and becomes the
     * refusal below.
     *
     * The `@ts-expect-error` on the first of them is the reason this is a deletion and not an
     * update: under arity one that annotation is satisfied by the *arity* error, not the
     * collision error it names, so the test would have gone on passing while checking something
     * else. A silent pass is worse than a missing test.
     */
    it('refuses a literal admitting several values at the discriminator', () => {
        const _wrong = () =>
            // @ts-expect-error one option, two tags — a variant answers to exactly one
            discriminatedUnion('carrierId', [
                object({ carrierId: string('ACME', 'GLOBEX'), at: string }),
                object({ carrierId: string('LOCAL'), depot: string }),
            ])
        void _wrong
    })

    it('and the runtime refuses it too, where the declaration is', () => {
        expect(() =>
            declare('carrierId', [
                object({ carrierId: string('ACME', 'GLOBEX'), at: string }),
                object({ carrierId: string('LOCAL'), depot: string }),
            ]),
        ).toThrow(
            /'carrierId' names 2 values at one option \(ACME, GLOBEX\), and a variant answers to exactly one tag/,
        )
    })
})

describe('a stored tag that names a member of Object.prototype', () => {
    const visit = discriminatedUnion('type', [
        object({ type: string('CHECKUP'), petId: string }),
        object({ type: string('SHOT'), vaccine: string }),
    ])
    const stored = (tag: string) => ({
        M: { type: { S: tag }, petId: { S: 'p' } },
    })

    /**
     * The table was a plain object, so the lookup inherited. A stored discriminator of `toString`
     * returned `Object.prototype.toString` — truthy, so the "not a variant" branch never ran — and
     * the caller got `TypeError: variant.decode is not a function`.
     *
     * Reachable from data this library does not control: the tag is read off the stored item. And
     * a raw `TypeError` is the one thing every other failure here is careful not to be — the
     * library's contract is that what a caller has to handle is a `CodecError`.
     *
     * **The class of defect is gone rather than guarded now, and the message says so.** A
     * dissection's term is a union, so decoding resolves by structural admission — the names the
     * item carries, then the literal at each — and reaches no lookup keyed by attacker-controlled
     * text. The rule this pins is the one it always pinned: a stored tag naming a member of
     * `Object.prototype` is a `CodecError` and never a `TypeError`. What moved is which sentence
     * the caller reads, because there is no table to miss.
     */
    it.each(['toString', 'constructor', '__proto__', 'valueOf'])(
        'decodes to a CodecError, not a TypeError, at %s',
        (tag) => {
            const result = visit.decode(stored(tag))
            expect(result).toBeInstanceOf(CodecError)
            expect(result).not.toBeInstanceOf(TypeError)
            expect((result as CodecError).reason).toMatch(/no option admits/)
        },
    )

    it('reports the same on the writing half', () => {
        const write = visit.encode as unknown as (v: unknown) => unknown
        expect(write({ type: 'toString', petId: 'p' })).toBeInstanceOf(
            CodecError,
        )
    })

    /** An ordinary unknown tag was always reported properly, and still is. */
    it('leaves an ordinary unknown tag alone', () => {
        const result = visit.decode(stored('NOPE'))
        expect(result).toBeInstanceOf(CodecError)
        expect((result as CodecError).reason).toMatch(/no option admits/)
    })

    /** And the variants that exist still resolve. */
    it('still decodes a real variant', () => {
        expect(visit.decode(stored('CHECKUP'))).toEqual({
            type: 'CHECKUP',
            petId: 'p',
        })
    })
})

describe('a stored item whose discriminator the reader cannot read', () => {
    const visit = item(
        discriminatedUnion('kind', [
            object({ kind: string('DOG'), petId: string }),
            object({ kind: string('CAT'), petId: string }),
        ]),
    )

    /**
     * An absent tag chooses no variant. The text names the discriminator and says that the item has
     * no such attribute, which is a different fact from a tag in the wrong member: both sentences
     * hold "chooses the variant", so a pattern on those words alone cannot tell them apart.
     */
    it('refuses an item with no discriminator, and says the attribute is absent', () => {
        const result = visit.decode({ petId: { S: 'p' } })
        expect(result).toBeInstanceOf(CodecError)
        expect((result as CodecError).message).toMatch(
            /'kind' chooses the variant and the item has no such attribute/,
        )
    })

    /** A tag is read as a text, so a member other than `S` and `N` carries none. */
    it('refuses a discriminator carried as BOOL, and names S and N', () => {
        const result = visit.decode({
            kind: { BOOL: true },
            petId: { S: 'p' },
        })
        expect(result).toBeInstanceOf(CodecError)
        expect((result as CodecError).message).toMatch(
            /'kind' chooses the variant, so it must be carried as 'S' or 'N', not 'BOOL'/,
        )
    })
})

describe('a tag declared through a ref', () => {
    // a ref that a scope binds denotes the term of its entry, so the tag behind it is the tag: the
    // model reads the printed body, and the table reads the same literal
    const checkup = string('CHECKUP')
    const viaThunk = discriminatedUnion('type', [
        object({
            type: scope({ At: ref('Tag'), Tag: checkup }).At,
            petId: string,
        }),
        object({ type: string('SHOT'), vaccine: string }),
    ])

    it('keys the variant by the literal that the ref resolves to', () => {
        expect(
            viaThunk.decode({
                M: { type: { S: 'CHECKUP' }, petId: { S: 'p' } },
            }),
        ).toEqual({ type: 'CHECKUP', petId: 'p' })
        expect(viaThunk.encode({ type: 'CHECKUP', petId: 'p' })).toEqual({
            M: { type: { S: 'CHECKUP' }, petId: { S: 'p' } },
        })
    })

    it('keys a dissection the same way', () => {
        const pet = string('pet')
        const byKind = discriminatedUnion(
            ['kind'],
            [
                object({
                    kind: scope({ At: ref('Kind'), Kind: pet }).At,
                    toy: string,
                }),
                object({ kind: string('food'), gram: string }),
            ],
        )
        expect(
            byKind.decode({ M: { kind: { S: 'pet' }, toy: { S: 't' } } }),
        ).toEqual({ kind: 'pet', toy: 't' })
    })
})

/**
 * The store holds a number tag in its normal text, and JS spells some numbers with an exponent:
 * `String(1e21)` is '1e+21'. The write keys the tag by the stored text, as the read does.
 */
describe('a number tag that JS spells with an exponent', () => {
    const Litter = discriminatedUnion('size', [
        object({ size: number(1e21), name: string }),
        object({ size: number(1e-7), name: string }),
    ])

    it('writes the variant that the read of the same item reaches', () => {
        const stored = {
            size: { N: '1000000000000000000000' },
            name: { S: 'Rex' },
        }
        const read = item(Litter).decode(stored)
        expect(read).toEqual({ size: 1e21, name: 'Rex' })
        expect(item(Litter).encode({ size: 1e21, name: 'Rex' })).toEqual(stored)
        expect(item(Litter).encode({ size: 1e-7, name: 'Rex' })).toEqual({
            size: { N: '0.0000001' },
            name: { S: 'Rex' },
        })
    })
})

describe('a tag read through a refinement and one adapter, as the model reads a pin', () => {
    /**
     * `Calculus.pinOfG` reads through each `refine`, then through one `held`. A refined tag stores the
     * literal under the refinement, so the lookup keys the option by that literal, and the refinement
     * refuses the values that the predicate refuses after the lookup.
     */
    it('keys an option by the literal under a refinement', () => {
        const isDog = (v: string): v is 'DOG' => v === 'DOG'
        const Pets = item(
            declare('kind', [
                object({ kind: refine(string('DOG'), isDog), name: string }),
                object({ kind: string('CAT'), lives: number }),
            ]) as never,
        ) as unknown as { decode: (stored: unknown) => unknown }
        expect(Pets.decode({ kind: { S: 'DOG' }, name: { S: 'Rex' } })).toEqual(
            { kind: 'DOG', name: 'Rex' },
        )
        expect(Pets.decode({ kind: { S: 'CAT' }, lives: { N: '9' } })).toEqual({
            kind: 'CAT',
            lives: 9,
        })
    })
})

describe('a refusal of two options that answer to one tag', () => {
    const first = object({ type: string('A'), x: string })
    const other = object({ type: string('B'), y: string })
    const second = object({ type: string('A'), z: string })

    it('names the two options and the tag at the run time, because the caller finds the option by its place', () => {
        expect(() => declare('type', [first, other, second])).toThrow(
            /two options answer to 'type' = 'A' \(options 0 and 2\)/,
        )
    })

    it('names the place of each option, where the first of the two is not the first option', () => {
        expect(() => declare('type', [other, first, second])).toThrow(
            /two options answer to 'type' = 'A' \(options 1 and 2\)/,
        )
    })

    it('names the two options and the tag in the type, as the run time does', () => {
        expectTypeOf<
            SharedAssignments<
                SpecsOf<[typeof first, typeof other, typeof second]>,
                ['type']
            >
        >().toEqualTypeOf<"options 0 and 2 ('type' = 'A')">()
    })
})

describe('a tag that is a union of literals at an adapter', () => {
    it('is refused with the rule that a variant answers to one tag, for a union of number literals', () => {
        expect(() =>
            declare('k', [
                object({ k: union([number(1), number(2)]), a: string }),
                object({ k: number(3), b: string }),
            ]),
        ).toThrow(
            /'k' names 2 values at one option \(1, 2\), and a variant answers to exactly one tag/,
        )
    })

    it('is refused with the rule that a variant answers to one tag, for a union of decimal literals', () => {
        expect(() =>
            declare('k', [
                object({ k: union([decimal('1'), decimal('2')]), a: string }),
                object({ k: decimal('3'), b: string }),
            ]),
        ).toThrow(
            /'k' names 2 values at one option \(1, 2\), and a variant answers to exactly one tag/,
        )
    })

    it('counts each literal of each option, where an option holds several', () => {
        // `union([string('a', 'b'), number(1)])` splices into one literal for each option, so the
        // option of several literals is the one that an adapter keeps whole
        const Either = held(string('a', 'b'), string, {
            encode: (text): 'a' | 'b' => (text === 'a' ? 'a' : 'b'),
            decode: (stored) => stored,
        })
        expect(() =>
            declare('k', [
                object({
                    k: union([Either, number(1)]),
                    a: string,
                }),
                object({ k: number(3), b: string }),
            ]),
        ).toThrow(
            /'k' names 3 values at one option \(a, b, 1\), and a variant answers to exactly one tag/,
        )
    })

    it('stays a refusal for a union of one number literal, because the union pins no literal', () => {
        expect(() =>
            declare('k', [
                object({ k: union([number(1)]), a: string }),
                object({ k: number(3), b: string }),
            ]),
        ).toThrow(CodecError)
    })
})

/**
 * **The swap is a type fact, not only a runtime one.**
 *
 * `discriminatedUnion` at a one-element key set resolves to the type `discriminatedUnion` returns, so each is
 * assignable to the other. A caller replacing one call with the other rewrites no annotation, and
 * `tsc` is what checks this: the two bindings below are the assertion.
 */
describe('the two spellings have one type', () => {
    it('is assignable in both directions', () => {
        const options = [
            object({ type: string('CHECKUP'), petId: string }),
            object({ type: string('SHOT'), vaccine: string }),
        ] as const
        const one = discriminatedUnion('type', options)
        const many = discriminatedUnion(['type'], options)

        const there: typeof one = many
        const back: typeof many = one
        expect(there.def).toEqual(back.def)
    })
})

describe('a tag under a caller adapter', () => {
    it('keys the variant by the stored literal in the type', () => {
        void Pets.spec.D
        // @ts-expect-error the caller's value is no key of the spec
        void Pets.spec.dog
        expect(Object.keys(Pets.spec).sort()).toEqual(['D', 'cat'])
    })

    it('reads the stored row as the variant, and writes the read back to the row', () => {
        const row = { kind: { S: 'D' }, bark: { S: 'woof' } }
        const read = Pets.unsafeDecode(row)
        expect(read).toEqual({ kind: 'dog', bark: 'woof' })
        expect(Pets.unsafeEncode(read)).toEqual(row)
        expect(Pets.unsafeEncodePartial({ kind: 'dog' })).toEqual({
            kind: { S: 'D' },
        })
    })

    it('picks the variant of a plain tag beside it', () => {
        const cat = { kind: 'cat', lives: 9 } as const
        const row = Pets.unsafeEncode(cat)
        expect(row).toEqual({ kind: { S: 'cat' }, lives: { N: '9' } })
        expect(Pets.unsafeDecode(row)).toEqual(cat)
    })

    it('names every variant for a tag that no variant carries, because a member that does not admit the value is no refusal of an adapter', () => {
        const refused = Pets.encode({ kind: 'bird' } as never)
        expect(refused).toBeInstanceOf(CodecError)
        expect((refused as CodecError).message).toMatch(/cat/)
        expect((refused as CodecError).message).toMatch(/'D'/)
    })

    it('answers a plain key by the variants that carry it, and not by the literal of a member that holds an adapter at another key', () => {
        const Sized = item(
            discriminatedUnion(['kind', 'size'], [
                object({ kind: Dog, size: string('small'), bark: string }),
                object({
                    kind: string('cat'),
                    size: string('large'),
                    lives: number,
                }),
            ] as never) as never,
        ) as unknown as { encode: (value: unknown) => unknown }
        const refused = Sized.encode({ kind: 'cat', size: 'huge', lives: 9 })
        expect(refused).toBeInstanceOf(CodecError)
        expect((refused as CodecError).message).toMatch(/large/)
    })

    it('keeps the path of the tag where several adapters refuse it', () => {
        const only = (tag: string, text: 'D' | 'C') =>
            held(string(text), string, {
                encode: (v: string) =>
                    v === tag ? text : new CodecError(`only ${tag}`),
                decode: () => tag,
            })
        const Two = item(
            discriminatedUnion('kind', [
                object({ kind: only('dog', 'D'), bark: string }),
                object({ kind: only('cat', 'C'), lives: number }),
            ] as never),
        ) as unknown as { encode: (value: unknown) => unknown }
        const refused = Two.encode({ kind: 'dgo', bark: 'woof' }) as CodecError
        expect(refused).toBeInstanceOf(CodecError)
        expect(refused.path).toEqual(['kind'])
        expect(refused.reason).toContain('each option that refuses it')
    })
})

describe('a number tag under a caller adapter', () => {
    it('is refused at construction, because a number is an adapter and a tag is read through one', () => {
        const One = held(number(1), string('one'), {
            encode: (_: 'one') => 1 as const,
            decode: (_: 1) => 'one' as const,
        })
        expect(() =>
            item(
                // @ts-expect-error the tag is a number under the adapter of a caller, which names no key
                discriminatedUnion('size', [
                    object({ size: One, pups: string }),
                    object({ size: number(2), pups: string, extra: number }),
                ]),
            ),
        ).toThrow(/every option must name 'size' with a literal/)
    })
})

describe('a slice of a tag under a caller adapter', () => {
    const NotCats = exclude(PetUnion, object({ kind: string('cat') }))

    it('keeps the variant that the stored literal selects, in the type and at run time', () => {
        expectTypeOf<Decoded<typeof NotCats>>().toEqualTypeOf<{
            readonly kind: 'dog'
            readonly bark: string
        }>()
        const row = { M: { kind: { S: 'D' }, bark: { S: 'woof' } } }
        expect(NotCats.unsafeDecode(row)).toEqual({ kind: 'dog', bark: 'woof' })
        expect(NotCats.unsafeEncode({ kind: 'dog', bark: 'woof' })).toEqual(row)
    })
})

describe('a keyed union with two options under one assignment', () => {
    const left = object({ k: string('a'), a: string })
    const right = object({ k: string('a'), b: number })
    const refusal = /two options answer to 'k' = 'a' \(options 0 and 1\)/
    const dissected = dissect as unknown as (
        keys: readonly string[],
        options: readonly unknown[],
    ) => unknown

    /**
     * A keyed union builds its index where it is built, so the caller that declares two options
     * under one assignment finds the refusal at the declaration, and no later `encode`, `decode`,
     * or key operation reads a refusal of the index.
     */
    it('is refused at construction, through dissect and through a scope', () => {
        expect(() => dissected(['k'], [left, right])).toThrow(refusal)
        expect(() =>
            scope({
                A: left,
                B: right,
                U: dissected(['k'], [ref('A'), ref('B')]),
            } as never),
        ).toThrow(refusal)
    })

    /**
     * The slice of a keyed union and the meet of a keyed union build the index of the result. The
     * slice throws the refusal, where it builds a codec. The meet at the term gives the refusal as a
     * value, so no throw crosses the walk of the meet.
     */
    it('is refused at construction, through the slice and through the meet', () => {
        const options = [left, right].map(termOf)
        expect(() =>
            slicedDissection(['k'], options, object({}), true),
        ).toThrow(refusal)
        const keyed = Object.freeze({
            kind: 'union' as const,
            options,
            keys: ['k'],
        })
        const met = meetOfTwo(
            keyed,
            termOf(object({ a: string })),
            walkAt(asComposed, 'relation'),
        )
        expect(met).toBeInstanceOf(CodecError)
        expect(String(met)).toMatch(refusal)
    })
})
