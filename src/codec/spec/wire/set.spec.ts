/**
 * A set is the set of a codec that writes `S`, `N` or `B`, and its member follows from its element.
 *
 * Sets, whose member follows from their element.
 *
 * `stringSet` was fixed to `readonly string[]`, so a branded element could not survive it — a set of
 * `Price` came back as a set of `string`, and checking them again was yours to do. Which set
 * DynamoDB writes is decided by what the members are, so taking the element codec is both the more
 * general thing and the more accurate one.
 *
 * Held as a `Set`, which is what it is. An array was the earlier reading and it cost the distinction
 * that matters most here: a set and a list are given the same array, so nothing about a value said
 * which was meant — `union([set(string), array(string)])` could not be resolved, and the marshaller
 * this library mirrors reads `SS` back as a `Set` besides.
 *
 *
 * A set is the set of a codec that writes `S`, `N` or `B`, and of everything that reduces to one.
 *
 * `set(string)`, `set(number)`, `set(decimal)` and `set(binary)` are the four sets DynamoDB
 * has, spelled where the base is. `boolean` has no set, because there is no `BOOLS`.
 *
 * **Both numeric forms are first-class.** `set(number)` is what a caller who means their
 * platform's numbers means; `set(decimal)` is the host-independent one. They write the same member,
 * `NS`, and hold different things: each is the set of its own adapter, and the adapter is what
 * tells them apart. Neither is a legacy encoding path.
 *
 * **The brand rides on the element.** `set(amount)` with `amount = refine(decimal, isAmount)`
 * decodes to `ReadonlySet<Price>`: a set of a refinement is the set of that refinement, with the
 * predicate at the element. {@link SetElement} is the type and the element check of `set` is the
 * runtime one.
 */

import { describe, expect, it } from 'vitest'
import type { BS, NS, SS } from '../../attribute'
import { DynamoNumber } from '../../attribute'
import {
    array,
    binary,
    boolean,
    CodecError,
    decimal,
    held,
    item,
    legacy,
    nullable,
    number,
    object,
    orThrow,
    refine,
    set,
    string,
    union,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import { failed } from '../../result'
import { checkRoundTrip } from '../../testing'

declare const brand: unique symbol

type Price = string & { [brand]: 'amount' }

const isAmount = (v: string): v is Price =>
    v.length > 0 && Number.isFinite(Number(v)) && Number(v) >= 0

/**
 * Two predicates that decide nothing, used only to reach `set`'s refusals.
 *
 * A refinement keeps the term of its inner codec, so `set` reads the same element across it.
 * These are honest about being trivial: what is under test is the refusal, not the predicate.
 */
const isText = (value: unknown): value is string => typeof value === 'string'

const isTexts = (value: unknown): value is readonly string[] =>
    Array.isArray(value)
const isNumbers = (value: number): value is number => typeof value === 'number'

const amount = refine(decimal, isAmount, {
    describe: 'a non-negative amount',
    arbitrary: (rng) =>
        (['0', '1', '2.5', '100'] as Price[])[Math.floor(rng() * 4)] as Price,
})

describe('the member follows from the element', () => {
    it('writes NS for numbers', () => {
        expect(set(number).unsafeEncode(new Set([2, 1]))).toEqual({
            NS: ['1', '2'],
        })
    })

    it('writes BS for binary', () => {
        const encoded = set(binary).unsafeEncode(
            new Set([Uint8Array.from([1])]),
        )
        expect(Object.keys(encoded)).toEqual(['BS'])
    })

    /**
     * The refusals are reached through `refine`: the *type* gate of `set` is the attribute —
     * `S`, `N` or `B` — which is as far as a codec's type can see. So each of these
     * pins both halves at once: `@ts-expect-error` says the type declined, and the `toThrow` says
     * the runtime did too.
     */
    it('refuses an element that writes no single member', () => {
        // `nullable` writes its inner member or NULL, so it cannot be a set's element
        const maybe = refine(nullable(string), isText)
        // @ts-expect-error `nullable` writes no single member
        expect(() => set(maybe)).toThrow(CodecError)
        // @ts-expect-error and the runtime says why
        expect(() => set(maybe)).toThrow(CodecError)
    })

    it('refuses an element that is not a scalar at all', () => {
        const list = refine(array(string), isTexts)
        // @ts-expect-error an `L` is not one of the three members a set is built from
        expect(() => set(list)).toThrow(CodecError)
    })
})

describe('a set of a branded element', () => {
    const Pet = item(
        object({
            id: string,
            amounts: set(amount),
        }),
    )

    it('stores the brand as N, because that is what the element writes', () => {
        expect(
            Pet.unsafeEncode({
                id: 'w',
                amounts: new Set(['2.5', '1'] as Price[]),
            }),
        ).toEqual({ id: { S: 'w' }, amounts: { NS: ['1', '2.5'] } })
    })

    it('decodes back as the brand, not as plain strings', () => {
        const back = Pet.unsafeDecode({
            id: { S: 'w' },
            amounts: { NS: ['1', '2.5'] },
        })
        // the assertion is the type: these are Prices, checked on the way in
        const amounts: ReadonlySet<Price> = back.amounts
        expect([...amounts]).toEqual(['1', '2.5'])
    })

    it("runs the brand's predicate on every member", () => {
        expect(() =>
            Pet.unsafeDecode({ id: { S: 'w' }, amounts: { NS: ['1', '-5'] } }),
        ).toThrow(CodecError)
    })

    it('round-trips over generated values', () => {
        checkRoundTrip(Pet, { count: 200, seed: 20260826 })
    })
})

describe('what a set cannot hold', () => {
    it('refuses to write an empty one', () => {
        expect(() => set(string).unsafeEncode(new Set())).toThrow(CodecError)
        expect(() => set(number).unsafeEncode(new Set())).toThrow(CodecError)
    })

    /**
     * The read side of the same refusal, and the one that can actually be reached: DynamoDB never
     * stores an empty `SS`, so an item carrying one came from somewhere else — a migration, a
     * hand-built fixture, another writer. Decoding it used to hand back a `Set` that this codec's
     * own `encode` refuses, so an item could be read and not written back.
     */
    it('refuses to read an empty one, which its own encode would refuse', () => {
        expect(() => set(string).unsafeDecode({ SS: [] })).toThrow(CodecError)
        expect(() => set(number).unsafeDecode({ NS: [] })).toThrow(CodecError)
    })

    it('reads back a set, whatever order it arrives in', () => {
        expect(set(string).unsafeDecode({ SS: ['b', 'a'] })).toEqual(
            new Set(['a', 'b']),
        )
        expect(set(string).unsafeDecode({ SS: ['a', 'b'] })).toEqual(
            new Set(['a', 'b']),
        )
    })

    it('writes sorted, so what is stored does not depend on insertion order', () => {
        expect(set(string).unsafeEncode(new Set(['b', 'a']))).toEqual({
            SS: ['a', 'b'],
        })
    })

    /**
     * DynamoDB refuses a set that repeats a member. A `Set` compares a `Uint8Array` and a
     * `DynamoNumber` by identity, so two members with one stored form reach `encode` as two. A
     * merge would decode to a smaller set than the one written, so the codec refuses the set.
     */
    it('refuses a set whose members write one stored member, because DynamoDB refuses a repeat', () => {
        const bytes = set(binary).encode(
            new Set([Uint8Array.of(1), Uint8Array.of(1)]),
        )
        expect(bytes).toBeInstanceOf(CodecError)
        expect((bytes as CodecError).reason).toBe(
            'two members of this set write one B, and DynamoDB refuses a BS that repeats a member',
        )
        const numbers = set(dynamoNumber).encode(
            new Set([
                orThrow(DynamoNumber.from('1')),
                orThrow(DynamoNumber.from('1.0')),
            ]),
        )
        expect(numbers).toBeInstanceOf(CodecError)
        expect((numbers as CodecError).reason).toMatch(
            /refuses a NS that repeats a member/,
        )
    })

    it('reads no stored set that repeats a member, because DynamoDB writes none', () => {
        const strings = set(string).decode({ SS: ['dog', 'dog'] })
        expect(strings).toBeInstanceOf(CodecError)
        expect((strings as CodecError).reason).toMatch(
            /^DynamoDB holds no SS that repeats a member/,
        )
        const bytes = set(binary).decode({
            BS: [Uint8Array.of(1), Uint8Array.of(1)],
        })
        expect(bytes).toBeInstanceOf(CodecError)
        expect((bytes as CodecError).reason).toMatch(
            /^DynamoDB holds no BS that repeats a member/,
        )
    })
})

describe('a set at each base', () => {
    /**
     * One combinator, reached from four places. The definition records the element's *term*, and
     * it is the public base's own term — not a copy of it — which is what makes two spellings of
     * the same set compare equal and a schema pin stable.
     *
     * **Pins a fact no law has, deliberately.** Identity of the recorded element is not something
     * the laws or the equations ask for — two codecs that behave alike satisfy every law here whether or not their
     * definitions are the same object. It is asserted because `toEqual` on `def` is what schema
     * comparison rests on, and a copy would pass every behavioural test and break that. It stays.
     *
     * **`toEqual` alone stopped pinning it when the element became a term, so `toBe` says it.**
     * The element used to be a codec, whose members are functions, and `toEqual` compares a
     * function by reference — so a copied element failed the shape assertion for free. A term is
     * plain data, and a copy of `{ kind: 'prim', base: 'string' }` is `toEqual` to the original. The identity
     * claim is the one this test is for, so it is now asserted rather than obtained as a
     * side effect of comparing closures.
     */
    it('records the element term itself as the set element', () => {
        expect(set(string).def).toEqual({
            kind: 'set',
            elem: { kind: 'prim', base: 'string' },
        })
        expect((set(string).def as { elem: unknown }).elem).toBe(string.def)
        expect(set(binary).def).toEqual({
            kind: 'set',
            elem: { kind: 'prim', base: 'binary' },
        })
        // `number` and `decimal` are adapters over the one numeric base, so each set holds the
        // adapter as its element and the conversion rides there
        for (const [one, element] of [
            [set(number), number],
            [set(decimal), decimal],
        ] as const) {
            expect(one.def.kind).toBe('set')
            expect((one.def as { elem: unknown }).elem).toBe(element.def)
        }
    })

    it('encodes and decodes at the type the base holds', () => {
        const text: SS = set(string).unsafeEncode(new Set(['b', 'a']))
        expect(text).toEqual({ SS: ['a', 'b'] })
        const digits: NS = set(number).unsafeEncode(new Set([2, 1]))
        expect(digits).toEqual({ NS: ['1', '2'] })
        const exact: NS = set(decimal).unsafeEncode(new Set(['1', '2.5']))
        expect(exact).toEqual({ NS: ['1', '2.5'] })
        const bytes: BS = set(binary).unsafeEncode(
            new Set([Uint8Array.from([1])]),
        )
        expect(Object.keys(bytes)).toEqual(['BS'])
    })

    /**
     * The two numeric sets write one member and hold two different things, which is the whole
     * argument for indexing by base. A `NS` alone does not say which read it back.
     */
    it('distinguishes the two numeric sets, which the member cannot', () => {
        const wide = '123456789012345678901234567890'
        expect([...set(decimal).unsafeDecode({ NS: [wide] })]).toEqual([wide])
        // the same attribute through the host, which is what `set(number)` is for and is lossy
        expect([...set(number).unsafeDecode({ NS: ['1'] })]).toEqual([1])
    })

    /** There is no `BOOLS`, so the type declines the element and the run time refuses it. */
    it('refuses the one base that has no set', () => {
        // @ts-expect-error `boolean` writes `BOOL`, and a stored set holds `S`, `N` or `B`
        expect(() => set(boolean)).toThrow(CodecError)
    })
})

describe('a set of a literal, spelled at the base', () => {
    it('checks each member against the values the base was given', () => {
        const tags = set(string('a', 'b', 'c'))
        expect(tags.unsafeEncode(new Set(['c', 'a']))).toEqual({
            SS: ['a', 'c'],
        })
        expect(() => tags.unsafeDecode({ SS: ['z'] })).toThrow(CodecError)
    })

    it('reaches the numeric set the old surface could not narrow losslessly', () => {
        const codes = set(decimal('1', '2', '10'))
        const value = new Set(['10', '2'] as const)
        expect(codes.unsafeEncode(value)).toEqual({ NS: ['10', '2'] })
        expect(codes.unsafeDecode(codes.unsafeEncode(value))).toEqual(value)
        expect(() => codes.unsafeDecode({ NS: ['9'] })).toThrow(CodecError)
    })

    it('round-trips over generated values', () => {
        checkRoundTrip(
            item(
                object({
                    tags: set(string('a', 'b')),
                    codes: set(number(1, 2, 10)),
                }),
            ),
            { count: 100, seed: 20260901 },
        )
    })
})

/**
 * **A set of a literal names each value once, at each base.** A call of several values is a union
 * of one-value literals, and a repeated value makes a union of two options that admits one value
 * and decides no constant. `string('dog', 'dog')` refuses, so `set(string('dog', 'dog'))` refuses for
 * the same reason, and so does the set at every other base.
 */
describe('a set of a literal refuses a repeated value, at each base', () => {
    const repeated = /a literal's alternatives are distinct/
    const one = orThrow(DynamoNumber.from('1'))
    it('refuses the repeat at string', () => {
        expect(() => set(string('dog', 'dog'))).toThrow(repeated)
    })
    it('refuses the repeat at number', () => {
        expect(() => set(number(1, 1))).toThrow(repeated)
    })
    it('refuses the repeat at decimal', () => {
        expect(() => set(decimal('1', '1'))).toThrow(repeated)
    })
    it('refuses the repeat at binary, comparing the bytes', () => {
        expect(() =>
            set(binary(new Uint8Array([1]), new Uint8Array([1]))),
        ).toThrow(repeated)
    })
    it('refuses the repeat at dynamoNumber', () => {
        expect(() => set(dynamoNumber(one, one))).toThrow(repeated)
    })

    it('builds the set of two distinct values, as the literal builds them', () => {
        const kinds = set(string('dog', 'cat'))
        expect(failed(kinds.decode({ SS: ['cat'] }))).toBe(false)
        expect(failed(kinds.decode({ SS: ['dog', 'cat'] }))).toBe(false)
        expect(failed(kinds.decode({ SS: ['cow'] }))).toBe(true)
    })
})

/**
 * **The branding verdict, pinned rather than asserted in prose.**
 *
 * The model spells a set of a refinement as the set of that refinement: the predicate sits at the
 * element. A set-level refinement would be the other spelling, and in TypeScript that lift is not available *at the type*: a
 * set-level refinement of `ReadonlySet<string>` gives back `ReadonlySet<string>`, and the brand is
 * gone. So the only spelling that preserves it is the one whose element is a *codec*.
 *
 * `set(amount)` is that spelling. What would have lost the brand is a surface where the only set
 * of a decimal was `set(decimal(...values))`: not a compile error, but a quietly wider type —
 * `Price` becoming `string`, and every place downstream that required a checked amount accepting an
 * unchecked one. Propagating the capability is what avoids that without a free function.
 */
describe('branding survives, and it survives through the capability', () => {
    /**
     * And the base-named spelling of the same attribute is the *unbranded* one. Both are correct
     * codecs; they are not interchangeable, and the difference is invisible at runtime — which is
     * why it is worth a test rather than a comment.
     */
    it('is exactly what `set(decimal)` does not give', () => {
        const plain: ReadonlySet<string> = set(decimal).unsafeDecode({
            NS: ['1'],
        })
        expect([...plain]).toEqual(['1'])
        // @ts-expect-error `set(decimal)` holds strings; the brand is not recoverable from values
        const _widened: ReadonlySet<Price> = plain
    })

    /**
     * The capability propagates through any number of refinements and through a literal, because
     * each rides at the element. So a set whose members are checked twice, by the literal and by the predicate, is one `set(...)`
     * call.
     */
    it('propagates through a refinement of a literal', () => {
        const first = refine(
            string('a', 'b'),
            (value): value is 'a' => value === 'a',
            { describe: 'the a tag' },
        )
        const tags = set(first)
        expect(tags.unsafeEncode(new Set(['a']))).toEqual({ SS: ['a'] })
        // refused by the predicate, which the literal alone would have allowed
        expect(tags.decode({ SS: ['b'] })).toBeInstanceOf(CodecError)
        // and by the literal, which the predicate alone would not have seen
        expect(tags.decode({ SS: ['z'] })).toBeInstanceOf(CodecError)
    })

    /**
     * The same rule on the write side, which the test above states only for the accepted value.
     *
     * A set over a restricted element runs the element's codec on every member, so both
     * restrictions have to run on every member and neither may be dropped. Only the read side was
     * asserted, and the two halves are one pair, so a spelling that keeps one and loses the other is
     * a codec that writes what it cannot read back.
     */
    it('encodes a set only where every member is in the literal and passes the predicate', () => {
        const first = refine(
            string('a', 'b'),
            (value): value is 'a' => value === 'a',
            { describe: 'the a tag' },
        )
        const tags = set(first)
        expect(tags.encode(new Set(['a'] as const))).toEqual({ SS: ['a'] })
        // in the literal, refused by the predicate
        expect(tags.encode(new Set(['b'] as never))).toBeInstanceOf(CodecError)
        // passes nothing: outside the literal, and outside the predicate with it
        expect(tags.encode(new Set(['z'] as never))).toBeInstanceOf(CodecError)
        // one bad member refuses the whole set, which is what `each` says
        expect(tags.encode(new Set(['a', 'b'] as never))).toBeInstanceOf(
            CodecError,
        )
    })
})

/**
 * **What a set's element may be: the DynamoDB set rule.**
 *
 * A stored set holds elements of one member of `S`, `N` or `B`. That is the store universe's rule,
 * the model's `SetElem` obligation. An element that is a `legacy` is accepted where its current term
 * and its older term read one member, as the options of a union must: the set read takes the alias
 * at the element, and a merge of an older value with a current value is the migration. An element
 * that reaches a `legacy` and is not one, as a `held` over one, stays refused.
 */
describe('what a set cannot be built from', () => {
    /**
     * **An adapter is taken, and it used to be refused.** The refusal was guarding a real defect:
     * `held` writes where its inner term does, so the member said `S` and the conversion then ran
     * per member of an attribute storing no such thing.
     *
     * Mapping the conversion over the wire set is what fixes that, and it is the set-level
     * spelling the refusal said did not exist. It is needed either way now, because `set(decimal)`
     * is a set of an adapter.
     */
    it('takes an adapter, mapping the conversion over the wire set', () => {
        const asNumber = held(string, number, {
            encode: (value: number) => String(value),
            decode: (stored: string) => Number(stored),
        })
        const adapted = refine(asNumber, isNumbers)
        expect(set(adapted).unsafeEncode(new Set([1, 23]))).toEqual({
            SS: ['1', '23'],
        })
        expect(set(adapted).unsafeDecode({ SS: ['1', '23'] })).toEqual(
            new Set([1, 23]),
        )
    })

    /**
     * **A set value holds strings, numbers or binary, of one kind.** The read of a stored set takes
     * one kind for the values of all its elements, so the migration of a set is the image of the
     * migration of its elements. An element that reads another kind, or two kinds from one stored
     * member, makes a stored set that has no set value.
     */
    it('refuses an element whose values are not strings, numbers or binary of one kind, because a set value holds one kind', () => {
        const asArray = held(string, array(string), {
            encode: (value: readonly string[]) => value.join(','),
            decode: (stored: string) => stored.split(','),
        })
        // @ts-expect-error the element reads lists, and a set value holds strings, numbers or binary
        expect(() => set(refine(asArray, isTexts))).toThrow(
            /a set value holds strings, numbers or binary/,
        )
        // @ts-expect-error the element stores `N` and reads numbers and strings
        expect(() => set(union([number(1), decimal('2')]))).toThrow(
            /a set value holds strings, numbers or binary/,
        )
        const unnamed = held(string, {
            encode: (value: string) => value,
            decode: (stored: string) => stored,
        })
        // @ts-expect-error the held side of the element has no codec, so its values have no member
        expect(() => set(unnamed)).toThrow(
            /a set value holds strings, numbers or binary/,
        )
        expect(() => set(union([decimal('1'), decimal('2')]))).not.toThrow()
    })

    /**
     * **The DynamoDB set rule is the whole of the element check.** A stored set holds elements of
     * one member of `S`, `N` or `B`, so any element that writes one such member is taken: a union
     * of non-literal string options is one, and the set of it round-trips.
     */
    it('takes any element that writes one member of S, N or B, a union of string options included', () => {
        const short = refine(
            string,
            (value: string): value is string => value.length < 3,
            { describe: 'short' },
        )
        const shouting = refine(
            string,
            (value: string): value is string =>
                value.length >= 3 && value === value.toUpperCase(),
            { describe: 'long and upper case' },
        )
        const words = set(refine(union([short, shouting]), isText))
        const value = new Set(['ab', 'XYZ'])
        expect(words.unsafeEncode(value)).toEqual({ SS: ['XYZ', 'ab'] })
        expect(words.unsafeDecode(words.unsafeEncode(value))).toEqual(value)
    })

    it('takes a legacy element that reads one carrier, and a refinement of one, at the type and at run time', () => {
        const narrowed = legacy({ current: string, older: string('old') })
        expect(() => set(narrowed)).not.toThrow()
        expect(() => set(refine(narrowed, isText))).not.toThrow()
    })

    it('refuses a legacy element whose older term reads another carrier, and a refinement of one, as a set over a union of two carriers', () => {
        const widened = legacy({ current: string, older: decimal })
        // @ts-expect-error the two terms of the legacy read two carriers, as the options of a union of two carriers do
        expect(() => set(widened)).toThrow(
            /older term of this `legacy` element/,
        )
        // @ts-expect-error the two terms of the legacy read two carriers, as the options of a union of two carriers do
        expect(() => set(refine(widened, isText))).toThrow(CodecError)
    })
})

/**
 * **A set of a legacy element reads the alias at the element, in one carrier.**
 *
 * A stored set can hold the older form and the current form of one value together. The set read takes
 * the alias at each element, so an older member and a current member that read to one value are one
 * value, and that merge is the migration. A write stores the current form only. The element reads
 * the carrier of its current term, so an older row in another set carrier is read by a `legacy`
 * around the whole set.
 */
describe('a set of a legacy element reads the alias at the element', () => {
    const element = legacy({
        current: string('new', 'b'),
        older: held(string('old', 'c'), string('new', 'b'), {
            encode: () => 'old' as const,
            decode: (old: 'old' | 'c') =>
                old === 'old' ? ('new' as const) : ('b' as const),
        }),
    })
    const tags = set(element)

    it('reads a merge of an older member and a current member as the migration', () => {
        const read = tags.unsafeDecode({ SS: ['old', 'new'] })
        expect(read).toEqual(new Set(['new']))
        expect(tags.unsafeEncode(read)).toEqual({ SS: ['new'] })
    })

    it('reads a mixed set that merges nothing', () => {
        expect(tags.unsafeDecode({ SS: ['old', 'b'] })).toEqual(
            new Set(['new', 'b']),
        )
    })

    it('writes the current form only, whichever form it read', () => {
        const read = tags.unsafeDecode({ SS: ['old', 'c'] })
        expect(tags.unsafeEncode(read)).toEqual({ SS: ['b', 'new'] })
        expect(() => tags.unsafeEncode(new Set(['old']) as never)).toThrow(
            CodecError,
        )
    })

    it('refuses the older carrier at the element at construction, and a legacy around the whole set reads it', () => {
        expect(() =>
            set(
                // @ts-expect-error the two terms of the legacy read two carriers, as the options of a union of two carriers do
                legacy({
                    current: string,
                    older: held(number, {
                        encode: () => 0,
                        decode: (n: number) => String(n),
                    }),
                }),
            ),
        ).toThrow(/Put the `legacy` around the whole set/)
        const whole: any = legacy({
            current: set(string),
            older: held(set(number), {
                encode: () => new Set(),
                decode: (older: ReadonlySet<number>) =>
                    new Set([...older].map(String)),
            }),
        })
        expect(whole.unsafeDecode({ NS: ['1', '2'] })).toEqual(
            new Set(['1', '2']),
        )
    })
})
