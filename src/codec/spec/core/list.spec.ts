/**
 * The positional container: a prefix, at most one spread, and a suffix.
 *
 * A list with a spread: some declared positions, and any number of one more thing among them.
 */

import { describe, expect, it } from 'vitest'
import {
    array,
    boolean,
    CodecError,
    decimal,
    item,
    list,
    never as nothing,
    number,
    object,
    optional,
    spread,
    string,
    union,
} from '../../codec'
import { isSpread } from '../../products'
import { checkEncodePaths, checkRoundTrip } from '../../testing'

const framed = list(string, spread(decimal), boolean)

const path = list(string, number, spread(decimal))

describe('a list with a fixed position after the spread', () => {
    /**
     * **The suffix aligns from the right**, so which term reads a position depends on the length of
     * the value. This is the whole content of the shape: at length two the boolean is at index one,
     * and at length four it is at index three, with the spread reading everything between.
     */
    it('reads the suffix from the right at every length', () => {
        expect(
            framed.unsafeDecode({ L: [{ S: 'a' }, { BOOL: false }] }),
        ).toEqual(['a', false])
        expect(
            framed.unsafeDecode({
                L: [{ S: 'a' }, { N: '1' }, { N: '2' }, { BOOL: true }],
            }),
        ).toEqual(['a', '1', '2', true])
    })

    it('refuses a value shorter than the declared positions', () => {
        expect(() => framed.unsafeDecode({ L: [{ S: 'a' }] })).toThrow(
            CodecError,
        )
    })

    /**
     * A position is read by the term declared for it and by no other, which the suffix is where a
     * reader can see: a `BOOL` at the last position and an `N` before it are two different terms
     * inside one value.
     */
    it('reads each position by the term declared for it', () => {
        expect(() =>
            framed.unsafeDecode({
                L: [{ S: 'a' }, { BOOL: true }, { BOOL: true }],
            }),
        ).toThrow(/at \[1\]/)
    })

    it('round-trips, the suffix included', () => {
        checkRoundTrip(item(object({ framed })), { count: 200, seed: 20260918 })
        checkEncodePaths(item(object({ framed })), {
            count: 100,
            seed: 20260918,
        })
    })
})

describe('the shapes a builder already names', () => {
    /**
     * `array` and `tuple` are builders over this term, so a declaration written either way and the
     * same declaration written as a `list` are one codec. The model states the same two equations
     * as definitions.
     */

    it('is what array builds', () => {
        expect(list(spread(string)).def).toEqual(array(string).def)
    })

    it('counts exactly the declared positions where there is no spread', () => {
        const pair = list(string, boolean)
        expect(pair.unsafeDecode({ L: [{ S: 'a' }, { BOOL: true }] })).toEqual([
            'a',
            true,
        ])
        expect(() =>
            pair.unsafeDecode({ L: [{ S: 'a' }, { BOOL: true }, { S: 'b' }] }),
        ).toThrow(CodecError)
    })
})

describe('what a list refuses at the declaration', () => {
    /**
     * **A declared position at the bottom holds no value, so the list holds none.** `never` already
     * names that term, and a declaration with two spellings, one of them a trap, is the shape a
     * constructor should not have.
     */

    it('refuses a declared position at never', () => {
        // the type refuses it first, and a cast is the only way to reach the constructor
        expect(() =>
            // @ts-expect-error a declared position holds no value
            list(string, nothing, spread(decimal)),
        ).toThrow(CodecError)
        expect(() =>
            // @ts-expect-error and a position after the spread is declared too
            list(string, spread(decimal), nothing),
        ).toThrow(CodecError)
    })

    /**
     * **A spread at the bottom is not the bottom, so it is admitted.**
     *
     * A value of exactly the declared length omits every spread position, so a list whose spread
     * holds nothing is the list of its declared positions, and that is a value. The declared
     * positions are slots and refuse `never`; the spread is not a slot and does not. The model's
     * `Term.list` draws the same line, and `array(never)` is the same fact under the one-word name.
     */
    it('admits a spread at never, which holds the declared positions alone', () => {
        const bare = list(string, spread(nothing))
        expect(bare.unsafeDecode({ L: [{ S: 'a' }] })).toEqual(['a'])
    })

    /**
     * **A second spread has no reading, because the positions between the two belong to both.**
     *
     * `SpreadOnce` refuses it at the type and the constructor refuses it again, because a cast
     * defeats the type. That is the shape a structural guarantee the host cannot express owes: a
     * refusal at construction, a test that pins it, and the reason written down.
     */
    it('refuses a second spread, whose positions would belong to both', () => {
        expect(() =>
            // @ts-expect-error a list has at most one spread
            list(string, spread(decimal), decimal, spread(string)),
        ).toThrow(/at most one spread/)
    })
})

describe('a tuple with a tail', () => {
    it('writes as many tail elements as it is given', () => {
        expect(path.unsafeEncode(['a', 1, '2.5', '3'])).toEqual({
            L: [{ S: 'a' }, { N: '1' }, { N: '2.5' }, { N: '3' }],
        })
    })

    it('requires the head, and says so as a minimum', () => {
        expect(() => path.unsafeEncode(['a'] as never)).toThrow(CodecError)
        expect(() => path.unsafeDecode({ L: [{ S: 'a' }] })).toThrow(CodecError)
    })

    /**
     * **Pins wording no law has, deliberately.** That a tail element's failure carries its
     * *index* is the claim — `at [2]`, not merely that the tuple refused — so the position is the
     * subject rather than a stand-in for a refusal.
     */
    it('checks a tail element, naming its position', () => {
        expect(() =>
            path.unsafeDecode({
                L: [{ S: 'a' }, { N: '1' }, { S: 'x' }],
            }),
        ).toThrow(/at \[2\]: expected attribute member 'N', found 'S'/)
    })

    it('leaves a tuple without one exactly as strict as it was', () => {
        const fixed = list(string, number)
        expect(() =>
            fixed.unsafeDecode({ L: [{ S: 'a' }, { N: '1' }, { N: '2' }] }),
        ).toThrow(CodecError)
    })

    it('admits a tail and nothing else', () => {
        const every = list(spread(string))
        expect(every.unsafeEncode(['a', 'b'])).toEqual({
            L: [{ S: 'a' }, { S: 'b' }],
        })
        expect(every.unsafeDecode({ L: [] })).toEqual([])
    })

    it('round-trips, tails included', () => {
        checkRoundTrip(item(object({ path })), { count: 200, seed: 20260828 })
        checkEncodePaths(item(object({ path })), { count: 100, seed: 20260828 })
    })
})

describe('where a tail cannot go', () => {
    /**
     * A spread is only a thing to be **once**. It used to have to be last as well, which was never
     * the rule: it held only because the one container taking a spread had no positions after it.
     * A list has a suffix, so a spread before a fixed position is an ordinary shape.
     */

    it('is refused a second time, and admitted before a fixed position', () => {
        expect(() => list(spread(string), number)).not.toThrow()
        const _wrong = () => [
            // @ts-expect-error a list has at most one spread
            list(spread(string), spread(number)),
        ]
        void _wrong
    })

    it('is refused where there are no positions at all', () => {
        const _wrong = () => [
            // @ts-expect-error an array is already every element
            array(spread(string)),
            // @ts-expect-error an item has names, not positions
            object({ a: spread(string) }),
            // @ts-expect-error nor is a union option a position
            union([spread(string), number]),
        ]
        void _wrong
    })

    /**
     * The rule is that marking an element changes nothing about the element, and the tuple is
     * where it can be seen — a rest is a *position*, so it means nothing anywhere else.
     *
     * This used to read `writes(spread(decimal))`, asking a marker what it writes. That worked
     * because `spread(c)` was `c` with a definition stamped on it, so a bare rest had an `encode`
     * and answered as its element. It is a marker now and answers nothing, which is the point:
     * asking a position what it writes is a question with no subject.
     */
    it('but the element underneath is untouched by the mark', () => {
        expect(
            list(string, spread(decimal)).unsafeEncode(['a', '1.5', '2']),
        ).toEqual({ L: [{ S: 'a' }, { N: '1.5' }, { N: '2' }] })
    })
})

describe('a spread marker is a position of kind spread, over the term of its element', () => {
    it('reads a primitive and null as no marker, and throws on neither', () => {
        expect(isSpread(null)).toBe(false)
        expect(isSpread(5)).toBe(false)
        expect(isSpread(undefined)).toBe(false)
    })

    it('reads an object with no kind as no marker', () => {
        expect(isSpread({})).toBe(false)
        expect(isSpread({ def: string.def })).toBe(false)
    })

    it('reads a codec, and a field over the same term, as no marker', () => {
        expect(isSpread(string)).toBe(false)
        expect(isSpread(optional(string))).toBe(false)
    })

    it('reads the result of spread as a marker over the term of its element', () => {
        const marked = spread(string)
        expect(isSpread(marked)).toBe(true)
        expect(marked.def).toBe(string.def)
    })

    it('refuses a spread where a codec belongs, reached past a cast', () => {
        expect(() => object({ xs: spread(string) as never })).toThrow(
            CodecError,
        )
        expect(() => array(spread(string) as never)).toThrow(CodecError)
    })
})
