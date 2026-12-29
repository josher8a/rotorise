/**
 * Agreement over terms: `Calculus.Closed.compatPair` on this side of the bridge.
 *
 * `true` says that the two meanings agree at both halves. `false` states nothing: the test is sound,
 * not complete. Two lists compare the aligned rows at each common length, so a position meets only
 * the position at the same index in a row of the other list.
 */
import { describe, expect, it } from 'vitest'
import { DynamoNumber } from '../../attribute'
import {
    decimal,
    held,
    legacy,
    list,
    object,
    opaque,
    optional,
    set,
    spread,
    string,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import { orThrow } from '../../result'
import { agrees, agreesApart, agreesRead, agreesWrite } from '../../scoped'
import type { Term } from '../../term'

/** An adapter of its own over the stored number, so nothing shows that it reads as `decimal` does. */
const dynamoNumberAsText = held(dynamoNumber, string, {
    encode: (text) => orThrow(DynamoNumber.from(text)),
    decode: (stored) => stored.toString(),
})

const termOf = (codec: { readonly def: Term }): Term => codec.def

/** The test in both orders: the answer of a sound test does not read the order. */
const agree = (x: Term, y: Term): boolean => {
    const one = agrees(x, y)
    expect(agrees(y, x)).toBe(one)
    return one
}

describe('a list that mixes an adapter and a plain term agrees with itself', () => {
    const shapes = {
        'a fixed arity': list(decimal, string),
        'a plain term first': list(string, decimal),
        'a plain spread': list(decimal, spread(string)),
        'an adapter spread between two ends': list(
            decimal,
            spread(decimal),
            string,
        ),
        'a plain spread before an adapter': list(spread(string), decimal),
    }

    for (const [name, shape] of Object.entries(shapes))
        it(`a list with ${name} agrees with itself`, () => {
            expect(agree(termOf(shape), termOf(shape))).toBe(true)
        })
})

describe('two lists agree where each aligned pair of positions agrees', () => {
    it('refuses two lists whose positions at one index disagree', () => {
        expect(
            agree(termOf(list(decimal, string)), termOf(list(string, decimal))),
        ).toBe(false)
        expect(
            agree(
                termOf(list(decimal, spread(string))),
                termOf(list(spread(string), decimal)),
            ),
        ).toBe(false)
    })

    it('accepts two fixed lists of different arity, which share no length', () => {
        expect(
            agree(
                termOf(list(decimal, string)),
                termOf(list(decimal, string, string)),
            ),
        ).toBe(true)
    })
})

describe('a set and a list agree with a term of another kind only where the kinds part', () => {
    const older = legacy({ current: opaque, older: opaque })
    // the adapter reads every attribute through caller code, so it states nothing about a kind
    const adapted = held(opaque, opaque, {
        encode: (value) => value,
        decode: (value) => value,
    })

    it('does not read the element of a set against an adapter, and states nothing', () => {
        expect(agree(termOf(set(string)), termOf(adapted))).toBe(false)
    })

    it('does not read the positions of a list against an adapter, and states nothing', () => {
        expect(agree(termOf(list()), termOf(adapted))).toBe(false)
        expect(agree(termOf(list(string)), termOf(adapted))).toBe(false)
    })

    it('agrees a set and a list with an older reader of two opaque terms, because each lies below the top that both terms are', () => {
        expect(agree(termOf(set(string)), termOf(older))).toBe(true)
        expect(agree(termOf(list()), termOf(older))).toBe(true)
        expect(agree(termOf(list(string)), termOf(older))).toBe(true)
    })

    it('agrees a set with an older reader whose stored term is a string, because the two stored views share no datum', () => {
        const stored = legacy({ current: decimal, older: string })
        expect(agree(termOf(set(string)), termOf(stored))).toBe(true)
    })
})

describe('an older reader writes as its current term, and reads as either of its two terms', () => {
    const older = termOf(legacy({ current: string, older: decimal }))

    it('agrees at the write with a term that its stored term writes apart from, because no write runs the stored term', () => {
        // `decimal` writes "1" to a number, and `string` writes "1" to a string
        expect(agreesWrite(termOf(decimal), termOf(string))).toBe(false)
        expect(agreesWrite(older, termOf(string))).toBe(true)
        expect(agreesWrite(termOf(string), older)).toBe(true)
        expect(agree(older, termOf(string))).toBe(true)
    })

    it('refuses at the read a term that its current term agrees with and its stored term does not', () => {
        // the stored term reads `N 1` as text, and `dynamoNumber` reads `N 1` as a number
        expect(agreesRead(termOf(string), termOf(dynamoNumber))).toBe(true)
        expect(agreesRead(older, termOf(dynamoNumber))).toBe(false)
        expect(agreesRead(termOf(dynamoNumber), older)).toBe(false)
        expect(agree(older, termOf(dynamoNumber))).toBe(false)
    })

    it('agrees two declarations of one older reader, and refuses two that read one row as two values', () => {
        const again = termOf(legacy({ current: string, older: decimal }))
        const numeric = termOf(
            legacy({ current: string, older: dynamoNumberAsText }),
        )
        expect(agree(older, again)).toBe(true)
        expect(agree(older, numeric)).toBe(false)
    })
})

describe('an object with an open block agrees with an object that has no block', () => {
    it('reads the missing block as the bottom, so no name meets it', () => {
        const open = object({}, [string, optional(decimal)])
        expect(agree(termOf(open), termOf(object({})))).toBe(true)
    })
})

describe('one node that two terms hold agrees with itself in one scope, whatever the node holds', () => {
    const flip = held(string, string, {
        encode: (text) => text.toUpperCase(),
        decode: (text) => text.toLowerCase(),
    })
    // no constructor judged this union: its two options read one text as two values
    const unjudged: Term = {
        kind: 'union',
        options: [termOf(flip), termOf(string)],
    }

    it('agrees a term with itself, because one entry has one meaning', () => {
        expect(agree(unjudged, unjudged)).toBe(true)
        expect(agreesApart(unjudged, unjudged)).toBe(false)
    })

    it('agrees two containers of one node, and refuses the two as two scopes', () => {
        const one: Term = { kind: 'list', pre: [unjudged], suf: [] }
        const other: Term = { kind: 'list', pre: [unjudged], suf: [] }
        expect(agree(one, other)).toBe(true)
        expect(agreesApart(one, other)).toBe(false)
    })
})
