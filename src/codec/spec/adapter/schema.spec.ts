/**
 * A foreign schema decides what the held side admits, and the held type of a schema is its input.
 *
 * A held side written in zod.
 *
 * The held side of a `held` can be a schema of another library, through the Standard Schema
 * interface. zod ships the same construction as `z.codec(input, output, { decode, encode })`, so
 * the two agree value by value: the output schema answers before `encode` runs, and again on what
 * `decode` returns.
 *
 *
 * A foreign schema decides what the held side admits. A schema that refuses with an issue that holds no
 * message still gives a refusal, and the reason says that the message is missing.
 *
 *
 * The held type of a foreign schema is its input.
 *
 * `validate` of a Standard Schema takes an input. A schema that transforms has an output type that
 * `validate` refuses, so the held value of a `held` over such a schema is the input type, and the
 * pair round-trips on it. A value of the output type is outside the held side and is refused by
 * name, as a base codec refuses a value past its type.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import { z } from 'zod'
import {
    boolean,
    CodecError,
    type Decoded,
    failed,
    held,
    string,
    union,
} from '../../codec'
import type { StandardSchemaV1 } from '../../standard'

const inputs: readonly unknown[] = [
    new Date(0),
    '2020-01-01',
    42,
    new Date('not a date'),
]

const mute: StandardSchemaV1<Date> = {
    '~standard': {
        version: 1,
        vendor: 'handwritten',
        validate: () => ({ issues: [{ message: '' }] }),
    },
}

describe('a zod schema as the held side', () => {
    it('refuses a string typed as a Date before encode runs', () => {
        let calls = 0
        const at = held(string, z.date(), {
            encode: (d) => {
                calls += 1
                return d.toISOString()
            },
            decode: (s) => new Date(s),
        })
        const written = at.encode('2020-01-01' as never)
        expect(failed(written)).toBe(true)
        expect((written as CodecError).reason).toMatch(
            /the held side of this `held`, a zod schema, refuses the value before `encode` runs/,
        )
        expect(calls).toBe(0)
    })

    it('refuses what decode returns when the zod schema refuses it', () => {
        const at = held(string, z.date(), {
            encode: (d) => d.toISOString(),
            decode: (s) => new Date(s),
        })
        const read = at.decode({ S: 'not a date' })
        expect(failed(read)).toBe(true)
        expect((read as CodecError).reason).toMatch(
            /refuses the value that `decode` returned/,
        )
    })

    it('accepts and refuses the same values that z.codec accepts and refuses', () => {
        const ours = held(string, z.date(), {
            encode: (d) => d.toISOString(),
            decode: (s) => new Date(s),
        })
        const theirs = z.codec(z.string(), z.date(), {
            decode: (s) => new Date(s),
            encode: (d) => d.toISOString(),
        })
        for (const value of inputs) {
            const written = ours.encode(value as Date)
            const encoded = theirs.safeEncode(value as Date)
            expect(failed(written)).toBe(!encoded.success)
            if (encoded.success) expect(written).toEqual({ S: encoded.data })
        }
    })

    it('needs a discriminator beside another option, because the library does not rule a zod side', () => {
        const at = held(string, z.date(), {
            encode: (d) => d.toISOString(),
            decode: (s) => new Date(s),
        })
        expect(() => union([at, boolean])).toThrow(
            /held and boolean are not shown compatible/,
        )
    })
})

describe('a schema issue with no message', () => {
    it('refuses the value, and the reason says that the schema gave no message', () => {
        const when = held(string, mute, {
            encode: (at: Date) => at.toISOString(),
            decode: (at) => new Date(at),
        })
        const written = when.encode(new Date(0))
        expect(written).toBeInstanceOf(CodecError)
        expect((written as CodecError).reason).toMatch(
            /the schema reported an issue with no message/,
        )
    })
})

describe('a held side over a schema that transforms', () => {
    const Trimmed = z.string().transform((text) => text.trim())
    const clean = held(string, Trimmed, {
        encode: (text) => text,
        decode: (text) => text,
    })

    it('has the input of the schema as its held type', () => {
        expectTypeOf<Decoded<typeof clean>>().toEqualTypeOf<string>()
    })

    it('round-trips a value of the input type', () => {
        expect(clean.decode({ S: ' rex ' })).toBe(' rex ')
        expect(clean.encode(' rex ')).toEqual({ S: ' rex ' })
    })

    it('refuses a value of the output type, because validate takes an input', () => {
        const lengthOf = held(
            string,
            z.string().transform((s) => s.length),
            {
                encode: (text) => text,
                // @ts-expect-error a number is the output of the schema, not its input
                decode: (text) => text.length,
            },
        )
        expect(lengthOf.decode({ S: 'abc' })).toBeInstanceOf(CodecError)
    })
})
