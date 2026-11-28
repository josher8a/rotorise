/**
 * A foreign schema decides what the held side admits. A schema that refuses with an issue that holds no
 * message still gives a refusal, and the reason says that the message is missing.
 */
import { describe, expect, it } from 'vitest'
import { CodecError, held, string } from '../../codec'
import type { StandardSchemaV1 } from '../../standard'

const mute: StandardSchemaV1<Date> = {
    '~standard': {
        version: 1,
        vendor: 'handwritten',
        validate: () => ({ issues: [{ message: '' }] }),
    },
}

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
