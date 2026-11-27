/**
 * A decode takes the stored value as it comes, and a value that is no attribute is a refusal.
 *
 * The type of `decode` says `AttributeValue`, and the caller can pass `null`, `undefined`, text or a
 * number. Each union answers a CodecError for each of them. A union that reads a tag at a key path
 * does the same as a union that reads none.
 */
import { describe, expect, it } from 'vitest'
import {
    CodecError,
    discriminatedUnion,
    number,
    object,
    string,
    union,
} from '../../codec'

const unions = {
    'a union of tagged objects': discriminatedUnion('k', [
        object({ k: string('a'), x: string }),
        object({ k: string('b'), y: number }),
    ]),
    'a union of literals': union([string('a'), string('b')]),
    'a union of kinds': union([string, number]),
}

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
