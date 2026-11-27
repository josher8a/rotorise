/**
 * A union of no option admits no value, as `never` does, so there is nothing to generate.
 *
 * `union([])` is a constructor call that the type accepts. The generator refuses it with a
 * CodecError, as it refuses `never`, and does not read an option that the union lacks.
 */
import { describe, expect, it } from 'vitest'
import type { AnyCodec } from '../../codec'
import {
    CodecError,
    codecOfTerm,
    never,
    string,
    termOf,
    union,
} from '../../codec'
import { arbitraryOf, rngFrom } from '../../testing'

describe('a union of no option', () => {
    it('is refused by the generator with the CodecError of `never`, and no other error', () => {
        const draw = (codec: Parameters<typeof arbitraryOf>[0]) => {
            try {
                return arbitraryOf(codec, rngFrom(1), 3)
            } catch (error) {
                return error
            }
        }
        const refused = draw(never)
        expect(refused).toBeInstanceOf(CodecError)
        const empty = draw(union([]))
        expect(empty).toBeInstanceOf(CodecError)
        expect((empty as CodecError).message).toBe(
            (refused as CodecError).message,
        )
    })

    it('is the codec of never, the join of no element, with the term and the refusals of never', () => {
        const empty = union([]) as AnyCodec
        const bottom = never as AnyCodec
        expect(termOf(empty)).toEqual(termOf(bottom))
        expect(empty.encode(1 as never)).toEqual(bottom.encode(1 as never))
        expect(empty.decode({ S: 'a' })).toEqual(bottom.decode({ S: 'a' }))
        expect(termOf(union([string, empty]))).toEqual(
            termOf(union([string, bottom])),
        )
    })

    it('is refused by the generator when a hand-built term holds no option, which no constructor builds', () => {
        const handBuilt = codecOfTerm({
            kind: 'union',
            options: [],
        }) as AnyCodec
        expect(() => arbitraryOf(handBuilt, rngFrom(1), 3)).toThrow(CodecError)
    })
})
