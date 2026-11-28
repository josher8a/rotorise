/**
 * A value that no codec states shrinks by its own shape. `shrinkOf` reaches that case for an `opaque`
 * codec, and for a `held` codec whose held side is opaque sugar.
 */
import { describe, expect, it } from 'vitest'
import { opaque } from '../../codec'
import { shrinkOf, structuralEquals } from '../../testing'

const anything = opaque('lossy')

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
