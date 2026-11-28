/**
 * `firstDifference` names the first place where two values differ, depth first, as a path.
 */
import { describe, expect, it } from 'vitest'
import { firstDifference } from '../../testing'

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
