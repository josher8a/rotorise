/**
 * `copied` gives a value that shares no object with the original, so a later write to the copy leaves
 * the original as it was.
 */
import { describe, expect, it } from 'vitest'
import { copied } from '../../value'

describe('a copy of a Map shares no object with the Map', () => {
    it('copies the keys and the values of the Map', () => {
        const key = { k: 1 }
        const value = [1, 2]
        const original = new Map<unknown, unknown>([[key, value]])
        const copy = copied(original) as Map<unknown, unknown>
        expect(copy).not.toBe(original)
        const [copiedKey, copiedValue] = [...copy][0] ?? []
        expect(copiedKey).toEqual(key)
        expect(copiedKey).not.toBe(key)
        expect(copiedValue).toEqual(value)
        expect(copiedValue).not.toBe(value)
    })
})
