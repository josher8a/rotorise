/**
 * The compiled read of an item body writes the read of `denote` as straight-line code. The shadow
 * setup compares the two reads in every test. These tests pin where the compiled read applies.
 */
import { afterEach, describe, expect, it } from 'vitest'
import { failed, held, item, number, object, string } from '../../codec'
import type { Shadow } from '../../compile'
import { setShadow } from '../../compile'
import { native } from '../../native'
import { compareReads } from '../shadow.setup'

const watch = (): (boolean | undefined)[] => {
    const seen: (boolean | undefined)[] = []
    const record: Shadow = (compiled, read) => {
        seen.push(compiled === undefined ? undefined : !failed(read))
        compareReads(compiled, read)
    }
    setShadow(record)
    return seen
}
afterEach(() => setShadow(compareReads))

describe('the compiled read of an item', () => {
    it('reads a body with no caller code through the compiled read, which agrees with denote', () => {
        const seen = watch()
        const pet = item(object({ id: string, age: number }))
        expect(pet.decode({ id: { S: 'p1' }, age: { N: '3' } })).toEqual({
            id: 'p1',
            age: 3,
        })
        expect(seen).toEqual([true])
    })

    it('runs a caller adapter once for each read of a refused item, because a body with caller code keeps one read', () => {
        let calls = 0
        const counted = held(string, string, {
            encode: (value: string) => value,
            decode: (value: string) => {
                calls++
                return value
            },
        })
        const pet = item(object({ name: counted, id: string }))
        expect(failed(pet.decode({ name: { S: 'x' }, id: { N: '1' } }))).toBe(
            true,
        )
        expect(calls).toBe(1)
    })

    it('runs the reader of native once for each read of a refused item', () => {
        let calls = 0
        const counted = native(
            {},
            {
                readNumber: (digits: string) => {
                    calls++
                    return Number(digits)
                },
            },
        )
        const pet = item(object({ age: counted, id: string }))
        expect(failed(pet.decode({ age: { N: '1' }, id: { N: '1' } }))).toBe(
            true,
        )
        expect(calls).toBe(1)
    })

    it('reads with denote where the host refuses new Function, as under a Content-Security-Policy', () => {
        const host = globalThis.Function
        const refusing = function () {
            throw new EvalError('code generation from strings disallowed')
        }
        const seen = watch()
        globalThis.Function = refusing as never
        try {
            const pet = item(object({ id: string, size: number }))
            expect(pet.decode({ id: { S: 'p2' }, size: { N: '4' } })).toEqual({
                id: 'p2',
                size: 4,
            })
            expect(seen).toEqual([])
        } finally {
            globalThis.Function = host
        }
    })
})
