/**
 * The compiled read and write of an item body write the read and the write of `denote` as straight-line
 * code. The shadow setup compares the two tiers in every test, except where the body runs caller code.
 * These tests pin where the compiled code applies, and compare the two tiers where the shadow does not.
 */
import { afterEach, describe, expect, it } from 'vitest'
import {
    array,
    CodecError,
    failed,
    held,
    item,
    number,
    object,
    string,
} from '../../codec'
import type { Shadow } from '../../compile'
import { setShadow } from '../../compile'
import { native } from '../../native'
import { dynamoNumber } from '../../prisms'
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

/** Runs `read` with the host refusing `new Function`, so a codec that first reads there keeps `denote`. */
const interpreted = <T>(read: () => T): T => {
    const host = globalThis.Function
    globalThis.Function = function () {
        throw new EvalError('code generation from strings disallowed')
    } as never
    try {
        return read()
    } finally {
        globalThis.Function = host
    }
}

/** An adapter that logs each input, refuses 'thrown' by a throw, and refuses 'refused' by a value. */
const logged = (log: string[], tag: string) =>
    held(string, string, {
        encode: (value: string) => value,
        decode: (value: string) => {
            log.push(`${tag}:${value}`)
            if (value === 'thrown') throw new Error(`${tag} threw`)
            if (value === 'refused') return new CodecError(`${tag} refused`)
            return `${tag}(${value})`
        },
    })

/** What a read answers: the value, or the text, the path and the class of the refusal. */
const answer = (read: unknown) =>
    failed(read)
        ? { message: read.message, path: read.path, kind: read.constructor }
        : { value: read }

describe('the compiled read and write of an item', () => {
    it('reads a body with no caller code through the compiled read, which agrees with denote', () => {
        const seen = watch()
        const pet = item(object({ id: string, age: number }))
        expect(pet.decode({ id: { S: 'p1' }, age: { N: '3' } })).toEqual({
            id: 'p1',
            age: 3,
        })
        expect(seen).toEqual([true])
    })

    it('writes a body with no caller code through the compiled write, which agrees with denote', () => {
        const seen = watch()
        const pet = item(
            object({ id: string, age: number, tags: array(string) }),
        )
        expect(pet.encode({ id: 'p1', age: 3, tags: ['a'] })).toEqual({
            id: { S: 'p1' },
            age: { N: '3' },
            tags: { L: [{ S: 'a' }] },
        })
        expect(seen).toEqual([true])
    })

    it('refuses a value that is no DynamoNumber where the codec writes a DynamoNumber, as denote does', () => {
        const row = item(object({ id: string, size: dynamoNumber }))
        expect(failed(row.encode({ id: 'p1', size: 4 as never }))).toBe(true)
    })

    it('compiles a body with caller adapters, and runs each adapter once', () => {
        const host = globalThis.Function
        let built = 0
        globalThis.Function = new Proxy(host, {
            construct: (target, args: string[]) => {
                built++
                return Reflect.construct(target, args)
            },
        })
        try {
            const log: string[] = []
            const pet = item(
                object({
                    name: logged(log, 'n'),
                    tags: array(logged(log, 't')),
                    id: string,
                }),
            )
            expect(
                pet.decode({
                    name: { S: 'rex' },
                    tags: { L: [{ S: 'a' }, { S: 'b' }] },
                    id: { S: 'p1' },
                }),
            ).toEqual({ name: 'n(rex)', tags: ['t(a)', 't(b)'], id: 'p1' })
            expect(log).toEqual(['n:rex', 't:a', 't:b'])
            expect(built).toBe(1)
        } finally {
            globalThis.Function = host
        }
    })

    it('runs the adapters in the order of denote, and refuses where denote refuses', () => {
        const schema = (log: string[]) =>
            item(
                object({
                    name: held(logged(log, 'inner'), string, {
                        encode: (value: string) => value,
                        decode: (value: string) => {
                            log.push(`outer:${value}`)
                            return `outer(${value})`
                        },
                    }),
                    rows: array(object({ v: logged(log, 'v'), w: string })),
                    tags: array(logged(log, 't')),
                    id: string,
                }),
            )
        const items = [
            { name: 'a', rows: ['b', 'c'], tags: ['d'], id: { S: 'x' } },
            { name: 'thrown', rows: ['b'], tags: [], id: { S: 'x' } },
            { name: 'refused', rows: ['b'], tags: [], id: { S: 'x' } },
            { name: 'a', rows: ['b', 'c', 'thrown'], tags: [], id: { S: 'x' } },
            {
                name: 'a',
                rows: ['b', 'refused', 'c'],
                tags: [],
                id: { S: 'x' },
            },
            { name: 'a', rows: ['b'], tags: ['d', 'refused'], id: { S: 'x' } },
            { name: 'a', rows: ['b'], tags: ['thrown', 'd'], id: { S: 'x' } },
            { name: 'a', rows: ['b', 'c'], tags: ['d'], id: { N: '1' } },
            { name: 'thrown', rows: ['b'], tags: [], id: { N: '1' } },
        ].map(({ name, rows, tags, id }) => ({
            name: { S: name },
            rows: {
                L: rows.map((v) => ({ M: { v: { S: v }, w: { S: 'w' } } })),
            },
            tags: { L: tags.map((t) => ({ S: t })) },
            id,
        }))
        const compiledLog: string[] = []
        const interpretedLog: string[] = []
        const compiled = schema(compiledLog)
        const reference = schema(interpretedLog)
        interpreted(() => reference.decode(items[0] as never))
        interpretedLog.length = 0
        for (const one of items) {
            compiledLog.length = 0
            interpretedLog.length = 0
            const read = answer(compiled.decode(one as never))
            expect(read).toEqual(answer(reference.decode(one as never)))
            expect(compiledLog).toEqual(interpretedLog)
        }
    })

    it('runs a caller adapter once for each read of a refused item, because the adapter runs after every check', () => {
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
