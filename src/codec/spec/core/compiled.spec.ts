/**
 * The compiled read and write of an item body write the read and the write of `denote` as straight-line
 * code. The shadow setup compares the two tiers in every test, except where the body runs caller code.
 * These tests pin where the compiled code applies, and compare the two tiers where the shadow does not.
 */
import { afterEach, describe, expect, it } from 'vitest'
import { DynamoNumber } from '../../attribute'
import {
    array,
    CodecError,
    decimal,
    failed,
    held,
    item,
    legacy,
    list,
    nullable,
    number,
    object,
    optional,
    orThrow,
    refine,
    set,
    string,
    union,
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

/**
 * An adapter that logs each input. Each direction refuses 'thrown' by a throw and 'refused' by a
 * value, and the write gives a number for 'five', which the inner string refuses.
 */
const logged = (log: string[], tag: string) =>
    held(string, string, {
        encode: (value: string) => {
            log.push(`${tag}>${value}`)
            if (value === 'thrown') throw new Error(`${tag} threw`)
            if (value === 'refused') return new CodecError(`${tag} refused`)
            return (value === 'five' ? 5 : value.slice(0, 1)) as never
        },
        decode: (value: string) => {
            log.push(`${tag}:${value}`)
            if (value === 'thrown') throw new Error(`${tag} threw`)
            if (value === 'refused') return new CodecError(`${tag} refused`)
            return `${tag}(${value})`
        },
    })

/**
 * Reads or writes each input with two codecs of one schema: one compiled, and one that first ran
 * where the host refuses `new Function`. Each answer and each log of caller calls must agree.
 */
const agree = (
    schema: (log: string[]) => {
        readonly decode: (input: never) => unknown
        readonly encode: (input: never) => unknown
    },
    inputs: readonly unknown[],
    direction: 'decode' | 'encode',
): void => {
    const compiledLog: string[] = []
    const interpretedLog: string[] = []
    const compiled = schema(compiledLog)
    const reference = schema(interpretedLog)
    interpreted(() => reference[direction](inputs[0] as never))
    for (const one of inputs) {
        compiledLog.length = 0
        interpretedLog.length = 0
        const answered = answer(compiled[direction](one as never))
        expect(answered).toEqual(answer(reference[direction](one as never)))
        expect(compiledLog).toEqual(interpretedLog)
    }
}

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

    it('reads and writes a field whose options hold equal older readings as the interpreter does', () => {
        const migrated = () => legacy({ current: string, older: decimal })
        const row = () =>
            item(
                object({
                    id: string,
                    row: union([
                        object({ k: migrated(), a: optional(string) }),
                        object({ k: migrated(), b: optional(string) }),
                    ]),
                }),
            )
        const old = { id: { S: 'p1' }, row: { M: { k: { N: '1' } } } }
        expect(row().decode(old)).toEqual({ id: 'p1', row: { k: '1' } })
        agree(
            row,
            [
                old,
                {
                    id: { S: 'p1' },
                    row: { M: { k: { N: '1' }, b: { S: 'y' } } },
                },
                {
                    id: { S: 'p1' },
                    row: { M: { k: { S: 't' }, a: { S: 'x' } } },
                },
                { id: { S: 'p1' }, row: { M: { k: { BOOL: true } } } },
            ],
            'decode',
        )
        agree(
            row,
            [
                { id: 'p1', row: { k: '1' } },
                { id: 'p1', row: { k: 't', b: 'y' } },
                { id: 'p1', row: { k: 1 } },
            ],
            'encode',
        )
    })

    it('reads and writes a union of objects through the compiled code, which agrees with denote', () => {
        const seen = watch()
        const dog = object({ kind: string('DOG'), name: string })
        const cat = object({ kind: string('CAT'), lives: number })
        const pets = item(
            object({ id: string, pets: array(union([dog, cat])) }),
        )
        const value = {
            id: 'p1',
            pets: [
                { kind: 'DOG' as const, name: 'rex' },
                { kind: 'CAT' as const, lives: 9 },
            ],
        }
        const written = pets.encode(value)
        expect(written).toEqual({
            id: { S: 'p1' },
            pets: {
                L: [
                    { M: { kind: { S: 'DOG' }, name: { S: 'rex' } } },
                    { M: { kind: { S: 'CAT' }, lives: { N: '9' } } },
                ],
            },
        })
        expect(pets.decode(written as never)).toEqual(value)
        expect(seen).toEqual([true, true])
    })

    it('refuses a value that is neither the option nor null in a nullable field, as denote does', () => {
        const row = item(object({ id: string, note: nullable(string) }))
        expect(failed(row.encode({ id: 'p1', note: 4 as never }))).toBe(true)
    })

    describe('a tuple', () => {
        const row = item(object({ id: string, pair: list(string, number) }))

        it('refuses a stored list longer than the tuple, as denote does', () => {
            const stored = {
                id: { S: 'p1' },
                pair: { L: [{ S: 'a' }, { N: '1' }, { S: 'b' }] },
            }
            expect(failed(row.decode(stored))).toBe(true)
        })

        it('refuses a stored tuple whose L is no array, as denote does', () => {
            const stored = {
                id: { S: 'p1' },
                pair: { L: { length: 2, 0: { S: 'a' }, 1: { N: '1' } } },
            }
            expect(failed(row.decode(stored as never))).toBe(true)
        })

        it('refuses to write a value longer than the tuple, as denote does', () => {
            const value = { id: 'p1', pair: ['a', 1, 'b'] }
            expect(failed(row.encode(value as never))).toBe(true)
        })

        it('refuses to write a value that is no array where the codec writes a tuple, as denote does', () => {
            const value = { id: 'p1', pair: { length: 2, 0: 'a', 1: 1 } }
            expect(failed(row.encode(value as never))).toBe(true)
        })
    })

    it('refuses an array where the codec writes a set, as denote does', () => {
        const row = item(object({ id: string, tags: set(string) }))
        expect(failed(row.encode({ id: 'p1', tags: ['a'] as never }))).toBe(
            true,
        )
    })

    it('refuses to write a value that is no DynamoNumber to a number literal, as denote does', () => {
        const row = item(
            object({
                id: string,
                size: dynamoNumber(orThrow(DynamoNumber.from('7'))),
            }),
        )
        for (const size of [null, { digits: '7' }]) {
            expect(failed(row.encode({ id: 'p1', size } as never))).toBe(true)
        }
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

    /** Each kind of caller code: an adapter, a chain of two, a list of each, a predicate, a union. */
    const schema = (log: string[]) =>
        item(
            object({
                name: held(logged(log, 'inner'), string, {
                    encode: (value: string) => {
                        log.push(`outer>${value}`)
                        return value
                    },
                    decode: (value: string) => {
                        log.push(`outer:${value}`)
                        return `outer(${value})`
                    },
                }),
                rows: array(object({ v: logged(log, 'v'), w: string })),
                tags: array(logged(log, 't')),
                level: refine(logged(log, 'r'), (value): value is string => {
                    log.push(`q:${value}`)
                    return !value.includes('low')
                }),
                either: union([logged(log, 'u'), number]),
                id: string,
            }),
        )

    it('runs the adapters in the order of denote, and refuses where denote refuses', () => {
        const base = {
            name: 'a',
            rows: ['b'],
            tags: ['d'],
            level: 'high',
            either: { S: 'e' } as object,
            id: { S: 'x' } as object,
        }
        const items = [
            {},
            { name: 'thrown' },
            { name: 'refused' },
            { rows: ['b', 'c', 'thrown'] },
            { rows: ['b', 'refused', 'c'] },
            { tags: ['d', 'refused'] },
            { tags: ['thrown', 'd'] },
            { level: 'low' },
            { level: 'thrown' },
            { either: { N: '1' } },
            { either: { S: 'thrown' } },
            { either: { BOOL: true } },
            { id: { N: '1' } },
            { name: 'thrown', id: { N: '1' } },
            { level: 'low', id: { N: '1' } },
        ].map((change) => {
            const { name, rows, tags, level, either, id } = {
                ...base,
                ...change,
            }
            return {
                name: { S: name },
                rows: {
                    L: rows.map((v) => ({ M: { v: { S: v }, w: { S: 'w' } } })),
                },
                tags: { L: tags.map((t) => ({ S: t })) },
                level: { S: level },
                either,
                id,
            }
        })
        agree(schema, items, 'decode')
    })

    it('writes through the caller code in the order of denote, and refuses where denote refuses', () => {
        const base = {
            name: 'a',
            rows: [{ v: 'b', w: 'w' }],
            tags: ['d'],
            level: 'high',
            either: 'e' as unknown,
            id: 'x' as unknown,
        }
        const values = [
            {},
            { name: 'thrown' },
            { name: 'refused' },
            { name: 'five' },
            {
                rows: [
                    { v: 'b', w: 'w' },
                    { v: 'thrown', w: 'w' },
                ],
            },
            { tags: ['d', 'refused'] },
            { tags: ['five'] },
            { level: 'low' },
            { either: 3 },
            { either: 'thrown' },
            { either: true },
            { id: 1 },
            { name: 'thrown', id: 1 },
        ].map((change) => ({ ...base, ...change }))
        agree(schema, values, 'encode')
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

    it('runs a caller adapter once for each write through nested unions, because a union admits an option by the attempt that writes it', () => {
        let calls = 0
        const counted = held(string, string, {
            encode: (value: string) => {
                calls++
                return value
            },
            decode: (value: string) => value,
        })
        const one = union([object({ x: counted }), number])
        const two = union([object({ x: one }), number])
        const three = union([object({ x: two }), number])
        const four = union([object({ x: three }), number])
        const five = union([object({ x: four }), number])
        const six = union([object({ x: five }), number])
        const value = { x: { x: { x: { x: { x: { x: 'a' } } } } } }
        expect(failed(six.encode(value))).toBe(false)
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
