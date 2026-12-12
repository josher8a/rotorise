/**
 * **A write at a narrowed path is safe only under the preconditions of the path.**
 *
 * `narrow` drops each option that the stored view of the clause separates, and the store can
 * still hold an item of a dropped option. The preconditions state the stored admission of each
 * clause as data: `in`, `type` and `exists` at a path. A condition expression built from the
 * preconditions refuses the write on an item of a dropped option. A clause key that no exact
 * precondition states is a refusal, because a weaker condition admits such an item.
 */
import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import {
    array,
    at as atOf,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    item as itemOf,
    legacy,
    meet,
    narrow,
    nullable,
    number,
    object,
    opaque,
    optional,
    type Precondition,
    preconditions as preconditionsOf,
    ref,
    refine,
    scope,
    set,
    string,
    union,
} from '../../codec'
import { guardAt, sideOf } from '../../scoped'
import type { Term } from '../../term'

describe('the preconditions of a path are the stored admission of each clause', () => {
    it('a path with no clause has no precondition', () => {
        const Plain = itemOf(object({ a: object({ b: string }) }))
        expect(preconditionsOf(atOf(Plain, ['a', 'b']))).toEqual([])
    })

    it('a string tag pins the stored text', () => {
        const M = itemOf(
            object({
                m: discriminatedUnion('tag', [
                    object({ tag: string('A'), only: number }),
                    object({ tag: string('B'), shared: string }),
                ]),
            }),
        )
        expect(
            preconditionsOf(
                atOf(narrow(atOf(M, ['m']), object({ tag: string('A') })), [
                    'only',
                ]),
            ),
        ).toEqual([{ segments: ['m', 'tag'], in: [{ S: 'A' }] }])
    })

    const Numeric = itemOf(
        object({
            u: union([
                object({ k: number(1), a: string }),
                object({ k: number(2), b: string }),
            ]),
        }),
    )

    it('a numeric tag pins the stored numeral, not the number', () => {
        expect(
            preconditionsOf(
                atOf(narrow(atOf(Numeric, ['u']), object({ k: number(1) })), [
                    'a',
                ]),
            ),
        ).toEqual([{ segments: ['u', 'k'], in: [{ N: '1' }] }])
    })

    /**
     * A slice reads its guard here. The clause keeps no option, and each option stores `N "1"`, so the
     * stored view of the clause admits an item of a dropped option. The codec is the bottom, and its
     * guard is the empty disjunction, which holds on no item.
     */
    it('a decimal tag separates each number tag, so the place is the bottom and its guard holds on no item', () => {
        const none = narrow(atOf(Numeric, ['u']), object({ k: decimal('1') }))
        // @ts-expect-error the bottom admits no value
        expect(none.encode('x')).toBeInstanceOf(CodecError)
        expect(preconditionsOf(none)).toEqual([{ or: [] }])
    })

    /**
     * The clause `decimal('1')` drops the option tagged `number(1)`, because the two write `'1'` and
     * `1`. Both store `N "1"`, so `u.k IN [N "1"]` admits an item of the dropped option. The guard reads
     * the options and not the clause: the kept option requires `b`, and the closed dropped option
     * declares no `b`.
     */
    it('a guard tells the options apart by a name where both options store one tag value', () => {
        const Shared = itemOf(
            object({
                u: union([
                    object({ k: number(1), a: string }),
                    object({ k: decimal('1'), b: number }),
                ]),
            }),
        )
        const b = atOf(
            narrow(atOf(Shared, ['u']), object({ k: decimal('1') })),
            ['b'],
        )
        expect(b.unsafeEncode(5)).toEqual({ N: '5' })
        expect(preconditionsOf(b)).toEqual([
            { segments: ['u', 'b'], exists: true },
        ])
    })

    it('a presence clause states that the attribute exists', () => {
        const Untagged = itemOf(
            object({
                u: union([object({ a: string }), object({ b: number })]),
            }),
        )
        expect(
            preconditionsOf(
                atOf(narrow(atOf(Untagged, ['u']), object({ a: opaque })), [
                    'a',
                ]),
            ),
        ).toEqual([{ segments: ['u', 'a'], exists: true }])
    })

    it('a base clause states the stored member', () => {
        const ByMember = itemOf(
            object({
                u: union([
                    object({ tag: string('A'), v: decimal }),
                    object({ tag: string('B'), v: boolean }),
                ]),
            }),
        )
        expect(
            preconditionsOf(
                meet(atOf(ByMember, ['u']), object({ v: decimal })),
            ),
        ).toEqual([
            { segments: ['u'], type: 'M' },
            { segments: ['u', 'v'], type: 'N' },
        ])
    })

    it('a clause on a nested union states its precondition at the path of that union', () => {
        const Nested = itemOf(
            object({
                u: discriminatedUnion('tag', [
                    object({
                        tag: string('OUTER'),
                        inner: discriminatedUnion('kind', [
                            object({ kind: string('x'), x: number }),
                            object({ kind: string('y'), y: string }),
                        ]),
                    }),
                    object({ tag: string('FLAT'), flat: string }),
                ]),
            }),
        )
        expect(
            preconditionsOf(
                atOf(
                    narrow(
                        atOf(
                            narrow(
                                atOf(Nested, ['u']),
                                object({
                                    tag: string('OUTER'),
                                }),
                            ),
                            ['inner'],
                        ),
                        object({ kind: string('x') }),
                    ),
                    ['x'],
                ),
            ),
        ).toEqual([
            { segments: ['u', 'tag'], in: [{ S: 'OUTER' }] },
            { segments: ['u', 'inner', 'kind'], in: [{ S: 'x' }] },
        ])
    })

    it('two clauses on one path are a conjunction of their preconditions', () => {
        const Two = itemOf(
            object({
                u: union([
                    object({
                        kind: string('pet'),
                        size: string('large'),
                        pen: number,
                    }),
                    object({
                        kind: string('pet'),
                        size: string('small'),
                        cage: string,
                    }),
                    object({
                        kind: string('food'),
                        size: string('large'),
                        bag: string,
                    }),
                ]),
            }),
        )
        expect(
            preconditionsOf(
                atOf(
                    narrow(
                        narrow(
                            atOf(Two, ['u']),
                            object({ kind: string('pet') }),
                        ),
                        object({
                            size: string('large'),
                        }),
                    ),
                    ['pen'],
                ),
            ),
        ).toEqual([
            { segments: ['u', 'kind'], in: [{ S: 'pet' }] },
            { segments: ['u', 'size'], in: [{ S: 'large' }] },
        ])
    })

    it('a nested clause is open at each level, so it gives a type precondition at each level', () => {
        const Nested = itemOf(
            object({
                u: union([
                    object({ data: object({ n: number }), tag: string }),
                    object({ data: string, tag: string }),
                ]),
            }),
        )
        expect(
            preconditionsOf(
                meet(
                    atOf(Nested, ['u']),
                    object({ data: object({ n: number }) }),
                ),
            ),
        ).toEqual([
            { segments: ['u'], type: 'M' },
            { segments: ['u', 'data'], type: 'M' },
            { segments: ['u', 'data', 'n'], type: 'N' },
        ])
    })

    /**
     * **A recursion holds no adapter, so a refinement of a recursion keeps its predicate in the
     * stored view.** The walk of the stored view reads each term of the cycle once. A refinement
     * that the view drops would leave the list below it, and the refusal would name a list.
     */
    it('a refinement of a recursion below the top keeps its predicate, so the clause stores a refinement', () => {
        type Nest = readonly Nest[]
        const { Nest } = scope({ Nest: array(ref('Nest')) })
        const Filled = refine(Nest, (v): v is Nest => v.length > 0)
        const Drawing = itemOf(
            object({
                u: union([
                    object({ shape: Nest, tag: string }),
                    object({ shape: string, tag: string }),
                ]),
            }),
        )
        const preconditions = preconditionsOf(
            meet(atOf(Drawing, ['u']), object({ shape: Filled })),
        )
        expect(preconditions).toBeInstanceOf(CodecError)
        expect(String(preconditions)).toMatch(
            /'u\.shape' gives no exact precondition: the clause stores a refinement/,
        )
    })
})

/**
 * **What a condition expression answers on a stored item**: each precondition holds at its path. The
 * store compares an `N` as a number, and each `N` in these items is already normal.
 */
const holds = (
    item: Readonly<Record<string, AttributeValue>>,
    preconditions: readonly Precondition[],
): boolean =>
    preconditions.every((precondition): boolean => {
        // a condition expression is two valued: an atom at an absent path is false, and `NOT` negates it
        if ('not' in precondition) return !holds(item, [precondition.not])
        if ('or' in precondition)
            return precondition.or.some((one) => holds(item, [one]))
        if ('and' in precondition) return holds(item, precondition.and)
        let at: AttributeValue | undefined
        for (const segment of precondition.segments) {
            at =
                at === undefined
                    ? item[segment]
                    : 'M' in at && at.M !== undefined
                      ? at.M[segment]
                      : 'L' in at &&
                          at.L !== undefined &&
                          typeof segment === 'number'
                        ? at.L[segment]
                        : undefined
            if (at === undefined) return false
        }
        if ('in' in precondition) {
            return precondition.in.some(
                (one) => JSON.stringify(one) === JSON.stringify(at),
            )
        }
        if ('type' in precondition)
            return at !== undefined && precondition.type in at
        return at !== undefined
    })

describe('a write at a narrowed path is safe only under its preconditions', () => {
    const M = itemOf(
        object({
            m: discriminatedUnion('tag', [
                object({ tag: string('A'), only: number }),
                object({ tag: string('B'), shared: string }),
            ]),
        }),
    )
    const itemA = M.unsafeEncode({ m: { tag: 'A', only: 1 } })
    const itemB = M.unsafeEncode({ m: { tag: 'B', shared: 's' } })

    it('refuses the write on an item of the dropped option, which the write would leave unreadable', () => {
        const only = atOf(
            narrow(atOf(M, ['m']), object({ tag: string('A') })),
            ['only'],
        )
        const preconditions = preconditionsOf(only)
        if (preconditions instanceof CodecError) throw preconditions
        const wrote = only.unsafeEncode(7)
        // the write at the path, as `UpdateItem` sets `m.only`
        const written = (item: typeof itemA) => ({
            ...item,
            m: { M: { ...(item.m as { M: object }).M, only: wrote } },
        })
        // without the preconditions, the write leaves the item of `B` unreadable
        expect(M.decode(written(itemB) as never)).toBeInstanceOf(CodecError)
        // under the preconditions, the store refuses that write and accepts the write on `A`
        expect(holds(itemB, preconditions)).toBe(false)
        expect(holds(itemA, preconditions)).toBe(true)
        expect(M.decode(written(itemA) as never)).not.toBeInstanceOf(CodecError)
    })
})

/**
 * **The guard of a position states the stored admission of the clause there, and says where it
 * is inexact.** Each kind that the clause cannot pin exactly names itself, so a refusal tells the
 * caller what the clause stores.
 */
describe('the guard of a position names what the clause cannot pin exactly', () => {
    const guard = (codec: { readonly def: Term }) => {
        const side = sideOf(codec.def, 'raw')
        if (side === undefined) throw new Error('the term has a flat scope')
        return guardAt(
            side,
            { kind: 'entry', j: side.root },
            [],
            side.bodies.length + 1,
        )
    }
    const why = (codec: { readonly def: Term }) => guard(codec).inexact?.what
    const notLiterals = 'a union of terms that are not literals at one base'

    /**
     * **A key over an older reader states that the attribute exists**, as the model's `termPreAt`
     * does at `legacy`: the older reader reads every attribute, so the stored view of the key is
     * `opaque`. A refusal here states a rule that the model does not state.
     */
    it('a key over an older reader whose terms are opaque states that the attribute exists', () => {
        const older = legacy({ current: opaque, older: opaque })
        const open = object({ a: older }, [string, optional(opaque)])
        expect(why(open)).toBeUndefined()
        expect(guard(open).conjuncts).toEqual([
            { segments: [], type: 'M' },
            { segments: ['a'], exists: true },
        ])
    })

    it('names a key over an older reader whose terms read some attributes only', () => {
        const older = legacy({ current: string, older: string })
        expect(why(object({ a: older }, [string, optional(opaque)]))).toMatch(
            /an older reading whose terms read some attributes/,
        )
    })

    it('names a list and a set, which the guard does not pin', () => {
        expect(why(array(string))).toBe('a list')
        expect(why(set(string))).toBe('a set')
    })

    it('names a union that holds a term that is no literal', () => {
        expect(why(nullable(string))).toBe(notLiterals)
        expect(guard(union([string('A'), number]))).toEqual({
            conjuncts: [],
            inexact: { segments: [], what: notLiterals },
        })
    })

    it('holds the literals that each option pins at a path, in the order of the options', () => {
        const tags = union([
            object({ k: string('A') }),
            object({ k: string('B') }),
        ])
        expect(guard(tags)).toEqual({
            conjuncts: [{ segments: ['k'], in: [{ S: 'A' }, { S: 'B' }] }],
            inexact: { segments: [], what: notLiterals },
        })
    })

    it('names an object whose open block stores a value, and accepts one whose block stores anything', () => {
        expect(why(object({}, [string, optional(string)]))).toBe(
            'a closed object',
        )
        expect(why(object({}, [string, optional(opaque)]))).toBeUndefined()
    })

    it('names a key that is not required, and states no type for it', () => {
        const open = object({ a: optional(string) }, [string, optional(opaque)])
        expect(guard(open)).toEqual({
            conjuncts: [{ segments: [], type: 'M' }],
            inexact: {
                segments: [],
                what: "an object whose key 'a' is not required",
            },
        })
    })
})

describe('the guard of a narrow at a union with no tag', () => {
    const U = itemOf(
        object({
            u: union([
                object({ a: string('A'), nick: optional(string) }),
                object({ b: number }),
            ]),
        }),
    )

    it('a narrow that keeps each option has no precondition, because it keeps each item', () => {
        // the clause would state `nick` of type `S`, and an item `{ b: 1 }` holds no `nick`
        expect(
            preconditionsOf(
                narrow(atOf(U, ['u']), object({ nick: optional(string) })),
            ),
        ).toEqual([])
    })

    it('a clause that does not require a key refuses its precondition, because each condition holds only where the attribute exists', () => {
        // `{ a: 'A' }` is an item of the kept option, and `u.nick` of type `S` refuses it
        expect(
            String(
                preconditionsOf(
                    meet(
                        atOf(U, ['u']),
                        object({ a: string('A'), nick: optional(string) }),
                    ),
                ),
            ),
        ).toMatch(
            /'u' gives no exact precondition: the clause stores an object whose key 'nick' is not required/,
        )
    })
})
