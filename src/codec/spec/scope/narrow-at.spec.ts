/**
 * An attribute two variants store differently, and where narrowing does and does not reach.
 *
 * An entity whose `from` is an `OwnerParty` in one variant and a `StaffParty` in another puts two
 * codecs at one attribute name. Where variants disagree about how an attribute is stored, the name
 * alone does not say which codec to encode with, and `at` reports that rather than guessing.
 *
 * `narrow` settles it where the clause narrows the frontier to options that agree: the walk of `at`
 * keeps each option that the clause does not separate.
 */
import { describe, expect, it } from 'vitest'
import type { AttributeCodec, AttributeOf, Decoded } from '../../codec'
import {
    array,
    at as atOf,
    CodecError,
    decimal,
    discriminatedUnion,
    drop,
    fill,
    held,
    item as itemOf,
    narrow,
    number,
    object,
    opaque,
    optional,
    path,
    preconditions,
    ref,
    refine,
    scope,
    string,
    termOf,
    union,
    valueKinds,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import { narrowResult } from '../../scopePath'

const OpCodec = discriminatedUnion('type', [
    object({ type: string('SHIPMENT'), amount: decimal, note: string }),
    object({ type: string('COUNTER'), amount: string, note: string }),
])

const Entity = itemOf(object({ op: OpCodec }))

describe('where the variants disagree', () => {
    it('is reported rather than guessed', () => {
        // @ts-expect-error the variants declare `amount` differently, so the path refuses at the type as on use
        const ambiguous = atOf(Entity, ['op', 'amount'])
        expect(() => ambiguous.unsafeEncode('1.5')).toThrow(CodecError)
    })

    it('is a refusal that the safe halves return, not a throw', () => {
        // @ts-expect-error the variants declare `amount` differently, so the path refuses at the type as on use
        const ambiguous = atOf(Entity, ['op', 'amount'])
        const written = ambiguous.encode('1.5')
        const read = ambiguous.decode({ S: '1.5' })
        expect(written).toBeInstanceOf(CodecError)
        expect(read).toBeInstanceOf(CodecError)
        expect(String(written)).toMatch(
            /declared differently in different variants/,
        )
        expect(String(read)).toMatch(
            /declared differently in different variants/,
        )
    })

    it('says where to go instead', () => {
        expect(() =>
            // @ts-expect-error the variants declare `amount` differently, so the path refuses at the type as on use
            atOf(Entity, ['op', 'amount']).unsafeEncode('1.5'),
        ).toThrow(
            /Call `narrow\(object\(\{\.\.\.\}\)\)` to keep the variants that agree, for example `narrow\(object\(\{ type: string\('A'\) \}\)\)`/,
        )
    })

    /**
     * And it says nothing about *what* is there, because there is no single thing. This used to be
     * a `Def` kind — a definition, in a language of codec definitions, for something that was
     * not a codec — so every reader of a definition had to carry a case for it.
     *
     * **The rule is that this codec writes nothing and reads nothing, and the assertions are that
     * rule.** It used to be asserted as `def === undefined`, which was the implementation of the
     * rule rather than the rule, and then as `custom`, "a pair of functions, nothing beneath".
     * `custom` is gone with its constructor, and it was the only definition whose `valueKinds`
     * answered *unknown*. What is left says the truth about this codec rather than declining to:
     * both halves throw, so it admits no value, which is what `never` means and what `valueKinds`
     * now reports. `member` still answers nothing, which is the half `at` cares about.
     */
    it('describes nothing readable, because there is no one codec to describe', () => {
        // @ts-expect-error the variants declare `amount` differently, so the path refuses at the type as on use
        const ambiguous = atOf(Entity, ['op', 'amount'])
        expect(valueKinds(ambiguous.def)).toEqual([])
        expect(ambiguous.def.kind).toBe('never')
        // the path half is untouched, which is what `at` is most often for
        expect(path(ambiguous)).toBe('op.amount')
    })

    it('is settled by a clause that keeps the options that agree, with the path unchanged', () => {
        const asString = atOf(
            narrow(atOf(Entity, ['op']), object({ type: string('COUNTER') })),
            ['amount'],
        )
        const asNumber = atOf(
            narrow(atOf(Entity, ['op']), object({ type: string('SHIPMENT') })),
            ['amount'],
        )
        expect(path(asString)).toBe('op.amount')
        expect(asString.unsafeEncode('1.5')).toEqual({ S: '1.5' })
        expect(asNumber.unsafeEncode('1.5')).toEqual({ N: '1.5' })
    })
})

describe('where they agree, or only one declares it', () => {
    it('resolves an attribute the variants store the same way', () => {
        expect(atOf(Entity, ['op', 'note']).unsafeEncode('hello')).toEqual({
            S: 'hello',
        })
    })

    it('resolves an attribute only one variant has, under the clause that keeps that variant', () => {
        const M = itemOf(
            object({
                m: discriminatedUnion('tag', [
                    object({ tag: string('A'), only: number }),
                    object({ tag: string('B'), shared: string }),
                ]),
            }),
        )
        expect(
            atOf(narrow(atOf(M, ['m']), object({ tag: string('A') })), [
                'only',
            ]).unsafeEncode(7),
        ).toEqual({ N: '7' })
    })
})

/**
 * Narrowing keeps each option that the clause does not separate. It is not the slice, which keeps
 * only the options that the clause describes: a pin `'A' | 'B'` and an option with no pin both stay
 * under the clause `'A'`, because each admits a value that the clause admits.
 */
describe('a clause narrows the frontier of `at`', () => {
    const Pinned = itemOf(
        object({
            u: union([
                object({ tag: string('A'), a: number }),
                object({ tag: string('A', 'B'), ab: number }),
                object({ tag: string('B'), b: string }),
                object({ tag: string, free: number }),
            ]),
        }),
    )
    const isA = object({ tag: string('A') })

    it('keeps an option whose pin the clause does not separate', () => {
        // the second clause keeps the one option that declares the name, so the path resolves only
        // where the first clause kept that option
        const ab = atOf(
            narrow(narrow(atOf(Pinned, ['u']), isA), object({ ab: number })),
            ['ab'],
        )
        const free = atOf(
            narrow(narrow(atOf(Pinned, ['u']), isA), object({ free: number })),
            ['free'],
        )
        expect(ab.unsafeEncode(1)).toEqual({ N: '1' })
        expect(free.unsafeEncode(2)).toEqual({ N: '2' })
    })

    it('drops an option whose pin the clause separates', () => {
        // @ts-expect-error the clause separates the option that declares `b`
        const dropped = () => atOf(narrow(atOf(Pinned, ['u']), isA), ['b'])
        expect(dropped).toThrow(/no attribute is declared at 'u\.b'/)
    })

    // A write at the place replaces the value, so the options that a clause keeps are one codec, the
    // union of the kept options, at the type and at run time
    it('a narrow that keeps two options is one codec at its place', () => {
        const place = narrow(atOf(Pinned, ['u']), isA)
        expect(place.encode({ tag: 'A', a: 1 })).not.toBeInstanceOf(CodecError)
        expect(
            atOf(place, []).encode({ tag: 'A', free: 2 }),
        ).not.toBeInstanceOf(CodecError)
        // @ts-expect-error the clause separates the option that declares `b`
        expect(place.encode({ tag: 'B', b: 'x' })).toBeInstanceOf(CodecError)
    })

    // A union on a cycle stays one option of the union that holds it. `narrow` keeps a set of the
    // options of the place, and narrowing the kept set again by the same pattern keeps the same set
    it('narrow keeps the frame of a union where it keeps one option, so a second narrow by the same pattern keeps the same option', () => {
        const { Holder } = scope({
            Node: union([number, object({ m: ref('Node') })]),
            Holder: object({ u: union([string, ref('Node')]) }),
        })
        const P = object({ m: number })
        const once = narrow(atOf(itemOf(Holder), ['u']), P)
        const twice = narrow(once, P)
        const one: Decoded<typeof twice> = 1
        expect(once.encode(one)).toEqual({ N: '1' })
        expect(twice.encode(one)).toEqual({ N: '1' })
        // the type of `drop` is `never` here, as the run time keeps no option
        expect(drop(once, P).encode(one as never)).toBeInstanceOf(CodecError)
    })

    // A narrow keeps whole options, so its guard is the set of the items of the kept options. At a
    // dissection the tag of the kept options states that set, and the clause does not
    it('the guard of a narrow at a dissection is the tag of the kept options, and not the clause', () => {
        const Tagged = itemOf(
            object({
                u: discriminatedUnion('k', [
                    object({ k: string('A'), x: string }),
                    object({ k: string('B'), x: number }),
                    object({ k: string('C'), x: string('b') }),
                ]),
            }),
        )
        // `x: string` meets `x: 'a'`, so the narrow keeps the option of 'A' whole, with `x: 'zz'`
        const kept = narrow(atOf(Tagged, ['u']), object({ x: string('a') }))
        expect(kept.encode({ k: 'A', x: 'zz' })).not.toBeInstanceOf(CodecError)
        expect(preconditions(kept)).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'A' }] },
        ])
    })

    it('a narrow that keeps an option that holds each item of a dropped option needs no guard', () => {
        const Any = itemOf(
            object({
                u: discriminatedUnion('k', [
                    object({ k: string('A'), v: opaque }),
                    object({ k: string('B'), v: object({ x: number }) }),
                ]),
            }),
        )
        // the place `u.v` holds `opaque` and the object. `string` separates the object and meets
        // `opaque`, and `opaque` holds each item of the object
        const kept = narrow(
            // @ts-expect-error the variants declare `v` differently, so the path refuses at the type, and the narrow settles it at run time
            atOf(Any, ['u', 'v']),
            string,
        )
        expect(kept.encode({ x: 'a' } as never)).not.toBeInstanceOf(CodecError)
        expect(preconditions(kept)).toEqual([])
    })

    it('a narrow that keeps each option of a dissection needs no guard', () => {
        const Tagged = itemOf(
            object({
                u: discriminatedUnion('k', [
                    object({ k: string('A'), x: string }),
                    object({ k: string('B'), x: number }),
                ]),
            }),
        )
        expect(
            preconditions(narrow(atOf(Tagged, ['u']), object({ k: string }))),
        ).toEqual([])
    })

    // The kept options of a narrow are one codec of the place, and no option is the bottom, as
    // `extract` of nothing gives. A clause adds no segment, so the path is not vacant
    it('a narrow that keeps no option gives the bottom, as extract of nothing does', () => {
        const Tagged = itemOf(
            object({
                u: discriminatedUnion('k', [
                    object({ k: string('A'), x: string }),
                    object({ k: string('B'), x: number }),
                ]),
            }),
        )
        const none = narrowResult(
            atOf(Tagged, ['u']),
            object({ k: string('Z') }),
        )
        if (none instanceof CodecError) expect.unreachable(none.message)
        expect(termOf(none).kind).toBe('never')
        // a narrow of the bottom keeps no option, so the type and the run time give the bottom again
        const twice = narrow(
            narrow(atOf(Tagged, ['u']), object({ k: string('Z') })),
            object({ k: string('A') }),
        )
        expect(termOf(twice).kind).toBe('never')
        expect(
            narrow(atOf(Tagged, ['u']), object({ k: string('Z') })).encode(
                // @ts-expect-error the bottom admits no value
                { k: 'A', x: 'a' },
            ),
        ).toBeInstanceOf(CodecError)
    })

    // `item` reads a row through an object or a union, and the bottom reads no row
    it('a narrow that keeps no option at the root of an item gives the bottom', () => {
        const Pet = itemOf(
            union([
                object({ kind: string('dog') }),
                object({ kind: string('cat') }),
            ]),
        )
        const none = narrowResult(
            atOf(Pet, []),
            object({ kind: string('bird') }),
        )
        if (none instanceof CodecError) expect.unreachable(none.message)
        expect(termOf(none).kind).toBe('never')
    })

    // The guard of a narrow is the set of the items of the kept options. A narrow that keeps no option
    // keeps no item, so its guard is the empty disjunction, as the codec is the bottom
    it('a narrow that keeps no option of a dissection has the guard that holds on no item', () => {
        const Tagged = itemOf(
            object({
                u: discriminatedUnion('k', [
                    object({ k: string('A'), x: string }),
                    object({ k: string('B'), x: number }),
                ]),
            }),
        )
        const none = narrow(atOf(Tagged, ['u']), object({ k: string('Z') }))
        expect(preconditions(none)).toEqual([{ or: [] }])
    })

    it('narrows a union with no tag by the presence of a key', () => {
        const Line = itemOf(
            object({
                leg: union([
                    object({ petId: string, price: string }),
                    object({ petIds: array(string), price: number }),
                ]),
            }),
        )
        const bundle = atOf(
            narrow(atOf(Line, ['leg']), object({ petIds: array(string) })),
            ['price'],
        )
        const single = atOf(
            narrow(atOf(Line, ['leg']), object({ petId: string })),
            ['price'],
        )
        expect(path(bundle)).toBe('leg.price')
        expect(bundle.unsafeEncode(3)).toEqual({ N: '3' })
        expect(single.unsafeEncode('3')).toEqual({ S: '3' })
    })

    it('narrow takes a pattern of any kind, as extract does', () => {
        const Value = itemOf(object({ v: union([string, number]) }))
        const text = narrow(atOf(Value, ['v']), string)
        expect(text.encode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the pattern separates the number option, so the type keeps the string option alone
        expect(text.encode(1)).toBeInstanceOf(CodecError)
        const shipments = narrow(
            atOf(Entity, ['op']),
            union([object({ type: string('SHIPMENT') })]),
        )
        expect(
            shipments.encode({ type: 'SHIPMENT', amount: '1.5', note: 'n' }),
        ).not.toBeInstanceOf(CodecError)
        // a list pattern separates each object option, so the narrow keeps the bottom
        expect(termOf(narrow(atOf(Entity, ['op']), array(string))).kind).toBe(
            'never',
        )
    })

    it('a union pattern keeps each option that one of its options keeps, as narrowing keeps joins', () => {
        const Three = itemOf(
            object({
                u: union([
                    object({ a: string }),
                    object({ b: number }),
                    object({ c: string }),
                ]),
            }),
        )
        const ac = narrow(
            atOf(Three, ['u']),
            union([object({ a: string }), object({ c: string })]),
        )
        expect(ac.encode({ a: 'q' })).toEqual({ M: { a: { S: 'q' } } })
        expect(ac.encode({ c: 'q' })).toEqual({ M: { c: { S: 'q' } } })
        // @ts-expect-error the pattern separates the option `{ b }`, in the type as at run time
        expect(ac.encode({ b: 1 })).toBeInstanceOf(CodecError)
    })

    it('the guard of a union pattern is the guard of the options that the pattern keeps', () => {
        const Value = itemOf(object({ v: union([string, number]) }))
        expect(preconditions(narrow(atOf(Value, ['v']), string))).toEqual([
            { segments: ['v'], type: 'S' },
        ])
        const Tagged = itemOf(
            object({
                t: discriminatedUnion('k', [
                    object({ k: string('A'), x: string }),
                    object({ k: string('B'), y: number }),
                    object({ k: string('C'), z: string }),
                ]),
            }),
        )
        // at a union with a tag, the tag of the kept options states the guard, whatever the pattern
        expect(
            preconditions(
                narrow(
                    atOf(Tagged, ['t']),
                    union([
                        object({ k: string('A') }),
                        object({ k: string('C') }),
                    ]),
                ),
            ),
        ).toEqual([{ segments: ['t', 'k'], in: [{ S: 'A' }, { S: 'C' }] }])
        // at a union with no tag, a union pattern that drops an option states a disjunction: a name
        // that each kept option requires and the dropped option does not store
        const Three = itemOf(
            object({
                u: union([
                    object({ a: string }),
                    object({ b: number }),
                    object({ c: string }),
                ]),
            }),
        )
        const either = preconditions(
            narrow(
                atOf(Three, ['u']),
                union([object({ a: string }), object({ c: string })]),
            ),
        )
        expect(either).toEqual([
            {
                or: [
                    { segments: ['u', 'a'], exists: true },
                    { segments: ['u', 'c'], exists: true },
                ],
            },
        ])
    })

    it('refuses at the call a segment below a clause that keeps no option, because the bottom declares no attribute', () => {
        const none = narrow(
            atOf(Entity, ['op']),
            object({ type: string('REFUND') }),
        )
        // @ts-expect-error the clause keeps no member, so the place offers no name
        expect(() => atOf(none, ['note'])).toThrow(
            /no attribute is declared at 'op.note'/,
        )
    })
})

/**
 * **The type and the walk of `at` narrow on the caller side.** A clause keeps an option that writes
 * a value that the clause writes: the functor `∃_π` on the values, on the leg that `extract` reads.
 * `number(1)` writes `1` and `decimal('1')` writes `'1'`, so the two separate, although each stores
 * `N "1"`. Each case asserts that the member the type keeps is the member the walk keeps, and that
 * the member the type drops is a refusal at run time.
 */
describe('the type and the walk of `at` agree on the caller side', () => {
    const nested = object({ nested: number })
    const z = object({ z: string })
    const NumberOrString = itemOf(
        object({
            u: union([
                object({ k: string('x'), n: string }),
                object({ k: string('y'), n: number }),
            ]),
        }),
    )
    const MapOrString = itemOf(
        object({
            u: union([
                object({ tag: string('F'), data: string }),
                object({ tag: string('D'), data: nested }),
            ]),
        }),
    )
    const MapOrDecimal = itemOf(
        object({
            u: union([
                object({ tag: string('F'), data: decimal }),
                object({ tag: string('D'), data: nested }),
            ]),
        }),
    )
    const NumberTags = itemOf(
        object({
            u: union([
                object({ k: number(1), a: string }),
                object({ k: number(2), a: number }),
            ]),
        }),
    )
    const DecimalTags = itemOf(
        object({
            u: union([
                object({ k: decimal('1'), a: string }),
                object({ k: decimal('2'), a: number }),
            ]),
        }),
    )
    const NativeOrString = itemOf(
        object({
            u: union([
                object({ tag: string('A'), v: dynamoNumber }),
                object({ tag: string('B'), v: string }),
            ]),
        }),
    )
    const DecimalOrMap = itemOf(
        object({
            u: union([
                object({ tag: string('A'), v: decimal }),
                object({ tag: string('B'), v: z }),
            ]),
        }),
    )
    const DecimalOrString = itemOf(
        object({
            u: union([
                object({ tag: string('A'), v: decimal }),
                object({ tag: string('B'), v: string }),
            ]),
        }),
    )

    /**
     * The adapter hands the caller `'A'` alone, so its caller view is the literal, and the clause on
     * `'B'` separates it as it separates the literal `'A'`.
     */
    it('a clause drops a member whose adapter hands the caller another literal, as the walk drops it', () => {
        // the adapter stores any string, but it writes only 'A'
        const tagA = held(string, string('A'), {
            encode: (v: 'A') => v,
            decode: (v: string) =>
                v === 'A'
                    ? ('A' as const)
                    : new CodecError(`'${v}' is not 'A'`),
        })
        const AdapterOrB = itemOf(
            object({
                u: union([
                    object({ k: tagA, a: string }),
                    object({ k: string('B'), b: string }),
                ]),
            }),
        )
        expect(() =>
            atOf(narrow(atOf(AdapterOrB, ['u']), object({ k: string('B') })), [
                // @ts-expect-error the clause separates the member that writes 'A', and no kept member has `a`
                'a',
            ]),
        ).toThrow(/no attribute is declared at 'u.a'/)
        const LiteralOrB = itemOf(
            object({
                u: union([
                    object({ k: string('A'), a: string }),
                    object({ k: string('B'), b: string }),
                ]),
            }),
        )
        expect(() =>
            atOf(narrow(atOf(LiteralOrB, ['u']), object({ k: string('B') })), [
                // @ts-expect-error the clause separates the member that pins 'A', and no kept member has `a`
                'a',
            ]),
        ).toThrow(/no attribute is declared at 'u.a'/)
    })

    // No test reads a predicate, so at a refinement narrowing contains `∃_π` and is not equal to it
    it('narrow keeps an option whose refinement writes no value of the clause, because no test reads a predicate', () => {
        const onlyB = refine(string('a', 'b'), (v): v is 'b' => v === 'b')
        const kept = narrow(
            union([object({ k: onlyB }), object({ k: string('c') })]),
            object({ k: string('a') }),
        )
        // the option writes no value of the clause, and the host keeps it
        expect(kept.encode({ k: 'b' })).not.toBeInstanceOf(CodecError)
    })

    it('a clause drops a member pinned through a refinement of a literal, as the walk drops it', () => {
        // the stored view of a refinement is the literal under the predicate, so 'B' separates it
        const onlyA = refine(string('A', 'C'), (v): v is 'A' => v === 'A')
        const RefinedOrB = itemOf(
            object({
                u: union([
                    object({ k: onlyA, a: number }),
                    object({ k: string('B'), a: string }),
                ]),
            }),
        )
        const a = atOf(
            narrow(atOf(RefinedOrB, ['u']), object({ k: string('B') })),
            ['a'],
        )
        expect(a.unsafeEncode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the clause separates the member that stores a number at `a`
        expect(a.encode(3)).toBeInstanceOf(CodecError)
    })

    it('an adapter clause keeps the member that stores its attribute', () => {
        const k = atOf(
            narrow(atOf(NumberOrString, ['u']), object({ n: number })),
            ['k'],
        )
        expect(k.unsafeEncode('y')).toEqual({ S: 'y' })
        // @ts-expect-error the clause separates the member that stores `S`
        expect(k.encode('x')).toBeInstanceOf(CodecError)
    })

    it('a map clause drops the member that stores a string', () => {
        const tag = atOf(
            narrow(atOf(MapOrString, ['u']), object({ data: nested })),
            ['tag'],
        )
        expect(tag.unsafeEncode('D')).toEqual({ S: 'D' })
        // @ts-expect-error the clause separates the member that stores `S`
        expect(tag.encode('F')).toBeInstanceOf(CodecError)
    })

    it('a map clause drops the member that stores a decimal', () => {
        const tag = atOf(
            narrow(atOf(MapOrDecimal, ['u']), object({ data: nested })),
            ['tag'],
        )
        expect(tag.unsafeEncode('D')).toEqual({ S: 'D' })
        // @ts-expect-error the clause separates the member that stores `N`
        expect(tag.encode('F')).toBeInstanceOf(CodecError)
    })

    it('a numeric tag keeps the option with its pin', () => {
        const a = atOf(
            narrow(atOf(NumberTags, ['u']), object({ k: number(1) })),
            ['a'],
        )
        expect(a.unsafeEncode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the clause separates the option pinned at 2
        expect(a.encode(3)).toBeInstanceOf(CodecError)
    })

    it('a decimal tag keeps the option with its pin', () => {
        const a = atOf(
            narrow(atOf(DecimalTags, ['u']), object({ k: decimal('1') })),
            ['a'],
        )
        expect(a.unsafeEncode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the clause separates the option pinned at 2
        expect(a.encode(3)).toBeInstanceOf(CodecError)
    })

    it('a numeric pin separates the decimal pins, although one stores the same text', () => {
        const none = narrow(atOf(DecimalTags, ['u']), object({ k: number(1) }))
        // @ts-expect-error the clause keeps no member: the pins write '1' and '2', and the clause writes 1
        expect(() => atOf(none, ['a'])).toThrow(CodecError)
    })

    it('a `number` clause keeps a native number and drops a string', () => {
        const tag = atOf(
            narrow(atOf(NativeOrString, ['u']), object({ v: number })),
            ['tag'],
        )
        expect(tag.unsafeEncode('A')).toEqual({ S: 'A' })
        // @ts-expect-error the clause separates the member that stores `S`
        expect(tag.encode('B')).toBeInstanceOf(CodecError)
    })

    it('a `decimal` clause keeps a string and drops a native number, because a decimal writes text', () => {
        const tag = atOf(
            narrow(atOf(NativeOrString, ['u']), object({ v: decimal })),
            ['tag'],
        )
        expect(tag.unsafeEncode('B')).toEqual({ S: 'B' })
        // @ts-expect-error the clause separates the member that writes a DynamoNumber
        expect(tag.encode('A')).toBeInstanceOf(CodecError)
    })

    it('a map clause drops a decimal and keeps the map', () => {
        const tag = atOf(narrow(atOf(DecimalOrMap, ['u']), object({ v: z })), [
            'tag',
        ])
        expect(tag.unsafeEncode('B')).toEqual({ S: 'B' })
        // @ts-expect-error the clause separates the member that stores `N`
        expect(tag.encode('A')).toBeInstanceOf(CodecError)
    })

    it('a `decimal` clause keeps a string, because both write text', () => {
        const tag = atOf(
            narrow(atOf(DecimalOrString, ['u']), object({ v: decimal })),
            // @ts-expect-error both members stay, and each pins its own tag
            ['tag'],
        )
        expect(tag.encode('A')).toEqual(
            expect.objectContaining({
                message: expect.stringMatching(/declared differently/),
            }),
        )
    })

    it('a `string` clause keeps a decimal, because both write text', () => {
        const tag = atOf(
            narrow(atOf(DecimalOrString, ['u']), object({ v: string })),
            // @ts-expect-error both members stay, and each pins its own tag
            ['tag'],
        )
        expect(tag.encode('A')).toEqual(
            expect.objectContaining({
                message: expect.stringMatching(/declared differently/),
            }),
        )
    })

    it('a `number` clause separates a decimal and a map, because neither writes a number', () => {
        const none = narrow(atOf(DecimalOrMap, ['u']), object({ v: number }))
        // @ts-expect-error the clause keeps no member: a decimal writes text, and a map an object
        expect(() => atOf(none, ['tag'])).toThrow(CodecError)
    })

    /**
     * A caller writes a `fill` name, so the caller view reads the name as required, although the store
     * may lack it. The clause separates the member whose required name holds another literal.
     */
    it('a clause reads a `fill` name as required, as the caller writes it', () => {
        const Filled = itemOf(
            object({
                u: union([
                    object({
                        tag: string('X'),
                        n: object({ k: fill(string('B'), 'B') }),
                    }),
                    object({ tag: string('Y'), n: object({ k: string('A') }) }),
                ]),
            }),
        )
        const tag = atOf(
            narrow(
                atOf(Filled, ['u']),
                object({ n: object({ k: optional(string('B')) }) }),
            ),
            ['tag'],
        )
        expect(tag.unsafeEncode('X')).toEqual({ S: 'X' })
        // @ts-expect-error the clause separates the member whose required name holds 'A'
        expect(tag.encode('Y')).toBeInstanceOf(CodecError)
        const none = narrow(
            atOf(Filled, ['u']),
            object({ n: object({ k: optional(string('C')) }) }),
        )
        // @ts-expect-error the clause keeps no member: the filled name writes 'B'
        expect(() => atOf(none, ['tag'])).toThrow(CodecError)
    })
})

/**
 * **A path carries the strong law**: an item that the codec reads stays readable after a write at
 * the path. A closed option that lacks the name admits no value there, so a write at the name
 * leaves an item of that option that no option reads. An option whose stored member the segment
 * cannot enter is no such risk: the store refuses the write on that item, so the option leaves the
 * frontier.
 */
describe('a path keeps every item that the codec reads readable', () => {
    const M = itemOf(
        object({
            m: discriminatedUnion('tag', [
                object({ tag: string('A'), only: number }),
                object({ tag: string('B'), shared: string }),
            ]),
        }),
    )
    const isA = object({ tag: string('A') })

    it('refuses on use a name that a closed option lacks, and names `narrow`', () => {
        // @ts-expect-error a closed option lacks `only`, so the path refuses at the type as on use
        const only = atOf(M, ['m', 'only'])
        expect(path(only)).toBe('m.only')
        const written = only.encode(7)
        expect(written).toBeInstanceOf(CodecError)
        expect(String(written)).toMatch(
            /'m\.only' is declared by some variants only.*call `narrow\(object\(\{\.\.\.\}\)\)` to keep the variants that declare it/i,
        )
    })

    it('writes no attribute that leaves an item of a kept option unreadable', () => {
        const itemA = M.unsafeEncode({ m: { tag: 'A', only: 1 } })
        const itemB = M.unsafeEncode({ m: { tag: 'B', shared: 's' } })
        const cases = [
            // @ts-expect-error a closed option lacks `only`, so the path refuses at the type as on use
            [atOf(M, ['m', 'only']), [itemA, itemB]],
            [atOf(narrow(atOf(M, ['m']), isA), ['only']), [itemA]],
        ] as const
        let writes = 0
        for (const [at, kept] of cases) {
            const wrote = at.encode(7)
            if (wrote instanceof CodecError) continue
            writes++
            for (const item of kept) {
                const stored = item.m as { M: Record<string, unknown> }
                // the write at the path, as `UpdateItem` sets `m.only`
                const after = {
                    ...item,
                    m: { M: { ...stored.M, only: wrote } },
                }
                expect(M.decode(after as never)).not.toBeInstanceOf(CodecError)
            }
        }
        expect(writes).toBe(1)
    })

    it('drops an option whose stored member the segment cannot enter', () => {
        const U = itemOf(object({ u: union([string, object({ x: number })]) }))
        const x = atOf(U, ['u', 'x'])
        expect(x.unsafeEncode(7)).toEqual({ N: '7' })
    })

    it('refuses at the call a name on a list, because the store refuses the name on a list', () => {
        const L = itemOf(object({ xs: array(string) }))
        // @ts-expect-error a list has positions, not names
        expect(() => atOf(L, ['xs', 'foo'])).toThrow(
            /no attribute is declared at 'xs\.foo'/,
        )
    })

    it('keeps the options that a nested clause does not separate, at the type and at run time', () => {
        const Nested = itemOf(
            object({
                u: union([
                    object({ data: object({ n: number, k: string }) }),
                    object({ data: object({ m: string }) }),
                    object({ data: string }),
                ]),
            }),
        )
        const kept = narrow(
            atOf(Nested, ['u']),
            object({ data: object({ n: number }) }),
        )
        // only the first option holds `n` in `data`: the type and the run time agree on the one option
        expect(atOf(kept, ['data', 'n']).unsafeEncode(7)).toEqual({ N: '7' })
        expect(atOf(kept, ['data', 'k']).unsafeEncode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the option that declares `m` is separated, so the type refuses the name
        expect(() => atOf(kept, ['data', 'm'])).toThrow(CodecError)
    })

    it('keeps the options that a clause by an entry of a scope does not separate', () => {
        const { Vaccine } = scope({ Vaccine: object({ name: string }) })
        const Pets = itemOf(
            object({
                u: union([
                    object({
                        vaccine: object({ name: string, lot: number }),
                        kind: string('DOG'),
                    }),
                    object({
                        vaccine: object({ shots: number }),
                        kind: string('CAT'),
                    }),
                ]),
            }),
        )
        const kept = narrow(atOf(Pets, ['u']), object({ vaccine: Vaccine }))
        // the clause names an entry of a scope, which the type opens as the run time opens it
        expect(atOf(kept, ['vaccine', 'lot']).unsafeEncode(7)).toEqual({
            N: '7',
        })
    })

    /**
     * **A clause reads each summand of a nested union.** The model's `narrowC` reads each option of
     * the union as one closed codec and drops the option only where the view of the clause separates
     * the whole option. `union` flattens an inner union, because a union is associative, so each
     * summand is an option, and a clause on one summand drops the others.
     */
    it('drops each summand of a nested union that the clause separates', () => {
        const Pets = itemOf(
            object({
                owner: union([
                    union([
                        object({ kind: string('DOG'), tag: string }),
                        object({ kind: string('CAT'), tag: number }),
                    ]),
                    object({ kind: string('BIRD'), tag: dynamoNumber }),
                ]),
            }),
        )
        const dogs = narrow(
            atOf(Pets, ['owner']),
            object({ kind: string('DOG') }),
        )
        // the place keeps one option: the summand `DOG`, in the frame of the union
        const def = termOf(dogs)
        expect(
            def.kind === 'union' && def.options.map((option) => option.kind),
        ).toEqual(['object'])
        // @ts-expect-error the type keeps the summand that the clause keeps, as the run time does
        const cat: Decoded<typeof dogs> = { kind: 'CAT', tag: 1 }
        expect(dogs.encode(cat)).toBeInstanceOf(CodecError)
    })
})

describe('narrow as a value', () => {
    it('gives the narrowed codec where the pattern is an object codec', () => {
        const value = narrowResult(
            atOf(Entity, ['op']),
            object({ type: string('COUNTER') }),
        )
        expect(value).not.toBeInstanceOf(CodecError)
    })
})

/**
 * **A clause that admits the absent row meets each member that may lack the key.** A codec type with
 * no term takes the path route, where the decoded types decide. An `optional` clause key keeps a
 * member that does not declare the key, as the run time keeps it.
 */
describe('a hand-typed codec narrows by the decoded types', () => {
    const Both = union([
        object({ kind: string('A'), y: string('p') }),
        object({ kind: string('B'), x: string('q') }),
    ])
    const Hand = Both as unknown as AttributeCodec<
        Decoded<typeof Both>,
        AttributeOf<typeof Both>
    >

    it('keeps a member that lacks the key of an optional clause, as at run time', () => {
        const kept = narrow(
            atOf(Hand, []),
            object({ x: optional(string('q')) }),
        )
        const lacking: Decoded<typeof kept> = { kind: 'A', y: 'p' }
        expect(kept.encode(lacking)).not.toBeInstanceOf(CodecError)
    })
})
