/**
 * `extract` and `exclude` at a place.
 *
 * A selection is a step of the location of a codec, as `narrow` is. `at` continues from the result,
 * `path` names the place, and `preconditions` states the items of the kept options. A bare codec is located at itself, so
 * `extract(codec, pattern)` keeps the codec that it gave before.
 */
import { describe, expect, it } from 'vitest'
import type { AttributeCodec, AttributeOf, Decoded } from '../../codec'
import {
    at,
    CodecError,
    discriminatedUnion,
    drop,
    exclude,
    extract,
    item,
    narrow,
    number,
    object,
    optional,
    path,
    preconditions,
    string,
    undefinable,
    union,
} from '../../codec'

const Tagged = item(
    object({
        u: discriminatedUnion('k', [
            object({ k: string('A'), x: string('a') }),
            object({ k: string('B'), x: string }),
        ]),
    }),
)

const Doc = item(
    object({
        u: union([
            object({ k: string('A'), a: number }),
            object({ k: string('B'), b: string }),
        ]),
    }),
)

describe('a selection at a place', () => {
    it('a selection keeps the place of its codec, so `at` continues from it', () => {
        const kept = extract(at(Doc, ['u']), object({ k: string('A') }))
        const a = at(kept, ['a'])
        expect(path(a)).toBe('u.a')
        expect(a.encode(3)).toEqual({ N: '3' })
        // @ts-expect-error the extraction drops the option that declares `b`
        expect(() => at(kept, ['b'])).toThrow(
            /no attribute is declared at 'u.b'/,
        )
    })

    it('exclude keeps the other options at the place', () => {
        const rest = exclude(at(Doc, ['u']), object({ k: string('A') }))
        const b = at(rest, ['b'])
        expect(path(b)).toBe('u.b')
        expect(b.encode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the exclusion drops the option that declares `a`
        expect(() => at(rest, ['a'])).toThrow(
            /no attribute is declared at 'u.a'/,
        )
    })

    it('an option whose key may be absent keeps its present part at a place, as on a bare codec', () => {
        const Maybe = item(
            object({
                u: union([
                    object({ k: optional(string('A')), a: number }),
                    object({ k: string('B'), b: string }),
                ]),
            }),
        )
        const kept = extract(at(Maybe, ['u']), object({ k: string('A') }))
        // the present part requires `k`, so the place writes 'A' and refuses an absent key
        expect(at(kept, ['k']).encode('A')).toEqual({ S: 'A' })
        expect(at(kept, ['a']).encode(1)).toEqual({ N: '1' })
        // @ts-expect-error the present part requires `k`
        expect(kept.encode({ a: 1 })).toBeInstanceOf(CodecError)
    })

    it('the guard of an extract that keeps whole options of a tagged union is the tag of the kept options, so an item with no optional name of the pattern meets the guard', () => {
        const Nick = item(
            object({
                u: discriminatedUnion('k', [
                    object({ k: string('A'), x: string('a') }),
                    object({ k: string('B'), nick: optional(string) }),
                ]),
            }),
        )
        // the pattern states `nick` of type `S`, and an item `{ k: 'B' }` holds no `nick`
        expect(
            preconditions(
                extract(
                    at(Nick, ['u']),
                    object({ k: string('B'), nick: optional(string) }),
                ),
            ),
        ).toEqual([{ segments: ['u', 'k'], in: [{ S: 'B' }] }])
        // the extraction keeps each option, so the guard admits each item
        expect(
            preconditions(
                extract(at(Nick, ['u']), object({ nick: optional(string) })),
            ),
        ).toEqual([])
        // the tag states the guard, so a pattern of another kind than an object has a guard
        expect(
            preconditions(
                extract(
                    at(Tagged, ['u']),
                    union([
                        object({ x: string('a') }),
                        object({ k: string('C') }),
                    ]),
                ),
            ),
        ).toEqual([{ segments: ['u', 'k'], in: [{ S: 'A' }] }])
    })

    it('the guard of an exclude is the tag of the kept options', () => {
        expect(
            preconditions(
                exclude(at(Tagged, ['u']), object({ x: string('a') })),
            ),
        ).toEqual([{ segments: ['u', 'k'], in: [{ S: 'B' }] }])
    })

    it('the guard of an extract at a union with no tag is a literal that each option requires, as a tag is', () => {
        const Untagged = item(
            object({
                u: union([
                    object({ k: string('A'), x: string('a') }),
                    object({ k: string('B'), x: string }),
                ]),
            }),
        )
        const kept = extract(at(Untagged, ['u']), object({ x: string('a') }))
        expect(preconditions(kept)).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'A' }] },
        ])
    })

    // a dissection splits no member, so the split needs a union
    const Maybe = item(
        object({
            u: union([
                object({ k: string('A'), a: optional(string('x')) }),
                object({ k: string('B') }),
            ]),
        }),
    )

    it('the guard of an extract that splits an option admits only the items that the pattern holds', () => {
        // the option `B` has no `a`, so the pattern does not meet it
        const kept = extract(at(Maybe, ['u']), object({ a: string('x') }))
        expect(preconditions(kept)).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'A' }] },
            { segments: ['u', 'a'], in: [{ S: 'x' }] },
        ])
    })

    it('the guard of an exclude that splits an option refuses the items that the pattern holds', () => {
        // the pattern holds no option whole, so each option keeps a part
        const rest = exclude(at(Maybe, ['u']), object({ a: string('x') }))
        expect(preconditions(rest)).toEqual([
            { not: { segments: ['u', 'a'], in: [{ S: 'x' }] } },
        ])
    })

    describe('a place refuses each split that the run time refuses, as a bare codec does', () => {
        const Kinds = item(
            object({
                u: discriminatedUnion('k', [
                    object({
                        k: string('A'),
                        y: union([
                            object({ v: string('p') }),
                            object({ v: string('q') }),
                        ]),
                    }),
                    object({ k: string('B'), x: string }),
                ]),
            }),
        )
        const changes = object({ y: object({ v: string('p') }) })

        it('refuses a pattern that changes a member of a dissection at a place', () => {
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => extract(at(Kinds, ['u']), changes)).toThrow(
                /keeps its members whole/,
            )
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => exclude(at(Kinds, ['u']), changes)).toThrow(
                /keeps its members whole/,
            )
        })

        it('refuses after an extraction, because the extraction keeps the members of the place', () => {
            const each = extract(at(Kinds, ['u']), object({ k: string }))
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => extract(each, changes)).toThrow(
                /keeps its members whole/,
            )
        })

        it('splits a closed member of a union with no tag at a place, as on a bare codec', () => {
            const Plain = item(
                object({
                    u: union([
                        object({
                            k: string('A'),
                            y: union([
                                object({ v: string('p') }),
                                object({ v: string('q') }),
                            ]),
                        }),
                        object({ k: string('B'), x: string }),
                    ]),
                }),
            )
            const kept = extract(at(Plain, ['u']), changes)
            expect(kept.encode({ k: 'A', y: { v: 'p' } })).toEqual({
                M: { k: { S: 'A' }, y: { M: { v: { S: 'p' } } } },
            })
            // @ts-expect-error the extraction keeps the part of A whose `y` holds `p`
            expect(kept.encode({ k: 'A', y: { v: 'q' } })).toBeInstanceOf(
                CodecError,
            )
        })

        it('refuses after a narrow, because the narrow keeps the members that it keeps', () => {
            const both = narrow(at(Kinds, ['u']), object({ k: string }))
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => extract(both, changes)).toThrow(
                /keeps its members whole/,
            )
        })

        it('refuses after a drop, because the drop keeps the members that it keeps', () => {
            const onlyA = drop(at(Kinds, ['u']), object({ k: string('B') }))
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => exclude(onlyA, changes)).toThrow(
                /keeps its members whole/,
            )
        })

        it('accepts after a narrow that drops the member that the pattern would change', () => {
            const onlyB = narrow(at(Kinds, ['u']), object({ k: string('B') }))
            expect(extract(onlyB, changes).def.kind).toBe('never')
        })

        it('the type of an extraction after a narrow holds the part that the run time keeps', () => {
            const Plain = item(
                object({
                    u: union([
                        object({
                            k: string('A'),
                            y: union([
                                object({ v: string('p') }),
                                object({ v: string('q') }),
                            ]),
                        }),
                        object({ k: string('B'), x: string }),
                    ]),
                }),
            )
            const kept = extract(
                narrow(at(Plain, ['u']), object({ k: string })),
                changes,
            )
            expect(kept.encode({ k: 'A', y: { v: 'p' } })).not.toBeInstanceOf(
                CodecError,
            )
            // @ts-expect-error the extraction keeps the part of A whose `y` holds `p`
            expect(kept.encode({ k: 'A', y: { v: 'q' } })).toBeInstanceOf(
                CodecError,
            )
        })

        it('refuses the split of a member with an open key entry at a place', () => {
            const Open = item(
                object({
                    u: union([
                        object(
                            {
                                k: string('A'),
                                y: union([
                                    object({ v: string('p') }),
                                    object({ v: string('q') }),
                                ]),
                            },
                            [string, optional(string)],
                        ),
                        object({ k: string('B'), x: string }),
                    ]),
                }),
            )
            // @ts-expect-error the type refuses the split of a member with an open key entry, as the run time does
            expect(() => extract(at(Open, ['u']), changes)).toThrow(
                'a member has an open key entry, and a pattern splits declared names only',
            )
        })
    })
})

describe('a hand-typed codec selects by the decoded types', () => {
    const Both = union([
        object({ kind: string('A'), x: string('p'), y: optional(string) }),
        object({
            kind: string('B'),
            x: optional(string),
            y: undefinable(string('p')),
        }),
    ])
    // the type names no term, so the selections read the decoded types
    const Hand = Both as unknown as AttributeCodec<
        Decoded<typeof Both>,
        AttributeOf<typeof Both>
    >

    it('an extraction keeps the part of a member where the pattern requires a key that the member may lack, as at run time', () => {
        const Split = union([
            object({ kind: string('A'), x: optional(string('p')), y: number }),
            object({ kind: string('B'), x: string('p'), y: string }),
        ])
        const HandSplit = Split as unknown as AttributeCodec<
            Decoded<typeof Split>,
            AttributeOf<typeof Split>
        >
        const kept = extract(
            at(HandSplit, []),
            object({ kind: string('A'), x: string('p') }),
        )
        const inside: Decoded<typeof kept> = { kind: 'A', x: 'p', y: 1 }
        expect(kept.encode(inside)).not.toBeInstanceOf(CodecError)
    })

    it('an exclusion keeps a member that fits no single object of the pattern, as at run time', () => {
        const rest = exclude(
            at(Hand, []),
            union([
                object({ x: undefinable(string), y: string('p') }),
                object({ x: optional(string), y: string }),
            ]),
        )
        const lacking: Decoded<typeof rest> = { kind: 'A', x: 'p' }
        expect(rest.encode(lacking)).not.toBeInstanceOf(CodecError)
    })

    it('an exclusion keeps a member that fits no single object of a union in a field of the pattern, as at run time', () => {
        const Nested = union([
            object({
                kind: string('A'),
                o: object({ x: string('p'), y: optional(string) }),
            }),
            object({ kind: string('B'), o: number }),
        ])
        const HandNested = Nested as unknown as AttributeCodec<
            Decoded<typeof Nested>,
            AttributeOf<typeof Nested>
        >
        const rest = exclude(
            at(HandNested, []),
            object({
                o: union([
                    object({ x: undefinable(string), y: string('p') }),
                    object({ x: optional(string), y: string }),
                ]),
            }),
        )
        const lacking: Decoded<typeof rest> = { kind: 'A', o: { x: 'p' } }
        expect(rest.encode(lacking)).not.toBeInstanceOf(CodecError)
    })
})

describe('the guard of a selection fits a condition expression of DynamoDB', () => {
    const tags = (n: number) => Array.from({ length: n }, (_, i) => `T${i}`)
    const Tags = (n: number) =>
        item(
            object({
                u: discriminatedUnion(
                    'k',
                    tags(n).map((t) => object({ k: string(t), x: string })),
                ),
            }),
        )
    const inList = (ts: readonly string[]) => ({
        segments: ['u', 'k'],
        in: ts.map((S) => ({ S })),
    })

    it('the guard of a selection at a tagged union states the dropped tags where the kept tags pass the 100 operands of one IN and the dropped tags are fewer', () => {
        const one = object({ k: string('T0') })
        expect(preconditions(exclude(at(Tags(150), ['u']), one))).toEqual([
            { not: inList(['T0']) },
        ])
        expect(preconditions(extract(at(Tags(150), ['u']), one))).toEqual([
            inList(['T0']),
        ])
        // the kept tags fit one IN, so the guard states them
        expect(preconditions(exclude(at(Tags(3), ['u']), one))).toEqual([
            inList(['T1', 'T2']),
        ])
    })

    it('a guard of more than 100 literals is an or of lists of at most 100, which DynamoDB takes with the same meaning', () => {
        const first = object({
            k: union(tags(120).map((t) => string(t))),
        })
        const lists = { or: [inList(tags(100)), inList(tags(120).slice(100))] }
        expect(preconditions(extract(at(Tags(250), ['u']), first))).toEqual([
            lists,
        ])
        expect(preconditions(exclude(at(Tags(250), ['u']), first))).toEqual([
            { not: lists },
        ])
    })
})
