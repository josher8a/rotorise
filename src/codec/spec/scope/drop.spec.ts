/**
 * `drop`: the options that `narrow` drops.
 *
 * `narrow` keeps each option that a pattern does not separate. `drop` keeps each option that the
 * pattern separates, whole. The four selections form a square of opposition: `extract` and `exclude`
 * are complements, `narrow` and `drop` are complements, `extract` keeps a part of what `narrow`
 * keeps, and `drop` keeps a part of what `exclude` keeps. The type of `drop` removes an option where
 * the type shows that the option shares a value with the pattern. Where the type cannot decide, the
 * option stays in the type of `narrow` and in the type of `drop`, so each type holds each value that
 * the run time keeps.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import type { Decoded } from '../../codec'
import {
    array,
    at,
    binary,
    CodecError,
    discriminatedUnion,
    drop,
    exclude,
    extract,
    held,
    item,
    list,
    narrow,
    number,
    object,
    optional,
    path,
    preconditions,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    termOf,
    union,
} from '../../codec'

const AB = union([
    object({ k: string('A'), x: string }),
    object({ k: string('B'), x: number }),
])

const Doc = item(
    object({
        u: union([
            object({ k: string('A'), a: number }),
            object({ k: string('B'), b: string }),
        ]),
    }),
)

const Tagged = item(
    object({
        u: discriminatedUnion('k', [
            object({ k: string('A'), x: string }),
            object({ k: string('B'), x: number }),
            object({ k: string('C'), x: string('b') }),
        ]),
    }),
)

// `n` names the union through a `ref`, so the codec at `n` is a `ref`, as at an element of `kids`
const { Holder } = scope({
    Node: discriminatedUnion('k', [
        object({ k: string('leaf'), v: string }),
        object({ k: string('branch'), kids: array(ref('Node')) }),
    ]),
    Holder: object({ n: ref('Node') }),
})

const Tree = item(Holder)

describe('drop', () => {
    it('drop keeps the options that the pattern separates', () => {
        const rest = drop(AB, object({ k: string('A') }))
        expect(rest.encode({ k: 'B', x: 1 })).not.toBeInstanceOf(CodecError)
        // @ts-expect-error the pattern separates no value of the option tagged 'B' only
        expect(rest.encode({ k: 'A', x: 'a' })).toBeInstanceOf(CodecError)
    })

    it('drop keeps no option that the pattern meets in part, where exclude keeps that option', () => {
        // `x: string` meets `x: 'a'`, so `narrow` keeps the option, and `drop` keeps none of it
        const P = object({ x: string('a') })
        expect(exclude(AB, P).encode({ k: 'A', x: 'b' })).not.toBeInstanceOf(
            CodecError,
        )
        // the type shows that the option tagged 'A' shares a value with the pattern, so it refuses the
        // option as the run time does
        // @ts-expect-error the type of `drop` keeps no option that the pattern meets
        expect(drop(AB, P).encode({ k: 'A', x: 'b' })).toBeInstanceOf(
            CodecError,
        )
        expect(drop(AB, P).encode({ k: 'B', x: 1 })).not.toBeInstanceOf(
            CodecError,
        )
    })

    it('narrow keeps and drop drops an option that a refined pattern with fewer names meets, as for the plain pattern', () => {
        const Wide = object({ v: string, a: string('1', 'x') })
        const Few = object({ a: string('1', 'y') })
        const Refined = refine(Few, (few): few is typeof few => few.a === '1')
        const value = { v: 'q', a: '1' } as const
        for (const kept of [narrow(Wide, Few), narrow(Wide, Refined)])
            expect(kept.encode(value)).toEqual({
                M: { v: { S: 'q' }, a: { S: '1' } },
            })
        const kept = narrow(Wide, Refined)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof Wide>
        >()
        const rest = drop(Wide, Refined)
        expectTypeOf<Decoded<typeof rest>>().toBeNever()
        expect(termOf(rest).kind).toBe('never')
        expect(termOf(drop(Wide, Few)).kind).toBe('never')
    })

    it('narrow keeps and drop drops an option that a pattern under an adapter meets, as for the plain pattern', () => {
        const Wide = object({ c: string, m: string })
        const Few = object({ c: string })
        type Value = Decoded<typeof Few>
        const Adapted = held(Few, Few, {
            encode: (v: Value) => v,
            decode: (v: Value) => v,
        })
        const kept = narrow(Wide, Adapted)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof Wide>
        >()
        expect(kept.encode({ c: 'k', m: 'z' })).toEqual({
            M: { c: { S: 'k' }, m: { S: 'z' } },
        })
        const rest = drop(Wide, Adapted)
        expectTypeOf<Decoded<typeof rest>>().toBeNever()
        expect(termOf(rest).kind).toBe('never')
    })

    it('narrow drops and drop keeps an option over a string that holds more names than the pattern over a string, because the row holds no undeclared name', () => {
        const Wide = object({ c: string('1'), m: string('1') })
        const Few = object({ c: string('1') })
        type A = Decoded<typeof Wide>
        type B = Decoded<typeof Few>
        const Option = held(string, Wide, {
            encode: (v: A) => v.c,
            decode: (): A => ({ c: '1', m: '1' }),
        })
        const Pattern = held(string, Few, {
            encode: (v: B) => v.c,
            decode: (): B => ({ c: '1' }),
        })
        const kept = narrow(Option, Pattern)
        expectTypeOf<Decoded<typeof kept>>().toBeNever()
        expect(termOf(kept).kind).toBe('never')
        const rest = drop(Option, Pattern)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<A>()
        expect(termOf(rest).kind).not.toBe('never')
    })

    it('drop takes a pattern that is no object', () => {
        const rest = drop(union([string('a'), string('b')]), string('a'))
        expect(rest.encode('b')).toEqual({ S: 'b' })
        // @ts-expect-error the pattern holds 'a'
        expect(rest.encode('a')).toBeInstanceOf(CodecError)
    })

    // The type reads no bytes, so it cannot tell two binary literals apart
    it('the type of drop keeps an option that it cannot tell apart from the pattern, so it holds each value that drop keeps', () => {
        const one = new Uint8Array([1, 2])
        const two = new Uint8Array([3, 4])
        const rest = drop(
            union([object({ a: binary(one) }), object({ a: binary(two) })]),
            object({ a: binary(one) }),
        )
        expect(rest.encode({ a: two })).not.toBeInstanceOf(CodecError)
    })

    it('the type of narrow keeps an option that it cannot tell apart from the pattern, so it holds each value that narrow keeps', () => {
        const one = new Uint8Array([1, 2])
        const two = new Uint8Array([3, 4])
        const kept = narrow(
            union([
                object({ a: union([binary(two), binary(one)]) }),
                object({ c: string }),
            ]),
            object({ a: binary(one) }),
        )
        expect(kept.encode({ a: one })).not.toBeInstanceOf(CodecError)
    })

    // A spread gives many lengths, and the type reads no length
    it('the type of drop keeps a list with a spread, and removes a list of one length that shares a value', () => {
        const rest = drop(
            union([
                object({ l: list(string, spread(string)) }),
                object({ l: list(number) }),
            ]),
            object({ l: list(number) }),
        )
        expect(rest.encode({ l: ['a'] })).not.toBeInstanceOf(CodecError)
        // @ts-expect-error the pattern shares each value of the list of one number
        expect(rest.encode({ l: [1] })).toBeInstanceOf(CodecError)
    })

    it('drop keeps the place of its codec, so `at` continues from it', () => {
        const rest = drop(at(Doc, ['u']), object({ k: string('A') }))
        const b = at(rest, ['b'])
        expect(path(b)).toBe('u.b')
        expect(b.encode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the drop removes the option that declares `a`
        expect(() => at(rest, ['a'])).toThrow(
            /no attribute is declared at 'u.a'/,
        )
    })

    it('drop after narrow by one pattern keeps no option, because narrow keeps only the options that the pattern meets', () => {
        const P = object({ k: string('A') })
        const none = drop(narrow(at(Doc, ['u']), P), P)
        expect(none.encode({ k: 'A', a: 1 } as never)).toBeInstanceOf(
            CodecError,
        )
    })

    it('the guard of a drop is the tag of the kept options, because no clause states the items outside a pattern', () => {
        expect(
            preconditions(drop(at(Tagged, ['u']), object({ x: string('a') }))),
        ).toEqual([{ segments: ['u', 'k'], in: [{ S: 'B' }, { S: 'C' }] }])
    })

    it('a drop of a dissection keeps its tag, so a later selection reads the tag', () => {
        const once = drop(at(Tagged, ['u']), object({ k: string('A') }))
        expect(preconditions(drop(once, object({ k: string('B') })))).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'B' }, { S: 'C' }] },
            { segments: ['u', 'k'], in: [{ S: 'C' }] },
        ])
    })

    it('a drop of a dissection keeps its tag, so a later extraction keeps each member whole', () => {
        const byKind = discriminatedUnion('k', [
            object({
                k: string('A'),
                y: union([
                    object({ u: string('p') }),
                    object({ u: string('q') }),
                ]),
            }),
            object({ k: string('B'), x: number }),
        ])
        const onlyA = drop(byKind, object({ k: string('B') }))
        expect(() =>
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            extract(onlyA, object({ y: object({ u: string('p') }) })),
        ).toThrow(/keeps its members whole/)
    })

    it('a drop after a narrow reads the tag, because the narrow keeps one union with its keys', () => {
        // the clause keeps the options of 'A' and 'C', which write a string at `x`
        const kept = narrow(at(Tagged, ['u']), object({ x: string }))
        expect(
            preconditions(drop(kept, object({ k: string('A') }))),
        ).toContainEqual({ segments: ['u', 'k'], in: [{ S: 'C' }] })
    })

    it('the guard of a drop reads the key that tells the options apart, where the first key of a compound dissection repeats a tag', () => {
        // the two options share `k: 'p'`, so an `in` at `k` holds on an item of the dropped option
        const Compound = item(
            object({
                r: discriminatedUnion(
                    ['k', 's'],
                    [
                        object({ k: string('p'), s: string('x'), x: number }),
                        object({ k: string('p'), s: string('y'), y: string }),
                    ],
                ),
            }),
        )
        expect(
            preconditions(
                drop(at(Compound, ['r']), object({ s: string('x') })),
            ),
        ).toEqual([{ segments: ['r', 's'], in: [{ S: 'y' }] }])
    })

    it('a drop at a union with no tag guards by an atom that tells each kept option from each dropped option', () => {
        // each option requires `k`, and the two literals at `k` store two values
        const rest = drop(at(Doc, ['u']), object({ k: string('A') }))
        expect(preconditions(rest)).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'B' }] },
        ])
        // each option requires `k`, and the literals at `k` store two values, as a tag does
        const Same = item(
            object({
                u: union([
                    object({ k: string('A'), x: string }),
                    object({ k: string('B'), x: string }),
                ]),
            }),
        )
        const other = drop(at(Same, ['u']), object({ k: string('A') }))
        expect(preconditions(other)).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'B' }] },
        ])
        // the item `{ x: 's' }` is an item of each option, so no atom tells the kept option apart
        const Overlap = item(
            object({
                u: union([
                    object({ x: string }),
                    object({ x: string, y: optional(string) }),
                ]),
            }),
        )
        const kept = drop(at(Overlap, ['u']), object({ y: string }))
        expect(String(preconditions(kept))).toMatch(
            /keeps an option that no precondition tells apart from a dropped option/,
        )
        // `A` has an open key entry, and `k` stores another literal in each option
        const Open = item(
            object({
                u: union([
                    object({ k: string('A') }, [string, optional(string)]),
                    object({ k: string('B'), b: string }),
                ]),
            }),
        )
        const open = drop(at(Open, ['u']), object({ k: string('A') }))
        expect(preconditions(open)).toEqual([
            { segments: ['u', 'k'], in: [{ S: 'B' }] },
        ])
    })

    it('a drop at a union with no tag guards by a stored type that each kept option has and no dropped option has', () => {
        const Mixed = item(object({ u: union([string, number]) }))
        expect(preconditions(drop(at(Mixed, ['u']), number))).toEqual([
            { segments: ['u'], type: 'S' },
        ])
    })

    it('an option with an open key entry stores each name, so the guard tells it apart by the absence of a name that it requires', () => {
        const Open = item(
            object({
                u: union([
                    object({ a: string }, [string, optional(string)]),
                    object({ b: string }),
                ]),
            }),
        )
        // an item of the dropped option can hold `b`, and no item of the kept option holds `a`
        expect(
            preconditions(drop(at(Open, ['u']), object({ a: string }))),
        ).toEqual([{ not: { segments: ['u', 'a'], exists: true } }])
    })

    it('a list and a set store their own types, so the guard of each kept option is its stored type', () => {
        const Stored = item(
            object({ u: union([list(string), set(number), string]) }),
        )
        expect(preconditions(drop(at(Stored, ['u']), string))).toEqual([
            {
                or: [
                    { segments: ['u'], type: 'L' },
                    { segments: ['u'], type: 'NS' },
                ],
            },
        ])
    })

    it('a set of literals stores the set type of the literals, so the stored type tells it from an object', () => {
        const Tags = item(
            object({
                u: union([
                    set(union([string('a'), string('b')])),
                    object({ m: string }),
                ]),
            }),
        )
        expect(
            preconditions(drop(at(Tags, ['u']), object({ m: string }))),
        ).toEqual([{ segments: ['u'], type: 'SS' }])
    })

    it('an option that writes several types is told apart from an option of one other type by the negation of that type', () => {
        const Deep = item(
            object({
                u: union([
                    object({ d: union([string, number]) }),
                    object({ d: object({ n: number }) }),
                ]),
            }),
        )
        // `d` of the kept option is `S` or `N`, and no `type` atom holds on each of its items
        expect(
            preconditions(
                drop(at(Deep, ['u']), object({ d: object({ n: number }) })),
            ),
        ).toEqual([{ not: { segments: ['u', 'd'], type: 'M' } }])
    })

    it('a closed option whose names the kept option does not store shares at most the empty map, so the absence of each of its names is the guard', () => {
        const Sparse = item(
            object({
                u: union([
                    object({ a: optional(string), b: optional(string) }),
                    object({ m: optional(number) }),
                ]),
            }),
        )
        // the empty map is an item of each option, and the guard holds there
        expect(
            preconditions(drop(at(Sparse, ['u']), object({ m: number }))),
        ).toEqual([{ not: { segments: ['u', 'm'], exists: true } }])
        expect(
            preconditions(narrow(at(Sparse, ['u']), object({ m: number }))),
        ).toEqual([
            { not: { segments: ['u', 'a'], exists: true } },
            { not: { segments: ['u', 'b'], exists: true } },
        ])
    })

    it('a kept option that stores a name of the dropped option is not told apart by the absence of that name', () => {
        const Shared = item(
            object({
                u: union([
                    object({ a: optional(string) }),
                    object({ a: optional(string), m: optional(number) }),
                ]),
            }),
        )
        // `a` holds on items of each option, so no atom tells the two apart
        expect(
            preconditions(drop(at(Shared, ['u']), object({ m: number }))),
        ).toBeInstanceOf(CodecError)
    })

    it('two options that differ below a name that both require are told apart by an atom below the name', () => {
        const Deep = item(
            object({
                u: union([
                    object({ d: object({ n: number }) }),
                    object({ d: string }),
                ]),
            }),
        )
        expect(
            preconditions(drop(at(Deep, ['u']), object({ d: string }))),
        ).toEqual([{ segments: ['u', 'd'], type: 'M' }])
    })

    it('a recursive place splits into the options of its union, for narrow and for each selection', () => {
        // the codec at an element of `kids` is a `ref` to the union, and each operator reads its options
        const place = at(Tree, ['n', 'kids', 0])
        const P = object({ k: string('leaf') })
        const leaf = { k: 'leaf', v: 'x' } as never
        const branch = { k: 'branch', kids: [] } as never
        expect(narrow(place, P).encode(leaf)).not.toBeInstanceOf(CodecError)
        expect(extract(place, P).encode(leaf)).not.toBeInstanceOf(CodecError)
        expect(exclude(place, P).encode(leaf)).toBeInstanceOf(CodecError)
        expect(drop(place, P).encode(branch)).not.toBeInstanceOf(CodecError)
        expect(drop(place, P).encode(leaf)).toBeInstanceOf(CodecError)
    })

    it('the guard of a selection at a recursive place reads the options and the tag of the union', () => {
        const place = at(Tree, ['n'])
        expect(
            preconditions(drop(place, object({ k: string('leaf') }))),
        ).toEqual([{ segments: ['n', 'k'], in: [{ S: 'branch' }] }])
    })
})
