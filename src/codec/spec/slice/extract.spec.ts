/**
 * The slice of a union: `extract` and `exclude` over a dissection, over a plain union and over an object, and an option that holds no value fits every pattern.
 *
 * The slice of a union: `extract` and `exclude`, over a dissection and over a plain union of
 * objects.
 *
 * A clause names some keys and admits a set of tags at each. The extraction keeps the members that
 * lie below the clause (`Calculus.Closed.belowAt` at the host), and the exclusion keeps the rest.
 * Both give a codec over the **same keys** and fewer members:
 * no normalisation drops a constant key, because the codec writes the tag out of the member's own
 * field whatever the key set says.
 *
 *
 * An object is a union of one option, so the slice of an object is the slice of that union.
 *
 * `extract(object(spec), pattern)` and `extract(union([object(spec)]), pattern)` must agree on the
 * decoded type, on the option count, on the values that decode, and on the refusal. A caller who
 * wraps an object in a union only to slice the object gets nothing from the wrapper.
 *
 *
 * An option that holds no value fits every pattern, so the exclusion drops it.
 *
 * A `held` whose inner term holds no value holds none, and the term names the inner term by a
 * `ref` to an entry of a scope. The fit reads the name in the scope that binds it, as the run time
 * reads the closed copy.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import { DynamoNumber } from '../../attribute'
import type { AnyCodec, Decoded } from '../../codec'
import {
    array,
    at,
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    exclude,
    extract,
    fill,
    held,
    item,
    list,
    narrow,
    never,
    number,
    object,
    optional,
    ref,
    refine,
    scope,
    string,
    undefinable,
    union,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import { failed, orThrow } from '../../result'
import type { Term } from '../../term'
import { arbitraryOf, rngFrom } from '../../testing'

const pet = object({ kind: string('pet'), size: string('small'), toy: string })

const dog = object({ kind: string('pet'), size: string('large'), pen: string })

const food = object({
    kind: string('food'),
    size: string('small'),
    gram: boolean,
})

const twoKey = discriminatedUnion(['kind', 'size'], [pet, dog, food])

const optionsOf = (codec: { readonly def: Term }): readonly Term[] =>
    codec.def.kind === 'union'
        ? codec.def.options
        : codec.def.kind === 'never'
          ? []
          : [codec.def]

const owner = union([
    object({ type: string('PERSON'), name: string }),
    object({ type: string('SHELTER'), id: string }),
])

const adoption = object({
    kind: string('ADOPT', 'RETURN'),
    owner,
    note: string,
})

const wrapped = union([adoption])

/** Each answer of `a` on a pool of 1000 values of the object, against the answer of `b`. */
const samePool = (a: AnyCodec, b: AnyCodec) => {
    let decoded = 0
    for (let seed = 1; seed <= 1000; seed++) {
        const row = adoption.encode(
            arbitraryOf(adoption, rngFrom(seed), 3) as never,
        )
        const x = a.decode(row as never)
        const y = b.decode(row as never)
        expect([failed(x), seed]).toEqual([failed(y), seed])
        if (!failed(x)) {
            decoded++
            expect(x).toEqual(y)
        }
    }
    return decoded
}

const refusal = (slice: () => unknown): string => {
    try {
        slice()
    } catch (e) {
        return (e as Error).message
    }
    return ''
}

describe('the extraction keeps the members a clause describes', () => {
    /**
     * A clause admits a **set** at each key, which is what makes this more than a lookup: naming
     * one tag reaches one member, and naming two reaches the fibre over both.
     */
    it('keeps every member whose tags lie inside the clause set', () => {
        const small = extract(
            twoKey,
            object({ size: string('small', 'large') }),
        )
        // all three, because every member's `size` is one of the two named
        expect(
            small.unsafeEncode({ kind: 'pet', size: 'small', toy: 't' }),
        ).toEqual({
            M: {
                kind: { S: 'pet' },
                size: { S: 'small' },
                toy: { S: 't' },
            },
        })
        expect(
            small.unsafeEncode({ kind: 'food', size: 'small', gram: true }),
        ).toEqual({
            M: {
                kind: { S: 'food' },
                size: { S: 'small' },
                gram: { BOOL: true },
            },
        })
    })

    it('drops the members the clause does not describe', () => {
        const pets = extract(twoKey, object({ kind: string('pet') }))
        // `food` is gone, so the codec that admitted it no longer does — which is the whole of
        // what an extraction is, and it is visible only as a refusal
        expect(
            failed(
                pets.encode({
                    kind: 'food',
                    size: 'small',
                    gram: true,
                } as never),
            ),
        ).toBe(true)
        expect(
            pets.unsafeEncode({ kind: 'pet', size: 'large', pen: 'p' }),
        ).toEqual({
            M: { kind: { S: 'pet' }, size: { S: 'large' }, pen: { S: 'p' } },
        })
    })

    /**
     * **No key is dropped, and a pinned key is not special.** A key the clause pins to one tag says
     * the same thing of every member kept, and it stays a key: the field is still a required
     * literal in every member's body, so every item still carries it.
     */
    it('keeps every key, so a one-member result still reads its key', () => {
        const one = extract(
            twoKey,
            object({
                kind: string('pet'),
                size: string('large'),
            }),
        )
        expect(item(one).keys).toEqual(['kind', 'size'])
        const written = one.unsafeEncode({
            kind: 'pet',
            size: 'large',
            pen: 'p',
        })
        // the two discriminators are written, not normalised away, and the item reads back
        expect(written).toEqual({
            M: { kind: { S: 'pet' }, size: { S: 'large' }, pen: { S: 'p' } },
        })
        expect(one.unsafeDecode(written)).toEqual({
            kind: 'pet',
            size: 'large',
            pen: 'p',
        })
    })

    /**
     * **An extraction that keeps nothing is the bottom, and the bottom has one name.** Not an empty
     * dissection, which `dissect` refuses: an empty option list is what a typo produces, so a rule
     * reading it as the bottom would read that accident as intent.
     *
     * Reached through the containment rule rather than through an unknown tag: a tag no member
     * carries is refused at the call, so what is left to keep nothing is a clause the members' own
     * tags do not fit inside.
     */
    it('answers never where the clause keeps no member', () => {
        const spans = union([
            object({ tier: string('gold', 'silver'), n: boolean }),
            object({ tier: string('bronze'), m: boolean }),
        ])
        const none = extract(spans, object({ tier: string('gold') }))
        expect(none.def).toEqual({ kind: 'never' })
        expect(failed(none.encode({} as never))).toBe(true)
    })

    /**
     * A member whose literal spans several tags is kept only where **all** of them lie inside the
     * clause. Keeping it on a one-tag overlap would make the extraction admit a value the clause
     * does not describe, which is why the order of the model reads containment and not membership.
     */
    it('drops a member whose tags reach outside the clause', () => {
        // a `union` and not an `discriminatedUnion`: a dissection refuses a member spanning two tags at a key,
        // because a lookup reaches one member per tag. A union has no such rule, so it is where the
        // containment reading can be seen at all
        const tiers = union([
            object({ tier: string('gold', 'silver'), n: boolean }),
            object({ tier: string('bronze'), m: boolean }),
        ])
        expect(extract(tiers, object({ tier: string('gold') })).def).toEqual({
            kind: 'never',
        })
        expect(
            extract(tiers, object({ tier: string('gold', 'silver') })).def.kind,
        ).toBe('union')
    })
})

/**
 * **The same tag text at two bases is two clauses.**
 *
 * `string('1')` and `decimal('1')` carry the same character and are read from different members;
 * `number(1)` is a third thing again. This is the whole reason a clause value is a codec and not a
 * tag: a tag is text, and text does not say which base it was written at. The order
 * of the model compares two literals of one base alone, for the same reason.
 */
describe('a clause is a literal at a base', () => {
    const byBase = union([
        object({ k: string('1'), a: string }),
        object({ k: decimal('1'), b: boolean }),
    ])

    it('keeps the string member for a string literal', () => {
        const kept = extract(byBase, object({ k: string('1') }))
        expect(kept.unsafeEncode({ k: '1', a: 'x' })).toEqual({
            M: { k: { S: '1' }, a: { S: 'x' } },
        })
        expect(failed(kept.encode({ k: '1', b: true } as never))).toBe(true)
    })

    it('keeps the decimal member for a decimal literal, at the same text', () => {
        const kept = extract(byBase, object({ k: decimal('1') }))
        expect(kept.unsafeEncode({ k: '1', b: true } as never)).toEqual({
            M: { k: { N: '1' }, b: { BOOL: true } },
        })
        expect(failed(kept.encode({ k: '1', a: 'x' } as never))).toBe(true)
    })

    /**
     * A base no member carries at the key describes no member whatever the alternatives are. The
     * extraction keeps nothing, as it keeps nothing where the bases agree and the alternatives do
     * not meet.
     */
    it('extracts never for a base no member carries at that key', () => {
        const kept = extract(byBase, object({ k: number(1) }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })

    /**
     * The adapter is part of the form, as the base is: a plain literal and a literal under an
     * adapter never match. So a plain clause at a key that the members pin under an adapter alone
     * keeps nothing, as `Calculus.Closed.belowAt` puts no option below the clause there.
     */
    it('extracts never for a plain clause at a key that the members pin under an adapter alone', () => {
        const toX = held(string('a'), string, {
            encode: (v: string) =>
                v === 'x' ? 'a' : new CodecError(`'${v}' is not 'x'`),
            decode: () => 'x',
        })
        const viaX = union([
            object({ t: toX, k: string('h') }),
            object({ k: string('p') }),
        ])
        const kept = extract(viaX, object({ t: string('a') }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })

    /**
     * **A pattern is a set of values.** A `fill` field always gives a value, because a row
     * without the attribute reads back as the fill value. So the slice reads the field as required,
     * as `Calculus.Closed.belowAt_host_fill_required` states, and the clause keeps the
     * member. The meet of two codecs counts the absent row, and there the field is not required.
     */
    it('keeps a member whose key reads through fill, because the caller always receives the value', () => {
        const filled = union([
            object({
                t: fill(string('a'), 'a'),
                k: string('h'),
            }),
            object({ t: string('z'), k: string('p') }),
        ])
        const kept = extract(filled, object({ t: string('a') }))
        expect(kept.decode({ M: { k: { S: 'h' } } })).toEqual({
            t: 'a',
            k: 'h',
        })
        expect(
            failed(kept.decode({ M: { t: { S: 'z' }, k: { S: 'p' } } })),
        ).toBe(true)
        const rest = exclude(filled, object({ t: string('a') }))
        expect(failed(rest.decode({ M: { k: { S: 'h' } } }))).toBe(true)
    })

    /**
     * **The slice acts on the structure, so the type it carries follows the members kept.** A union
     * is a pair — the entity type and the member specs — and the filter runs over the specs, which
     * is the only place the base lives. So `string('1')` and `decimal('1')` part company at the
     * type as they do at run time, and the entity type of the result is the kept member's alone.
     */
    it('narrows the entity type to the member kept, and no further', () => {
        const kept = extract(byBase, object({ k: string('1') }))
        // the kept member is exactly what the result carries, asserted both ways with no call
        type Kept = ReturnType<typeof kept.unsafeDecode>
        const read: { readonly k: '1'; readonly a: string } = {} as Kept
        const write: Kept = { k: '1', a: 'x' }
        expect(read).toEqual({})
        expect(kept.unsafeEncode(write)).toEqual({
            M: { k: { S: '1' }, a: { S: 'x' } },
        })
        // and the dropped member is gone from the type, not merely refused at run time
        // @ts-expect-error the decimal member is no longer part of this union
        kept.encode({ k: '1', b: true })
    })

    /**
     * **A base is a pattern too.** The argument is a codec, so `string` says "a key that holds a
     * string", and a member whose key pins a string literal fits it. A member whose key holds
     * another base does not.
     */
    it('keeps the members whose key fits a base codec', () => {
        const kept = extract(byBase, object({ k: string }))
        expect(kept.unsafeEncode({ k: '1', a: 'x' })).toEqual({
            M: { k: { S: '1' }, a: { S: 'x' } },
        })
        expect(failed(kept.encode({ k: '1', b: true } as never))).toBe(true)
        expectTypeOf<ReturnType<typeof kept.unsafeDecode>>().toEqualTypeOf<{
            readonly k: '1'
            readonly a: string
        }>()
    })

    /**
     * **An adapter is part of what a clause names.** The form reads the kind of the held side, and
     * a caller's adapter over `string('a')` has the form of `string('a')` while the member decodes
     * `'x'`. Kept on the form, the extraction decodes a value outside the clause. So a clause keeps
     * a member pinned through an adapter only where the clause sits under the same adapter.
     */
    it('a slice keeps a member pinned through an adapter only against a clause with the same adapter', () => {
        const toX = held(string('a'), string, {
            encode: (v: string) =>
                v === 'x' ? 'a' : new CodecError(`'${v}' is not 'x'`),
            decode: () => 'x',
        })
        const viaX = union([
            object({ t: toX, k: string('h') }),
            object({ t: string('z'), k: string('p') }),
        ])
        // the other member pins `t` at a plain string, so the clause is answered, and it keeps nothing
        const plain = extract(viaX, object({ t: string('a') }))
        expect(plain.def).toEqual({ kind: 'never' })
        const same = extract(viaX, object({ t: toX }))
        expect(
            same.unsafeDecode({ M: { t: { S: 'a' }, k: { S: 'h' } } }),
        ).toEqual({ t: 'x', k: 'h' })

        const one = orThrow(DynamoNumber.from('1'))
        const toText = held(dynamoNumber(one), string, {
            encode: (v: string) =>
                v === 'one' ? one : new CodecError(`'${v}' is not 'one'`),
            decode: () => 'one',
        })
        const viaText = union([
            object({ t: toText, k: string('h') }),
            object({ t: decimal('2'), k: string('p') }),
        ])
        const text = extract(viaText, object({ t: decimal('1') }))
        expect(text.def).toEqual({ kind: 'never' })

        const toTwo = held(dynamoNumber(one), number, {
            encode: (v: number) =>
                v === 2 ? one : new CodecError(`${v} is not 2`),
            decode: () => 2,
        })
        const viaTwo = union([
            object({ t: toTwo, k: string('h') }),
            object({ t: number(3), k: string('p') }),
        ])
        const two = extract(viaTwo, object({ t: number(1) }))
        expect(two.def).toEqual({ kind: 'never' })

        // a library adapter carries one identity for each name, so its members stay kept
        const byDecimal = union([
            object({ t: decimal('1'), k: string('a') }),
            object({ t: decimal('2'), k: string('b') }),
        ])
        expect(
            extract(byDecimal, object({ t: decimal('1') })).unsafeDecode({
                M: { t: { N: '1' }, k: { S: 'a' } },
            }),
        ).toEqual({ t: '1', k: 'a' })
        const byNumber = union([
            object({ t: number(1), k: string('a') }),
            object({ t: number(2), k: string('b') }),
        ])
        expect(
            extract(byNumber, object({ t: number(1) })).unsafeDecode({
                M: { t: { N: '1' }, k: { S: 'a' } },
            }),
        ).toEqual({ t: 1, k: 'a' })
    })

    /**
     * **The type cannot tell two adapters of a caller apart.** Two calls of `held` build two adapters,
     * so the run time drops the member. The type keeps the member where the inner terms fit, because
     * the type of one adapter is the type of the other.
     */
    it('the type keeps a member whose refined literal sits under an adapter of a caller, as it keeps a plain literal there', () => {
        const isA = (_value: 'a'): _value is 'a' => true
        const toX = {
            encode: (v: string) =>
                v === 'x'
                    ? ('a' as const)
                    : new CodecError(`'${v}' is not 'x'`),
            decode: () => 'x',
        }
        const refined = held(refine(string('a'), isA), string, toX)
        const pets = union([
            object({ t: refined, k: string('h') }),
            object({ t: string('z'), k: string('p') }),
        ])
        const byItself = extract(pets, object({ t: refined }))
        expect(byItself.unsafeEncode({ t: 'x', k: 'h' })).toEqual({
            M: { t: { S: 'a' }, k: { S: 'h' } },
        })
        const kept = extract(
            pets,
            object({ t: held(string('a'), string, toX) }),
        )
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly t: string
            readonly k: 'h'
        }>()
        expect(kept.def.kind).toBe('never')
    })

    it('drops a member whose literal under an adapter is another literal, at the type as at run time', () => {
        const to = <const L extends string>(literal: L) =>
            held(string(literal), string, {
                encode: () => literal,
                decode: () => 'x',
            })
        const kept = extract(
            union([
                object({ t: to('b'), k: string('h') }),
                object({ t: string('z'), k: string('p') }),
            ]),
            object({ t: to('a') }),
        )
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })

    /**
     * An adapter of a caller over `decimal` is a path of two adapters. The outer one alone makes the
     * type unable to decide, so the exclusion keeps the member in its type, as the run time keeps it.
     */
    it('the exclusion keeps a member under an adapter of a caller over a library adapter, at the type as at run time', () => {
        const over = (decoded: string) =>
            held(decimal('1'), string, {
                encode: () => '1' as const,
                decode: () => decoded,
            })
        const rest = exclude(
            union([
                object({ t: over('x'), k: string('h') }),
                object({ j: string('z') }),
            ]),
            object({ t: over('y') }),
        )
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            { readonly t: string; readonly k: 'h' } | { readonly j: 'z' }
        >()
        expect(rest.unsafeEncode({ t: 'x', k: 'h' })).toEqual({
            M: { t: { N: '1' }, k: { S: 'h' } },
        })
    })
})

describe('the exclusion is the complement of the same clause', () => {
    it('rejects only the absent row of a key that may be absent, where the present values fit the pattern', () => {
        const optionalKey = union([
            object({ k: string('A'), a: optional(string) }),
        ])
        const rest = exclude(optionalKey, object({ a: string }))
        expect(rest.decode({ M: { k: { S: 'A' } } })).toEqual({ k: 'A' })
        expect(
            failed(rest.decode({ M: { k: { S: 'A' }, a: { S: 'x' } } })),
        ).toBe(true)
        expect(
            failed(rest.decode({ M: { k: { S: 'A' }, a: { M: {} } } })),
        ).toBe(true)
    })

    it('keeps exactly the members the extraction drops, over the same keys', () => {
        const kept = exclude(twoKey, object({ kind: string('pet') }))
        expect(item(kept).keys).toEqual(['kind', 'size'])
        expect(
            kept.unsafeEncode({ kind: 'food', size: 'small', gram: true }),
        ).toEqual({
            M: {
                kind: { S: 'food' },
                size: { S: 'small' },
                gram: { BOOL: true },
            },
        })
        expect(
            failed(
                kept.encode({
                    kind: 'pet',
                    size: 'small',
                    toy: 't',
                } as never),
            ),
        ).toBe(true)
    })

    it('answers never where the clause describes every member', () => {
        expect(
            exclude(twoKey, object({ size: string('small', 'large') })).def,
        ).toEqual({
            kind: 'never',
        })
    })
})

describe('the clause carries no order', () => {
    /**
     * The clause of the model is a closed object, whose body is a key set and a function on it. The
     * clause of the host is an object literal for the same reason: an object type has no order on
     * its keys, so two spellings of one clause are one clause.
     */
    it('gives the same result whichever order the keys are written in', () => {
        const one = extract(
            twoKey,
            object({
                kind: string('pet'),
                size: string('large'),
            }),
        )
        const other = extract(
            twoKey,
            object({
                size: string('large'),
                kind: string('pet'),
            }),
        )
        expect(one.def).toEqual(other.def)
    })

    /**
     * **The members shrink with the entity type**, which is what makes a dissected codec
     * deterministic at both levels: a clause that keeps only a member the slice dropped is a type
     * error, where a slice that kept every member would answer with a path over `never`.
     */
    it('drops the member from the slice, so a clause that keeps only that member is a type error', () => {
        const Holder = item(
            object({
                x: extract(twoKey, object({ kind: string('pet') })),
            }),
        )
        expect(
            at(
                narrow(
                    at(Holder, ['x']),
                    object({
                        kind: string('pet'),
                        size: string('large'),
                    }),
                ),
                ['pen'],
            ).unsafeEncode('p1'),
        ).toEqual({ S: 'p1' })
        // `food` is not a member of the extraction, so the clause keeps no option, and leaves the bottom
        expect(
            narrow(at(Holder, ['x']), object({ kind: string('food') })).def
                .kind,
        ).toBe('never')
    })

    it('gives the same members whichever order they were declared in', () => {
        const reversed = discriminatedUnion(['kind', 'size'], [food, dog, pet])
        const fromOne = extract(twoKey, object({ kind: string('pet') }))
            .def as {
            readonly options: readonly unknown[]
        }
        const fromOther = extract(reversed, object({ kind: string('pet') }))
            .def as {
            readonly options: readonly unknown[]
        }
        // the same two members, and the declaration order each was written in is what each keeps —
        // a selection reorders nothing
        expect(fromOne.options).toHaveLength(2)
        expect(fromOther.options).toHaveLength(2)
        expect([...fromOther.options].reverse()).toEqual(fromOne.options)
    })
})

describe('a clause key no member pins extracts never', () => {
    /** A clause key that no member declares describes no member, so the extraction keeps nothing. */
    it('extracts never and excludes all for a key that no member declares', () => {
        const kept = extract(twoKey, object({ colour: string('red') }))
        const rest = exclude(twoKey, object({ colour: string('red') }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof twoKey>
        >()
        expect(kept.def.kind).toBe('never')
        expect(rest.def).toEqual(twoKey.def)
    })

    it('extracts never for a key declared without a literal, which pins nothing', () => {
        // `toy` is declared by one member and is a plain `string`, which no literal holds whole
        const kept = extract(twoKey, object({ toy: string('t') }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })

    /**
     * **A `ref` in an entry of a scope is read in that scope.** The type resolves the name in the
     * record of the scope, as the run time resolves it in the closed copy. The entry binds a literal
     * set that the clause holds, so the key is pinned, and the type and the run time keep the member.
     */
    it('keeps at the type a member pinned through a ref, and the runtime keeps the member', () => {
        const { Large } = scope({
            Large: object({
                kind: string('pet'),
                size: string('large'),
                colour: ref('Colour'),
            }),
            Colour: string('red', 'blue'),
        })
        const viaRef = discriminatedUnion(['kind', 'size'], [pet, Large])
        const kept = extract(viaRef, object({ colour: string('red', 'blue') }))
        // the type keeps the member `Large` alone: `pet` declares no `colour`
        expectTypeOf<Decoded<typeof kept>['size']>().toEqualTypeOf<'large'>()
        expect(
            kept.unsafeEncode({
                kind: 'pet',
                size: 'large',
                colour: 'red',
            } as never),
        ).toEqual({
            M: {
                kind: { S: 'pet' },
                size: { S: 'large' },
                colour: { S: 'red' },
            },
        })
    })

    /**
     * **A `ref` that the scope binds to a base pins no key.** The key holds each string, and the
     * clause holds two literals, so the member lies outside the clause. The type resolves the name
     * and drops the member, as the run time drops it.
     */
    it('drops at the type a member whose ref binds a base that the clause does not hold', () => {
        const { Large } = scope({
            Large: object({
                kind: string('pet'),
                size: string('large'),
                colour: ref('Colour'),
            }),
            Colour: string,
        })
        const viaRef = discriminatedUnion(['kind', 'size'], [pet, Large])
        const kept = extract(viaRef, object({ colour: string('red', 'blue') }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })

    /**
     * **An optional key reads its `ref` in the scope.** The name binds a union of objects, which no
     * `binary` literal holds. The type drops the member, as the run time drops it.
     */
    it('drops at the type a member whose optional key names a union of objects', () => {
        const { Node } = scope({
            Node: object({
                kind: string('node'),
                next: optional(ref('Tail')),
            }),
            Tail: union([object({ n: string }), ref('Node')]),
        })
        const viaOptional = union([object({ kind: string('leaf') }), Node])
        const kept = extract(
            viaOptional,
            object({ next: binary(new Uint8Array([1, 2])) }),
        )
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })

    /**
     * **A union option that a `ref` names is read in the scope of the entry.** The key holds an
     * entry of a scope, and one option of the entry names an array through a `ref`. No `binary`
     * literal holds an array, so the type drops the member, as the run time drops it.
     */
    it('drops at the type a member whose key is an entry with a union option that names a ref', () => {
        const { Tail } = scope({
            Chain: array(ref('Tail')),
            Tail: union([never, ref('Chain')]),
        })
        const viaEntry = discriminatedUnion(
            ['kind', 'size'],
            [
                pet,
                object({
                    kind: string('pet'),
                    size: string('large'),
                    tail: Tail,
                }),
            ],
        )
        const kept = extract(
            viaEntry,
            object({ tail: binary(new Uint8Array([1, 2])) }),
        )
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })

    /**
     * **A union option that a `ref` names pins its literal once the scope binds the name.** The
     * union reads the literals of each option through the `ref`, so the clause keeps the member.
     * The scope closes the `ref` of the option, so the type reads the same literals as the run time,
     * and a clause that no literal of the union meets drops the member.
     */
    it('reads a key whose union option is a ref, because the union then pins its literals', () => {
        const { Large } = scope({
            Large: object({
                kind: string('pet'),
                size: string('large'),
                colour: union([ref('Red'), string('blue')]),
            }),
            Red: string('red'),
        })
        const viaOption = discriminatedUnion(['kind', 'size'], [pet, Large])
        const kept = extract(
            viaOption,
            object({ colour: string('red', 'blue') }),
        )
        // the type keeps the member `Large` alone: `pet` declares no `colour`
        expectTypeOf<Decoded<typeof kept>['size']>().toEqualTypeOf<'large'>()
        expect(
            kept.unsafeEncode({
                kind: 'pet',
                size: 'large',
                colour: 'blue',
            } as never),
        ).toEqual({
            M: {
                kind: { S: 'pet' },
                size: { S: 'large' },
                colour: { S: 'blue' },
            },
        })
    })

    it('drops at the type a member whose key is pinned through a ref inside a union, as the runtime drops the member', () => {
        const { Large } = scope({
            Large: object({
                kind: string('pet'),
                size: string('large'),
                colour: union([ref('Red'), string('blue')]),
            }),
            Red: string('red'),
        })
        const viaOption = discriminatedUnion(['kind', 'size'], [pet, Large])
        const kept = extract(viaOption, object({ colour: string('green') }))
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })
})

/**
 * **A key is pinned where a literal constructor built its codec**, at the type as at the term. A
 * caller's adapter can decode to a literal type over a term that pins nothing, and the runtime reads
 * the term. So the type reads which constructor built the codec, and not the decoded type.
 */
describe('the type pins a key only where a literal constructor built the codec', () => {
    const tagA = held(string, string('A'), {
        encode: (v: 'A') => v,
        decode: (v: string) =>
            v === 'A' ? ('A' as const) : new CodecError(`'${v}' is not 'A'`),
    })
    const adapterOrB = union([
        object({ k: tagA, a: string }),
        object({ k: string('B'), b: string }),
    ])
    const threeWays = union([
        object({ k: tagA, x: string }),
        object({ k: string('A'), a: string }),
        object({ k: string('B'), b: string }),
    ])

    it('answers a literal that only an adapter decodes to with no member, because a plain clause never meets an adapter', () => {
        const kept = extract(adapterOrB, object({ k: string('A') }))
        expect(kept.def).toEqual({ kind: 'never' })
    })

    it('accepts a literal that a literal constructor pins', () => {
        const kept = extract(adapterOrB, object({ k: string('B') }))
        expect(
            kept.unsafeDecode({ M: { k: { S: 'B' }, b: { S: 'y' } } }),
        ).toEqual({ k: 'B', b: 'y' })
    })

    it('keeps the adapter member in the exclusion, as the runtime keeps it', () => {
        const rest = exclude(threeWays, object({ k: string('A') }))
        // the type of the result admits the row of the adapter member, which the runtime decodes
        const adapterRow: ReturnType<typeof rest.unsafeDecode> = {
            k: 'A',
            x: 'y',
        }
        expect(
            rest.unsafeDecode({ M: { k: { S: 'A' }, x: { S: 'y' } } }),
        ).toEqual(adapterRow)
    })

    it('drops the adapter member from the extraction, as the runtime drops it', () => {
        const kept = extract(threeWays, object({ k: string('A') }))
        const adapterRow: ReturnType<typeof kept.unsafeDecode> = {
            k: 'A',
            // @ts-expect-error the extraction keeps the member with the literal only
            x: 'y',
        }
        expect(
            failed(kept.decode({ M: { k: { S: 'A' }, x: { S: 'y' } } })),
        ).toBe(true)
        expect(adapterRow).toEqual({ k: 'A', x: 'y' })
    })
})

describe('a union of objects has the same slice', () => {
    /**
     * A dissection is a union of objects with a tag table over it, so the operation is one
     * implementation and not two. What the union has and the dissection does not is that a member
     * need not carry a tag at every key — the clause simply describes fewer of them.
     */
    const plain = union([
        object({ kind: string('a'), x: string }),
        object({ kind: string('b'), x: boolean }),
        object({ kind: string('c'), x: boolean, extra: optional(string) }),
    ])

    it('keeps the options the clause describes, and rebuilds a union', () => {
        const kept = extract(plain, object({ kind: string('a', 'b') }))
        expect(kept.def.kind).toBe('union')
        expect(kept.unsafeEncode({ kind: 'a', x: 'v' })).toEqual({
            M: { kind: { S: 'a' }, x: { S: 'v' } },
        })
        expect(failed(kept.encode({ kind: 'c', x: true } as never))).toBe(true)
    })

    /**
     * **A tag no option carries is answered at the type as at run time.** The base matches and the
     * alternatives do not meet: that is a fact about the values, and its answer is the empty
     * extraction.
     */
    it('answers a tag no option carries with no member, at the type as at run time', () => {
        const none = extract(plain, object({ kind: string('z') }))
        expect(none.def).toEqual({ kind: 'never' })
    })

    /**
     * **The slice runs the declaration guard again, and it has to.** A sub-selection of a certified
     * union is certified and a sub-selection of an uncertified one is not. A sublist of the options
     * keeps each property of each pair of options, so it needs no certificate in the model. The host
     * certifies, so rebuilding through `union` is how the host keeps it.
     */
    it('rebuilds through the declaration guard rather than assembling the term', () => {
        const kept = exclude(plain, object({ kind: string('c') }))
        // two options with one name set, told apart by their required literals — which stands only
        // because structural admission decides it, and the guard is what says so
        expect(
            kept.unsafeDecode({ M: { kind: { S: 'b' }, x: { BOOL: true } } }),
        ).toEqual({ kind: 'b', x: true })
    })
})

describe('discriminatedUnion slices like the dissection it is', () => {
    const visit = discriminatedUnion('type', [
        object({ type: string('CHECKUP'), petId: string }),
        object({ type: string('SHOT'), vaccine: string }),
    ])

    it('keeps the variant named and still reads its discriminator', () => {
        const only = extract(visit, object({ type: string('CHECKUP') }))
        const written = only.unsafeEncode({ type: 'CHECKUP', petId: 'p1' })
        expect(written).toEqual({
            M: { type: { S: 'CHECKUP' }, petId: { S: 'p1' } },
        })
        expect(only.unsafeDecode(written)).toEqual({
            type: 'CHECKUP',
            petId: 'p1',
        })
        expect(item(only).discriminator).toBe('type')
    })

    it('excludes it and leaves the other', () => {
        const rest = exclude(visit, object({ type: string('CHECKUP') }))
        expect(rest.unsafeEncode({ type: 'SHOT', vaccine: 'v' })).toEqual({
            M: { type: { S: 'SHOT' }, vaccine: { S: 'v' } },
        })
    })
})

/**
 * **A clause at a carrier literal is answered.** The model answers such a clause, so the type
 * answers it too. A `dynamoNumber` literal decodes
 * a `DynamoNumber` whose type holds the stored text, so the type compares the numerals as the run
 * time does. A `binary` literal decodes a `Uint8Array`, which has no literal type, and a numeral
 * from text that is no literal holds `string`. Where only such values decide a member, the
 * extraction and the exclusion each keep the member: each result type admits every member that the
 * run time keeps, and some that it drops.
 */
describe('a clause at a literal whose carrier is no primitive', () => {
    const one = orThrow(DynamoNumber.from('1'))
    const two = orThrow(DynamoNumber.from('2'))

    it('keeps at a `dynamoNumber` literal exactly the members that the run time keeps', () => {
        const byNumeral = union([
            object({ k: string('a'), n: dynamoNumber(one) }),
            object({ k: string('b'), n: dynamoNumber(two) }),
        ])
        const kept = extract(byNumeral, object({ n: dynamoNumber(one) }))
        expect(kept.unsafeEncode({ k: 'a', n: one })).toEqual({
            M: { k: { S: 'a' }, n: { N: '1' } },
        })
        // @ts-expect-error the run time drops the member at `2`, and the type compares the numerals
        expect(failed(kept.encode({ k: 'b', n: two }))).toBe(true)

        const rest = exclude(byNumeral, object({ n: dynamoNumber(one) }))
        expect(rest.unsafeEncode({ k: 'b', n: two })).toEqual({
            M: { k: { S: 'b' }, n: { N: '2' } },
        })
        // @ts-expect-error the run time drops the member at `1`, and the type compares the numerals
        expect(failed(rest.encode({ k: 'a', n: one }))).toBe(true)
    })

    it('compares two spellings of one number as one numeral, because the type holds the stored text', () => {
        const byNumeral = union([
            object({ k: string('a'), n: dynamoNumber(one) }),
            object({ k: string('b'), n: dynamoNumber(two) }),
        ])
        const kept = extract(
            byNumeral,
            object({
                n: dynamoNumber(orThrow(DynamoNumber.from('1.0'))),
            }),
        )
        expect(kept.unsafeEncode({ k: 'a', n: one })).toEqual({
            M: { k: { S: 'a' }, n: { N: '1' } },
        })
        // @ts-expect-error the run time drops the member at `2`, and the type compares the numerals
        expect(failed(kept.encode({ k: 'b', n: two }))).toBe(true)
    })

    it('answers a clause at a numeral that no member pins, and keeps no member, as the run time does', () => {
        const byNumeral = union([
            object({ k: string('a'), n: dynamoNumber(one) }),
            object({ k: string('b'), n: dynamoNumber(two) }),
        ])
        const none = extract(
            byNumeral,
            object({
                n: dynamoNumber(orThrow(DynamoNumber.from('3'))),
            }),
        )
        expect(none.def).toEqual({ kind: 'never' })
        // @ts-expect-error the run time keeps no member, and the type compares the numerals
        expect(failed(none.encode({ k: 'a', n: one }))).toBe(true)
    })

    it('admits every member that the run time keeps, where the type holds no text for the numeral', () => {
        const spelled: string = '1'
        const byNumeral = union([
            object({ k: string('a'), n: dynamoNumber(one) }),
            object({ k: string('b'), n: dynamoNumber(two) }),
        ])
        const kept = extract(
            byNumeral,
            object({
                n: dynamoNumber(orThrow(DynamoNumber.from(spelled))),
            }),
        )
        expect(kept.unsafeEncode({ k: 'a', n: one })).toEqual({
            M: { k: { S: 'a' }, n: { N: '1' } },
        })
        // the run time drops the member at `2`; the type holds no text for the clause, so it admits it
        const coarse: Parameters<typeof kept.encode>[0] = { k: 'b', n: two }
        expect(failed(kept.encode(coarse))).toBe(true)
    })

    it('answers a clause at a `binary` literal, and its type admits every member that the run time keeps', () => {
        const ab = new Uint8Array([1, 2])
        const cd = new Uint8Array([3, 4])
        const byBytes = union([
            object({ k: string('a'), b: binary(ab) }),
            object({ k: string('b'), b: binary(cd) }),
        ])
        const kept = extract(byBytes, object({ b: binary(ab) }))
        expect(kept.unsafeEncode({ k: 'a', b: ab })).toEqual({
            M: { k: { S: 'a' }, b: { B: ab } },
        })
        // the run time drops the member at other bytes; the type admits it, as it cannot compare bytes
        const coarse: Parameters<typeof kept.encode>[0] = { k: 'b', b: cd }
        expect(failed(kept.encode(coarse))).toBe(true)
    })
})

/**
 * **An object pattern reads through a `ref` to an object.** The run time resolves the `ref` and
 * compares the object that the entry names. The type reads the spec of that entry through the
 * closed `ref`, so a member whose `ref` names a cat is kept by a pattern that pins a cat, and is
 * dropped by a pattern that pins a dog. The `ref` stands bare in a slot, below a `list`, or below
 * an `array`.
 */
describe('an object pattern reads the object that a ref names, at the type as at run time', () => {
    const shelter = scope({
        Cat: object({ kind: string('cat') }),
        Dog: object({ kind: string('dog') }),
        Basket: object({ tag: string('basket'), pet: ref('Cat') }),
        Crate: object({ tag: string('crate'), pet: ref('Dog') }),
        Kennel: object({ tag: string('kennel'), pets: list(ref('Cat')) }),
        Run: object({ tag: string('run'), pets: list(ref('Dog')) }),
        Herd: object({ tag: string('herd'), pets: array(ref('Cat')) }),
        Pack: object({ tag: string('pack'), pets: array(ref('Dog')) }),
    })
    const cat = { M: { kind: { S: 'cat' } } }
    const dog = { M: { kind: { S: 'dog' } } }
    const catPattern = object({ kind: string('cat') })
    const optionsIn = (codec: { readonly def: Term }): number =>
        codec.def.kind === 'union' ? codec.def.options.length : 0

    it('keeps in the extraction the member whose ref names the pattern, and drops the other', () => {
        const bare = extract(
            union([shelter.Basket, shelter.Crate]),
            object({ pet: catPattern }),
        )
        expectTypeOf<Decoded<typeof bare>>().toEqualTypeOf<
            Decoded<typeof shelter.Basket>
        >()
        expect(
            failed(bare.decode({ M: { tag: { S: 'basket' }, pet: cat } })),
        ).toBe(false)
        expect(
            failed(bare.decode({ M: { tag: { S: 'crate' }, pet: dog } })),
        ).toBe(true)
        const below = extract(
            union([shelter.Kennel, shelter.Run]),
            object({ pets: list(catPattern) }),
        )
        expectTypeOf<Decoded<typeof below>>().toEqualTypeOf<
            Decoded<typeof shelter.Kennel>
        >()
        expect(
            failed(
                below.decode({
                    M: { tag: { S: 'kennel' }, pets: { L: [cat] } },
                }),
            ),
        ).toBe(false)
        expect(
            failed(
                below.decode({ M: { tag: { S: 'run' }, pets: { L: [dog] } } }),
            ),
        ).toBe(true)
        const many = extract(
            union([shelter.Herd, shelter.Pack]),
            object({ pets: array(catPattern) }),
        )
        expectTypeOf<Decoded<typeof many>>().toEqualTypeOf<
            Decoded<typeof shelter.Herd>
        >()
        expect(
            failed(
                many.decode({
                    M: { tag: { S: 'herd' }, pets: { L: [cat, cat] } },
                }),
            ),
        ).toBe(false)
        expect(
            failed(
                many.decode({ M: { tag: { S: 'pack' }, pets: { L: [dog] } } }),
            ),
        ).toBe(true)
    })

    it('keeps in the exclusion the member whose ref names another object', () => {
        const bare = exclude(
            union([shelter.Basket, shelter.Crate]),
            object({ pet: catPattern }),
        )
        expectTypeOf<Decoded<typeof bare>>().toEqualTypeOf<
            Decoded<typeof shelter.Crate>
        >()
        expect(
            failed(bare.decode({ M: { tag: { S: 'crate' }, pet: dog } })),
        ).toBe(false)
        expect(
            failed(bare.decode({ M: { tag: { S: 'basket' }, pet: cat } })),
        ).toBe(true)
        const below = exclude(
            union([shelter.Kennel, shelter.Run]),
            object({ pets: list(catPattern) }),
        )
        expectTypeOf<Decoded<typeof below>>().toEqualTypeOf<
            Decoded<typeof shelter.Run>
        >()
        const many = exclude(
            union([shelter.Herd, shelter.Pack]),
            object({ pets: array(catPattern) }),
        )
        expectTypeOf<Decoded<typeof many>>().toEqualTypeOf<
            Decoded<typeof shelter.Pack>
        >()
        expect(
            failed(
                many.decode({ M: { tag: { S: 'pack' }, pets: { L: [dog] } } }),
            ),
        ).toBe(false)
        expect(
            failed(
                many.decode({
                    M: { tag: { S: 'herd' }, pets: { L: [cat] } },
                }),
            ),
        ).toBe(true)
    })

    it('reads a recursive entry as far as the pattern goes, and agrees with the run time', () => {
        const litter = scope({
            Mother: object({
                tag: string('mother'),
                kits: array(ref('Mother')),
            }),
            Stray: object({ tag: string('stray'), kits: array(ref('Stray')) }),
        })
        const kits = object({
            kits: array(object({ tag: string('mother') })),
        })
        const kept = extract(union([litter.Mother, litter.Stray]), kits)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof litter.Mother>
        >()
        expect(optionsIn(kept)).toBe(1)
        const deeper = extract(
            union([litter.Mother, litter.Stray]),
            object({
                kits: array(
                    object({
                        tag: string('mother'),
                        kits: array(object({ tag: string('mother') })),
                    }),
                ),
            }),
        )
        expectTypeOf<Decoded<typeof deeper>>().toEqualTypeOf<
            Decoded<typeof litter.Mother>
        >()
        expect(optionsIn(deeper)).toBe(1)
    })
})

/**
 * **An object pattern reads each option of a union entry that a `ref` names.** The run time resolves
 * the `ref` to the union and reads it option by option: a member whose `ref` names the options that
 * the pattern covers is kept whole, and a member that the pattern covers in part keeps the covered
 * options. The closed `ref` carries the specs of the options, an option that names another union
 * entry reads as the options of that entry, and a base entry pins its literals.
 */
describe('an object pattern reads each option of a union entry that a ref names, at the type as at run time', () => {
    const shelter = scope({
        Cat: object({ kind: string('cat') }),
        Dog: object({ kind: string('dog') }),
        Bird: object({ kind: string('bird') }),
        Pets: union([ref('Cat'), ref('Dog')]),
        Zoo: union([ref('Pets'), ref('Bird')]),
        Name: string('rex', 'tom'),
        Basket: object({ tag: string('basket'), pet: ref('Pets') }),
        Crate: object({ tag: string('crate'), pet: ref('Dog') }),
        Cage: object({ tag: string('cage'), pet: ref('Zoo') }),
        Collar: object({ tag: string('collar'), nick: ref('Name') }),
        Tag: object({ tag: string('tag'), nick: string('max') }),
    })
    const cat = object({ kind: string('cat') })
    const dog = object({ kind: string('dog') })
    const row = (tag: string, kind: string) => ({
        M: { tag: { S: tag }, pet: { M: { kind: { S: kind } } } },
    })
    const optionsIn = (codec: { readonly def: Term }): number =>
        codec.def.kind === 'union' ? codec.def.options.length : 0

    it('keeps in the extraction each member whose union entry the pattern covers, and none in the exclusion', () => {
        const pattern = object({ pet: union([cat, dog]) })
        const kept = extract(union([shelter.Basket, shelter.Crate]), pattern)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof shelter.Basket> | Decoded<typeof shelter.Crate>
        >()
        expect(optionsIn(kept)).toBe(2)
        expect(failed(kept.decode(row('basket', 'cat')))).toBe(false)
        const rest = exclude(union([shelter.Basket, shelter.Crate]), pattern)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
        expect(rest.def.kind).toBe('never')
    })

    it('keeps the covered options of a member that the pattern covers in part', () => {
        const kept = extract(
            union([shelter.Basket, shelter.Crate]),
            object({ pet: dog }),
        )
        expectTypeOf<Decoded<typeof kept>['pet']>().toEqualTypeOf<{
            readonly kind: 'dog'
        }>()
        expect(failed(kept.decode(row('basket', 'dog')))).toBe(false)
        expect(failed(kept.decode(row('basket', 'cat')))).toBe(true)
        const rest = exclude(
            union([shelter.Basket, shelter.Crate]),
            object({ pet: dog }),
        )
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<{
            readonly tag: 'basket'
            readonly pet: { readonly kind: 'cat' }
        }>()
        expect(failed(rest.decode(row('basket', 'cat')))).toBe(false)
        expect(failed(rest.decode(row('basket', 'dog')))).toBe(true)
    })

    it('reads an option that names another union entry as the options of that entry', () => {
        const pattern = object({
            pet: union([cat, dog, object({ kind: string('bird') })]),
        })
        const kept = extract(union([shelter.Cage, shelter.Crate]), pattern)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof shelter.Cage> | Decoded<typeof shelter.Crate>
        >()
        const rest = exclude(union([shelter.Cage, shelter.Crate]), pattern)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
        expect(rest.def.kind).toBe('never')
    })

    it('reads an option that is an entry of another scope, as the options of a union entry in one scope', () => {
        const kennel = scope({
            Run: object({ tag: string('run'), pet: ref('Dog') }),
            Dog: object({ kind: string('dog'), home: optional(ref('Run')) }),
        })
        const yard = scope({
            Cat: object({ kind: string('cat'), home: optional(ref('Pen')) }),
            Pets: union([ref('Cat'), kennel.Dog]),
            Pen: object({ tag: string('pen'), pet: ref('Pets') }),
        })
        const pattern = object({ pet: union([cat, dog]) })
        const kept = extract(union([yard.Pen, kennel.Run]), pattern)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof yard.Pen> | Decoded<typeof kennel.Run>
        >()
        expect(optionsIn(kept)).toBe(2)
        const rest = exclude(union([yard.Pen, kennel.Run]), pattern)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
        expect(rest.def.kind).toBe('never')
    })

    it('reads the literals of a base entry that a ref names', () => {
        const pattern = object({ nick: string('rex', 'tom') })
        const kept = extract(union([shelter.Collar, shelter.Tag]), pattern)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof shelter.Collar>
        >()
        const rest = exclude(union([shelter.Collar, shelter.Tag]), pattern)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof shelter.Tag>
        >()
        expect(
            failed(
                kept.decode({
                    M: { tag: { S: 'collar' }, nick: { S: 'rex' } },
                }),
            ),
        ).toBe(false)
        expect(
            failed(
                rest.decode({ M: { tag: { S: 'tag' }, nick: { S: 'max' } } }),
            ),
        ).toBe(false)
    })
})

describe('the slice of an object keeps what the slice of its one-option union keeps', () => {
    const pattern = object({ kind: string('ADOPT', 'RETURN') })
    const byObject = extract(adoption, pattern)
    const byUnion = extract(wrapped, pattern)

    it('has the decoded type of the union slice', () => {
        expectTypeOf<Decoded<typeof byObject>>().toEqualTypeOf<
            Decoded<typeof byUnion>
        >()
    })
    it('has the option count of the union slice', () => {
        expect(optionsOf(byObject)).toHaveLength(1)
        expect(optionsOf(byObject)).toEqual(optionsOf(byUnion))
    })
    it('decodes a pool of the object as the union slice does', () => {
        expect(samePool(byObject, byUnion)).toBeGreaterThan(0)
    })
})

describe('a pattern that splits a field of the object gives the options of the union slice', () => {
    const pattern = object({ owner: object({ type: string('PERSON') }) })

    for (const [name, byObject, byUnion] of [
        ['extract', extract(adoption, pattern), extract(wrapped, pattern)],
        ['exclude', exclude(adoption, pattern), exclude(wrapped, pattern)],
    ] as const) {
        it(`${name}: has the option count and the pool of the union slice`, () => {
            expect(optionsOf(byObject)).toHaveLength(optionsOf(byUnion).length)
            expect(samePool(byObject, byUnion)).toBeGreaterThan(0)
        })
    }
    it('has the decoded type of the union slice', () => {
        const a = exclude(adoption, pattern)
        const b = exclude(wrapped, pattern)
        expectTypeOf<Decoded<typeof a>>().toEqualTypeOf<Decoded<typeof b>>()
        const c = extract(adoption, pattern)
        const d = extract(wrapped, pattern)
        expectTypeOf<Decoded<typeof c>>().toEqualTypeOf<Decoded<typeof d>>()
    })
})

describe('the exclusion of a pattern that fits the whole object is never', () => {
    const pattern = object({ kind: string('ADOPT', 'RETURN') })
    it('keeps no option, as the union slice keeps none', () => {
        expect(optionsOf(exclude(adoption, pattern))).toEqual([])
        expect(optionsOf(exclude(wrapped, pattern))).toEqual([])
    })
})

describe('a pattern that no member fits extracts never on an object, as on its one-option union', () => {
    it('extracts never and excludes all for a key that no member declares', () => {
        const stray = object({ missing: string('X') })
        const kept = extract(adoption, stray)
        const rest = exclude(adoption, stray)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof adoption>
        >()
        expect(kept.def.kind).toBe('never')
        expect(extract(wrapped, stray).def.kind).toBe('never')
        expect(rest.def).toEqual(exclude(wrapped, stray).def)
        samePool(rest, adoption)
    })

    it('extracts never for a fixed position of an array, which declares no position', () => {
        const route = object({ route: array(owner) })
        const fixed = object({
            route: list(object({ type: string('PERSON') })),
        })
        const kept = extract(route, fixed)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
        expect(extract(union([route]), fixed).def.kind).toBe('never')
    })

    it('refuses a split of an open key entry, with the message of the union', () => {
        const tagged = object({
            kind: string('LISTED'),
            tags: union([
                object({ id: string('tag-1') }, [string, optional(string)]),
                object({ id: string('tag-2') }, [string, optional(string)]),
            ]),
        })
        const pattern = object({ tags: object({ id: string('tag-1') }) })
        const onObject = refusal(() => extract(tagged, pattern))
        expect(onObject).toMatch(/open key entry/)
        expect(onObject).toBe(refusal(() => extract(union([tagged]), pattern)))
    })
})

describe('an option that is an entry whose held term names an empty entry', () => {
    const { Held } = scope({
        Gone: never,
        Held: held(ref('Gone'), string, {
            encode: (name: string) => new CodecError(`'${name}' is gone`),
            decode: (_gone: unknown) => '',
        }),
    })
    const pets = union([Held, object({ name: string })])

    it('is dropped by the exclusion of a pattern that every option fits, as the run time drops it', () => {
        const rest = exclude(pets, object({ name: string }))
        expect(rest.def.kind).toBe('never')
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<never>()
    })
})

/**
 * The defect that remains: a `held` that is an option of the union of an entry. The head of the
 * slice carries no scope, so the type cannot read the name, and the type keeps the option. The type
 * is wider than the value, and each value that the run time gives fits the type.
 */
describe('an option of the union of an entry whose held term names an empty entry', () => {
    const { Pets } = scope({
        Gone: never,
        Pets: union([
            held(ref('Gone'), string, {
                encode: (name: string) => new CodecError(`'${name}' is gone`),
                decode: (_gone: unknown) => '',
            }),
            object({ name: string }),
        ]),
    })

    it('is dropped by the exclusion at run time, and the type keeps the option', () => {
        const rest = exclude(Pets, object({ name: string }))
        expect(rest.def.kind).toBe('never')
        expectTypeOf<Decoded<typeof rest>>().not.toEqualTypeOf<never>()
    })
})

/**
 * **The slice reads a `fill` slot as a required slot, at each place where it compares.** A `fill`
 * field always gives a value, so at the `value` order the slot is required (`absentBelow`). Each
 * test below puts the `fill` slot where one comparison alone reads it, and a union at a second
 * field makes the slice go into the option, so a wrong order at that comparison loses the option.
 */
describe('the slice reads a fill slot as a required slot, at each place where it compares', () => {
    const pets = union([object({ t: string('a') }), object({ t: string('z') })])
    const inside = object({ t: string('a') })
    const aPet: AttributeValue = { M: { t: { S: 'a' } } }

    it('reads a declared fill slot as required where the pattern requires the key', () => {
        const kept = extract(
            union([object({ f: fill(string('a'), 'a'), pet: pets })]),
            object({ f: string('a'), pet: inside }),
        )
        expect(failed(kept.decode({ M: { pet: aPet } }))).toBe(false)
    })

    it('keeps an option whose list of objects holds a fill slot where the pattern requires the key', () => {
        const kept = extract(
            union([
                object({
                    items: array(object({ t: fill(string, 'a') })),
                    pet: pets,
                }),
            ]),
            object({ items: array(object({ t: string })), pet: inside }),
        )
        expect(
            failed(
                kept.decode({ M: { items: { L: [{ M: {} }] }, pet: aPet } }),
            ),
        ).toBe(false)
    })

    it('keeps the present part of a key that may be absent where the part holds a list of objects with a fill slot', () => {
        const kept = extract(
            union([
                object({
                    w: optional(array(object({ t: fill(string, 'a') }))),
                    pet: pets,
                }),
            ]),
            object({ w: array(object({ t: string })), pet: inside }),
        )
        expect(
            failed(kept.decode({ M: { w: { L: [{ M: {} }] }, pet: aPet } })),
        ).toBe(false)
    })

    it('keeps an option whose position holds a list of objects with a fill slot', () => {
        const kept = extract(
            union([
                object({
                    route: list(array(object({ t: fill(string, 'a') })), pets),
                }),
            ]),
            object({ route: list(array(object({ t: string })), inside) }),
        )
        expect(
            failed(
                kept.decode({
                    M: { route: { L: [{ L: [{ M: {} }] }, aPet] } },
                }),
            ),
        ).toBe(false)
    })

    it('keeps an object whose fill slot lies inside the join of the members of a union pattern', () => {
        const kept = extract(
            union([
                object({
                    pet: union([
                        object({ t: fill(string('a', 'b'), 'a') }),
                        object({ t: string('z') }),
                    ]),
                }),
            ]),
            object({
                pet: union([
                    object({ t: string('a') }),
                    object({ t: string('b') }),
                ]),
            }),
        )
        expect(failed(kept.decode({ M: { pet: { M: {} } } }))).toBe(false)
    })

    it('reads a fill slot that the pattern holds at its open key entry as required', () => {
        const kept = extract(
            union([object({ t: fill(string, 'a'), pet: pets })]),
            object({ pet: inside }, [string, optional(string)]),
        )
        expect(failed(kept.decode({ M: { pet: aPet } }))).toBe(false)
    })

    it('reads an object with a fill slot that the pattern holds at its open key entry as inside', () => {
        const kept = extract(
            union([object({ t: object({ u: fill(string, 'a') }), pet: pets })]),
            object({ pet: inside }, [string, optional(object({ u: string }))]),
        )
        expect(failed(kept.decode({ M: { t: { M: {} }, pet: aPet } }))).toBe(
            false,
        )
    })

    it('reads the open key entry of an option and of the pattern at the value order', () => {
        const run = () =>
            extract(
                union([
                    object({ pet: pets }, [
                        string,
                        optional(object({ t: fill(string, 'a') })),
                    ]),
                ]),
                // @ts-expect-error the extraction changes a member with an open key entry
                object({ pet: inside }, [
                    string,
                    optional(object({ t: string })),
                ]),
            )
        expect(run).toThrow(
            'a member has an open key entry, and a pattern splits declared names only',
        )
    })
})
describe('a pattern that splits a declared name of a member with an open key entry', () => {
    // the part of a member that lacks a declared name has no codec where an open key entry may hold
    // the name again, so each side that keeps a changed part is refused
    const open = union([
        object({ a: optional(object({ x: string })) }, [
            string,
            optional(string),
        ]),
    ])
    const scalar = object({ a: boolean(false) })

    it('refuses the exclusion, which keeps the member without the name', () => {
        // @ts-expect-error the exclusion changes a member with an open key entry
        const rest = () => exclude(open, scalar)
        expect(rest).toThrow(
            'a member has an open key entry, and a pattern splits declared names only',
        )
    })

    it('accepts the extraction, which keeps no part of the member', () => {
        const kept = extract(open, scalar)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<never>()
        expect(kept.def.kind).toBe('never')
    })
})

// a scope that the types refuse to bind by name, so the test reads each bound `ref` through an erased call
const bind = scope as unknown as <K extends string>(
    spec: Record<K, unknown>,
) => Record<K, AnyCodec>

/**
 * **A bound `ref` reads as its target when a pattern splits a field by position.** Two unions that
 * differ only in a `ref` to the list of the field must split the same, as the one list codec.
 */
describe('a bound ref reads as its target at the split of a list field', () => {
    const inner = union([
        object({ t: string('a') }),
        object({ t: string('b') }),
    ])
    const S = bind({
        Route: list(inner),
        RRoute: ref('Route'),
        Pat: list(object({ t: string('a') })),
        RPat: ref('Pat'),
    })
    const tagged = (route: AnyCodec) =>
        union([
            object({ k: string('x'), route: route as never }),
            object({ k: string('y'), route: route as never }),
        ]) as AnyCodec
    const encode = (codec: AnyCodec, t: 'a' | 'b') =>
        (
            codec as unknown as { unsafeEncode(v: unknown): unknown }
        ).unsafeEncode({ k: 'x', route: [{ t }] })

    it('a field that is a bound ref to a list splits like the list', () => {
        const pattern = object({ route: list(object({ t: string('a') })) })
        const viaRef = extract(tagged(S.RRoute) as never, pattern as never)
        const viaList = extract(tagged(S.Route) as never, pattern as never)
        expect(optionsOf(viaRef as AnyCodec)).toHaveLength(
            optionsOf(viaList as AnyCodec).length,
        )
        expect(encode(viaRef as AnyCodec, 'a')).toEqual(
            encode(viaList as AnyCodec, 'a'),
        )
        expect(() => encode(viaRef as AnyCodec, 'b')).toThrow()
        expect(() => encode(viaList as AnyCodec, 'b')).toThrow()
    })

    it('a pattern field that is a bound ref to a list splits by position', () => {
        const sliced = extract(
            tagged(S.Route) as never,
            object({ route: S.RPat as never }) as never,
        ) as AnyCodec
        expect(optionsOf(sliced)).toHaveLength(2)
        expect(() => encode(sliced, 'b')).toThrow()
        expect(encode(sliced, 'a')).toBeDefined()
    })
})

describe('a field that holds a union of objects slices through the marks of both sides', () => {
    it('keeps the part of a member that fits an optional field of the pattern, as at run time', () => {
        const byKind = union([
            object({
                kind: string('A'),
                y: union([
                    object({ u: string('p', 'q') }),
                    object({ w: undefinable(string('p')) }),
                ]),
            }),
            object({ kind: string('B'), y: optional(object({ u: number })) }),
        ])
        const kept = extract(
            byKind,
            object({ kind: string('A'), y: optional(object({ u: string })) }),
        )
        const inside: Decoded<typeof kept> = { kind: 'A', y: { u: 'p' } }
        expect(kept.encode(inside)).not.toBeInstanceOf(CodecError)
    })

    it('keeps the present part of a member that fits an undefinable field of the pattern, as at run time', () => {
        const byKind = union([
            object({
                kind: string('A'),
                y: optional(
                    union([
                        object({ u: string('p') }),
                        object({ w: string('q') }),
                    ]),
                ),
            }),
        ])
        const kept = extract(
            byKind,
            object({ y: undefinable(object({ u: string })) }),
        )
        const inside: Decoded<typeof kept> = { kind: 'A', y: { u: 'p' } }
        expect(kept.encode(inside)).not.toBeInstanceOf(CodecError)
    })

    it('drops a member whose field may be absent and does not fit whole, because the run time splits such a field at presence alone', () => {
        const byKind = union([
            object({
                kind: string('A'),
                y: undefinable(object({ u: string('p') })),
            }),
            object({
                kind: string('B'),
                y: undefinable(object({ u: number })),
            }),
        ])
        const kept = extract(
            byKind,
            object({ y: undefinable(object({ u: number })) }),
        )
        // @ts-expect-error the extraction holds no A
        const a: Decoded<typeof kept> = { kind: 'A', y: undefined }
        expect(kept.encode(a)).toBeInstanceOf(CodecError)
    })
})
