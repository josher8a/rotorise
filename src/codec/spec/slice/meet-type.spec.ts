/**
 * The type of a meet agrees with the run time: it reads the values that the run time keeps, the
 * options of a cyclic scope entry, and the presence of a slot.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import { DynamoNumber } from '../../attribute'
import type { AnyCodec, Decoded } from '../../codec'
import {
    array,
    boolean,
    CodecError,
    decimal,
    exclude,
    extract,
    fill,
    held,
    item,
    legacy,
    list,
    meet,
    never,
    nullValue,
    number,
    object,
    opaque,
    optional,
    ref,
    refine,
    scope,
    set,
    string,
    termOf,
    undefinable,
    union,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import { failed, orThrow } from '../../result'
import { fits } from '../../separation'
import { meetOrdered } from './meet.testkit'

/** The definition of a codec, read through `AnyCodec` because a meet at `never` has the type `never`. */
const defOf = (codec: AnyCodec) => codec.def

describe('the type of a meet reads the values that the run time keeps', () => {
    /** A base meets its literal at the literal, in the type and in the term. */
    it('meets a base and its literal at the literal', () => {
        const one = meet(string, string('q'))
        expectTypeOf<Decoded<typeof one>>().toEqualTypeOf<'q'>()
        expect(one.def).toEqual(string('q').def)
        const field = meet(object({ a: string }), object({ a: string('q') }))
        expectTypeOf<Decoded<typeof field>>().toEqualTypeOf<{
            readonly a: 'q'
        }>()
        expect(field.def).toEqual(object({ a: string('q') }).def)
    })

    it('meets two lists and two sets by element', () => {
        const lists = meet(
            object({ a: array(string) }),
            object({ a: array(string('q')) }),
        )
        expectTypeOf<Decoded<typeof lists>>().toEqualTypeOf<{
            readonly a: readonly 'q'[]
        }>()
        expect(lists.def).toEqual(object({ a: array(string('q')) }).def)
        const fixed = meet(
            object({ a: list(string, boolean) }),
            object({ a: list(string('q'), boolean) }),
        )
        expectTypeOf<Decoded<typeof fixed>>().toEqualTypeOf<{
            readonly a: readonly ['q', boolean]
        }>()
        expect(fixed.def).toEqual(object({ a: list(string('q'), boolean) }).def)
        const sets = meet(
            object({ a: set(string) }),
            object({ a: set(string) }),
        )
        expectTypeOf<Decoded<typeof sets>>().toEqualTypeOf<{
            readonly a: ReadonlySet<string>
        }>()
        expect(sets.def).toEqual(object({ a: set(string) }).def)
    })

    /** Two bases of different members hold no common value, so the type is `never` as the term is. */
    it('meets two bases of different members at never', () => {
        const field = meet(object({ a: string }), object({ a: boolean }))
        expectTypeOf(field).toBeNever()
        expect(defOf(field)).toEqual(never.def)
        const bare = meet(string, boolean)
        expectTypeOf(bare).toBeNever()
        expect(defOf(bare)).toEqual(never.def)
    })

    /**
     * **Two literal sets meet at their common literals**, in the type as in the term. The decoded
     * type holds the literals that the term holds, and no literal of one side alone.
     */
    it('meets a factor that holds no value, on either side or on both sides, at never', () => {
        const none = union([] as const)
        const one = object({ b: string })
        expectTypeOf(meet(none, one)).toBeNever()
        expectTypeOf(meet(one, none)).toBeNever()
        expectTypeOf(meet(none, none)).toBeNever()
        // the run time answers the bottom term for each of the three
        expect(defOf(meet(none, one)).kind).toBe('never')
        expect(defOf(meet(one, none)).kind).toBe('never')
        expect(defOf(meet(none, none)).kind).toBe('never')
    })

    it('meets two literal sets that share a literal at the common literal', () => {
        const both = meet(string('x', 'y'), string('y', 'z'))
        expectTypeOf<Decoded<typeof both>>().toEqualTypeOf<'y'>()
        expect(both.def).toEqual(string('y').def)
    })

    it('meets two literal sets that share several literals at the union of the common literals', () => {
        const both = meet(string('x', 'y', 'z'), string('z', 'y', 'w'))
        expectTypeOf<Decoded<typeof both>>().toEqualTypeOf<'y' | 'z'>()
        expect(both.def).toEqual(string('y', 'z').def)
    })

    it('meets two literal sets of numbers at the common numeral', () => {
        const one = orThrow(DynamoNumber.from('1'))
        const two = orThrow(DynamoNumber.from('2'))
        const three = orThrow(DynamoNumber.from('3'))
        const both = meet(dynamoNumber(one, two), dynamoNumber(two, three))
        expectTypeOf<Decoded<typeof both>>().toEqualTypeOf<typeof two>()
        expect(both.def).toEqual(dynamoNumber(two).def)
    })

    it('meets two literal sets that share no literal at never', () => {
        const none = meet(string('x', 'y'), string('z', 'w'))
        expectTypeOf(none).toBeNever()
        expect(defOf(none)).toEqual(never.def)
    })

    /** A field that holds the meet reads the common literals too, so the object holds no other literal. */
    it('meets two literal sets under one name at the common literal', () => {
        const both = meet(
            object({ a: string('x', 'y') }),
            object({ a: string('y', 'z') }),
        )
        expectTypeOf<Decoded<typeof both>>().toEqualTypeOf<{
            readonly a: 'y'
        }>()
        expect(both.def).toEqual(object({ a: string('y') }).def)
    })

    /**
     * **Two codecs whose stored members cannot meet have the bottom as their meet**, whatever adapter
     * sits over them: no attribute is stored by both, so no value is held by both.
     */
    it('meets string and number at never', () => {
        const bare = meet(string, number)
        expectTypeOf(bare).toBeNever()
        expect(defOf(bare)).toEqual(never.def)
        const named = meet(object({ a: string }), object({ a: number }))
        expectTypeOf(named).toBeNever()
        expect(defOf(named)).toEqual(never.def)
    })

    it('meets decimal and string at never, because decimal stores a number', () => {
        const bare = meet(decimal, string)
        expectTypeOf(bare).toBeNever()
        expect(defOf(bare)).toEqual(never.def)
        expect(defOf(meet(string, decimal))).toEqual(never.def)
    })

    /**
     * **A refinement reads through**: the meet refines the meet of the inner term by the same
     * predicate, and each pair of that meet is a pair of the inner term.
     */
    it('refines the meet of the inner term by the predicate of the refinement', () => {
        const isA = (value: string): value is string => value.startsWith('a')
        const both: AnyCodec = meet(refine(string, isA), string('a1', 'b'))
        expect(failed(both.decode({ S: 'a1' }))).toBe(false)
        expect(failed(both.decode({ S: 'b' }))).toBe(true)
        expect(failed(both.decode({ S: 'a2' }))).toBe(true)
        const reversed: AnyCodec = meet(string('a1', 'b'), refine(string, isA))
        expect(failed(reversed.decode({ S: 'a1' }))).toBe(false)
        expect(failed(reversed.decode({ S: 'b' }))).toBe(true)
        expect(defOf(meet(refine(string, isA), boolean))).toEqual(never.def)
    })

    /**
     * **The type reads both sides open, as the run time does.** A closed `{ c }` lies below an open
     * `{ m? }`, and an open `{ c }` does not. So the meet holds the optional name of the other side.
     */
    it('holds an optional name that one side alone declares, for a refinement and for an older reading', () => {
        const plain = object({ c: string })
        const other = object({ m: optional(string) })
        const refined = refine(plain, (v): v is typeof v => v.c !== '')
        const aged = legacy({ current: plain, older: object({ c: decimal }) })
        const row = { M: { c: { S: 'k' }, m: { S: 'z' } } }
        const control = meet(plain, other)
        const value: Decoded<typeof control> = { c: 'k', m: 'z' }
        expect(control.decode(row)).toEqual(value)
        const refinedFirst = meet(refined, other)
        const one: Decoded<typeof refinedFirst> = { c: 'k', m: 'z' }
        expect(refinedFirst.decode(row)).toEqual(one)
        const refinedLast = meet(other, refined)
        const two: Decoded<typeof refinedLast> = { c: 'k', m: 'z' }
        expect(refinedLast.decode(row)).toEqual(two)
        const agedFirst = meet(aged, other)
        const three: Decoded<typeof agedFirst> = { c: 'k', m: 'z' }
        expect(agedFirst.decode(row)).toEqual(three)
        const agedLast = meet(other, aged)
        const four: Decoded<typeof agedLast> = { c: 'k', m: 'z' }
        expect(agedLast.decode(row)).toEqual(four)
    })

    /**
     * **The type reads a `held` open at both sides.** An undeclared name goes from the row to the value,
     * so an adapter over an object overlaps an object with another name, and neither lies below.
     */
    it('refuses a held over an object beside an object with another name, and builds the plain pair', () => {
        const c = object({ c: string })
        type Value = Decoded<typeof c>
        const h = held(c, c, {
            encode: (v: Value) => v,
            decode: (v: Value) => v,
        })
        const m = object({ m: string })
        const maybe = object({ m: optional(string) })
        // @ts-expect-error the adapter decides which rows with `m` relate one value
        expect(() => meet(h, m)).toThrow(CodecError)
        // @ts-expect-error the same pair in the other order
        expect(() => meet(m, h)).toThrow(CodecError)
        // @ts-expect-error the closed `{ c }` lies below the open `{ m? }`, and the open `{ c }` does not
        expect(() => meet(h, maybe)).toThrow(CodecError)
        // @ts-expect-error the same pair in the other order
        expect(() => meet(maybe, h)).toThrow(CodecError)
        const aged = legacy({ current: h, older: object({ c: decimal }) })
        // @ts-expect-error the older reading writes as the adapter
        expect(() => meet(aged, m)).toThrow(CodecError)
        const row = { M: { c: { S: 'k' }, m: { S: 'z' } } }
        const plain = legacy({ current: c, older: object({ c: decimal }) })
        for (const met of [meet(c, m), meet(c, maybe), meet(plain, m)])
            expect(met.decode(row)).toEqual({ c: 'k', m: 'z' })
    })

    /**
     * **A refinement meets through an adapter.** A pair of the meet is one row and one value that
     * both sides relate, so the predicate reads that value on either side. The meet refines the
     * other side by the predicate.
     */
    it('refines the other side by the predicate where the other side holds an adapter', () => {
        const notOne = (value: string): value is string => value !== '1'
        const both: AnyCodec = meet(refine(decimal, notOne), decimal)
        expect(failed(both.decode({ N: '2.5' }))).toBe(false)
        expect(failed(both.decode({ N: '1' }))).toBe(true)
        expect(failed(both.decode({ S: '2.5' }))).toBe(true)
        const positive = (value: string): value is string =>
            !value.startsWith('-')
        const listed: AnyCodec = meet(
            refine(decimal, positive),
            decimal('1', '-2.5'),
        )
        expect(failed(listed.decode({ N: '1' }))).toBe(false)
        expect(failed(listed.decode({ N: '-2.5' }))).toBe(true)
        expect(failed(listed.decode({ N: '3' }))).toBe(true)
    })

    /**
     * **Two parts whose caller views share no value meet at the bottom**, in both orders. `decimal`
     * and `number` store one member, so the stored views share each attribute. `decimal` decodes a
     * text and `number` decodes a number, so no row relates one value on both sides.
     */
    it('meets decimal and number at never, because their caller views share no value', () => {
        const bare = meet(decimal, number)
        expectTypeOf(bare).toBeNever()
        expect(defOf(bare)).toEqual(never.def)
        const reversed = meet(number, decimal)
        expectTypeOf(reversed).toBeNever()
        expect(defOf(reversed)).toEqual(never.def)
    })

    /**
     * **A `held` part that neither side fits, apart in neither view, is refused.** The adapter of
     * the part is an opaque function, and the function decides which common rows relate one value.
     * The type refuses the first two calls below, and builds the third, which meets two caller adapters.
     */
    it('refuses a held part that neither side fits where the views overlap', () => {
        const shifted = held(number, number, {
            encode: (value: number) => value + 1,
            decode: (value: number) => value - 1,
        })
        // @ts-expect-error the type refuses the pair, and the run time carries the reason
        expect(() => meet(shifted, number(1, 2))).toThrow(
            /`held` part that fits neither side.*opaque function/,
        )
        // @ts-expect-error the type refuses the pair, and the run time carries the reason
        expect(() => meet(number(1, 2), shifted)).toThrow(
            /`held` part that fits neither side.*opaque function/,
        )
        const shiftedAgain = held(number, number, {
            encode: (value: number) => value + 1,
            decode: (value: number) => value - 1,
        })
        expect(() => meet(shifted, shiftedAgain)).toThrow(
            /`held` part that fits neither side.*opaque function/,
        )
    })

    /**
     * **Two literal sets under one adapter meet at their common literals**, as the model's
     * `Codec.meet` intersects the graphs. One adapter relates one inner literal to one outer
     * literal, so the common rows are the rows of the common literals. Two adapters stay refused.
     */
    it('meets two literal sets under one adapter at the common literals', () => {
        const text = meet(decimal('1', '2'), decimal('2', '3'))
        expectTypeOf<Decoded<typeof text>>().toEqualTypeOf<'2'>()
        expect(failed(text.decode({ N: '2' }))).toBe(false)
        expect(failed(text.decode({ N: '1' }))).toBe(true)
        expect(failed(text.decode({ N: '3' }))).toBe(true)
        const float = meet(number(1, 2), number(2, 3))
        expectTypeOf<Decoded<typeof float>>().toEqualTypeOf<2>()
        expect(failed(float.decode({ N: '2' }))).toBe(false)
        expect(failed(float.decode({ N: '1' }))).toBe(true)
        expect(failed(float.decode({ N: '3' }))).toBe(true)
        const none = meet(number(1, 2), number(3, 4))
        expectTypeOf(none).toBeNever()
        expect(defOf(none)).toEqual(never.def)
    })

    /**
     * **Two `held` parts with two adapters that differ for certain are refused at the call**, as the
     * run time refuses them: the type reads a library name or the name of `number`'s adapter against
     * a caller's adapter. The refusal lands on the factors through an intersection with the
     * parameter, as the refusal of an open factor does.
     */
    it('refuses at the call two held parts whose adapters differ and whose views overlap', () => {
        const shifted = held(number, number, {
            encode: (value: number) => value + 1,
            decode: (value: number) => value - 1,
        })
        // @ts-expect-error a caller's adapter against the adapter of `number`
        expect(() => meet(shifted, number(1, 2))).toThrow(/`held` part/)
        // @ts-expect-error the same pair, reversed
        expect(() => meet(number(1, 2), shifted)).toThrow(/`held` part/)
        // @ts-expect-error a caller's adapter against the adapter of `number`, with no literal set
        expect(() => meet(shifted, number)).toThrow(/`held` part/)
    })

    /** The pairs that the run time builds stay built, at the call too. */
    it('builds the pairs of held parts that the run time builds', () => {
        const shifted = held(number, number, {
            encode: (value: number) => value + 1,
            decode: (value: number) => value - 1,
        })
        const widened = legacy({ current: string, older: decimal })
        expect(() => meet(decimal('1', '2'), decimal('2', '3'))).not.toThrow()
        expect(() => meet(decimal('1', '2'), decimal)).not.toThrow()
        expect(() => meet(number(1, 2), number)).not.toThrow()
        expect(() => meet(decimal, number)).not.toThrow()
        expect(() => meet(widened, string('q'))).not.toThrow()
        expect(() => meet(shifted, shifted)).not.toThrow()
    })

    /**
     * **One type, two run-time results: the limit that TypeScript forces.** `meet(shifted, shifted)`
     * meets one adapter object with itself, and the run time builds the meet. `meet(shifted,
     * again)` meets two adapter objects that have one type, and the run time refuses the meet,
     * because adapter identity is object identity. A structural type holds no object identity, so
     * the two calls have one type, and a refusal of the second refuses the first. The check that
     * fails is the call of the first with a refusal of two caller adapters.
     */
    it('builds in the type two caller adapters of one type, and the run time refuses the pair of two objects', () => {
        const shifted = held(number, number, {
            encode: (value: number) => value + 1,
            decode: (value: number) => value - 1,
        })
        const again = held(number, number, {
            encode: (value: number) => value + 1,
            decode: (value: number) => value - 1,
        })
        expectTypeOf(shifted).toEqualTypeOf(again)
        expect(() => meet(shifted, shifted)).not.toThrow()
        expect(() => meet(shifted, again)).toThrow(/`held` part/)
    })

    /**
     * **An older reading below a field is no refusal of the type.** The type reads the top node of
     * each factor, and the older reading sits below a field of an object. The type builds the union
     * below, and the run time refuses it: the two options overlap through an adapter.
     */
    it('builds in the type an older reading below a field, and the run time refuses the union', () => {
        const widened = legacy({ current: string, older: decimal })
        expect(() =>
            union([object({ x: widened }), object({ x: number })]),
        ).toThrow(/not shown compatible/)
    })

    /**
     * **The meet of an older reading below the top node is no refusal of the type.** The type reads
     * the top node of each factor. Below a field or inside an option, both sides read `N 1` to "1",
     * and the two sides write "1" to two attributes, so the run time refuses the meet that the type
     * builds.
     */
    it('builds in the type the meet of an older reading below the top node, and the run time refuses the meet', () => {
        const widened = legacy({ current: string, older: decimal })
        expect(() =>
            meet(object({ x: widened }), object({ x: decimal })),
        ).toThrow(/`legacy` part/)
        expect(() =>
            meet(union([nullValue, widened]), union([nullValue, decimal])),
        ).toThrow(/`legacy` part/)
    })

    /**
     * **An older reading that neither side fits, apart in neither view, is refused at the call**, as
     * the run time refuses it. Both sides read `N 1` to "1", and the two sides write "1" to two
     * attributes, so a pair that both read holds a value that no common pair writes.
     */
    it('refuses at the call an older reading against a held literal', () => {
        const widened = legacy({ current: string, older: decimal })
        // @ts-expect-error the older reading fits neither side, and the views overlap
        expect(() => meet(widened, decimal('1'))).toThrow(/`legacy` part/)
    })

    /**
     * **A plain part against an opaque part fits neither side, and the views overlap**, so the run
     * time refuses the pair in each order. The refusal lands at the call, through an intersection
     * with the parameter.
     */
    it('refuses at the call a plain part against an opaque part, in both orders', () => {
        // @ts-expect-error `string` is below no opaque part that holds a function, and no view is apart
        expect(() => meet(string, opaque('lossy'))).toThrow(
            /`held` part that fits neither side/,
        )
        // @ts-expect-error the same pair, reversed
        expect(() => meet(opaque('lossy'), string)).toThrow(
            /`held` part that fits neither side/,
        )
    })

    /** A plain part that the views keep apart meets at the bottom, with no refusal. */
    it('meets two plain parts that the views keep apart at never', () => {
        const apart = meet(string, number)
        expectTypeOf(apart).toBeNever()
        expect(defOf(apart)).toEqual(never.def)
    })

    /** Two held parts of one adapter are no refusal: one adapter relates one inner literal to one outer. */
    it('builds two held parts of one adapter', () => {
        const same = meet(decimal, decimal)
        expect(failed(same.decode({ N: '1' }))).toBe(false)
        const common = meet(decimal('1', '2'), decimal('2', '3'))
        expectTypeOf<Decoded<typeof common>>().toEqualTypeOf<'2'>()
    })

    /** A held part that one side fits is no refusal, at the call as at run time. */
    it('meets a held literal set at the part that lies below the other', () => {
        for (const both of [
            meet(decimal('1', '2'), decimal),
            meet(decimal, decimal('1', '2')),
        ]) {
            expect(failed(both.decode({ N: '1' }))).toBe(false)
            expect(failed(both.decode({ N: '3' }))).toBe(true)
        }
    })

    /**
     * **An older reading holds each pair of its current form**, so a side below the current form is
     * the meet.
     */
    it('meets a side below the current form of an older reading at that side', () => {
        const widened = legacy({ current: string, older: decimal })
        expect(meet(widened, string('q')).def).toEqual(string('q').def)
        expect(meet(string('q'), widened).def).toEqual(string('q').def)
    })
})

describe('a meet over a cyclic scope entry that is a union reads the options of the entry', () => {
    const cyclic = scope({
        k0: object({ w: optional(ref('k1')) }),
        k1: union([object({ v: string }), ref('k0')]),
    })

    it('holds the names of an option of the entry beside the names of the other factor, as the run time holds them', () => {
        const met = meet(object({ x: string }), cyclic.k1)
        const both: Decoded<typeof met> = { x: 'a', v: 'a' }
        const back = orThrow(met.decode(orThrow(met.encode(both))))
        expect(back).toEqual(both)
    })
})

describe('the presence of a slot in the meet and in the order of the slice', () => {
    const loose = (codec: unknown) =>
        item(codec as never) as unknown as {
            decode: (value: unknown) => unknown
        }
    const Legacy = object({
        petId: fill(string, 'unknown'),
    })

    /**
     * A fill reads as a required slot at the `value` order, so it lies below `optional` and the
     * meet keeps the fill. A union around the pattern changes no answer.
     */
    it('meets a fill and an optional slot at the fill, at the order of the slice', () => {
        const optionalId = object({ petId: optional(string) })
        const wrapped = union([optionalId, object({ age: number })])
        expect(loose(meetOrdered(Legacy, optionalId)).decode({})).toEqual({
            petId: 'unknown',
        })
        expect(loose(meetOrdered(Legacy, wrapped)).decode({})).toEqual({
            petId: 'unknown',
        })
        expect(fits(termOf(Legacy), termOf(optionalId))).toBe(true)
    })

    it('meets two fills at the first fill, at the order of the slice, where the pattern holds the second', () => {
        const other = object({
            petId: fill(string, 'stray'),
        })
        expect(loose(meetOrdered(Legacy, other)).decode({})).toEqual({
            petId: 'unknown',
        })
    })

    /**
     * `undefinable` pairs the absent row with `{ k: undefined }`, so a slot that holds the absent
     * row splits at it, whatever the mark. `fits` and `exclude` read the same split.
     */
    it('splits undefinable at its absent row, as optional', () => {
        const Pet = object({ nickname: undefinable(string) })
        const Named = union([
            object({ nickname: undefinable(number) }),
            object({ nickname: string }),
        ])
        expect(fits(termOf(Pet), termOf(Named))).toBe(true)
        expect(
            termOf(
                (exclude as (a: unknown, b: unknown) => AnyCodec)(
                    union([Pet]),
                    Named,
                ),
            ),
        ).toEqual({ kind: 'never' })
    })

    /**
     * An undeclared name of a closed side is an optional slot over the block of that side. The greatest
     * lower bound of `optional(never)` and `undefinable(string)` is `undefinable(never)`, which
     * holds the absent row with the key set to `undefined`.
     */
    it('meets an undeclared name of a closed option and an undefinable name at undefinable over never', () => {
        const Closed = object({ petId: string })
        const Named = object({ nickname: undefinable(string) })
        expect(termOf(meetOrdered(Closed, Named))).toEqual(
            termOf(object({ petId: string, nickname: undefinable(never) })),
        )
        expect(fits(termOf(Closed), termOf(Named))).toBe(false)
    })
})

describe('the presence lift in the type gives the answer of the run time', () => {
    /**
     * A slot that may be absent is the join of its absent row and its present values, in the type as
     * at run time. The type of `extract` keeps the option that holds the absent row.
     */
    it('keeps the option that holds an optional name when extract splits the name at its absent row', () => {
        const Pets = union([
            object({ nickname: optional(string) }),
            object({ age: number }),
        ])
        const Named = union([
            object({ nickname: string }),
            object({ nickname: optional(number) }),
        ])
        const kept = extract(Pets, Named)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            { readonly nickname?: string } | { readonly age: number }
        >()
        expect(termOf(kept)).toEqual(termOf(Pets))
    })

    /**
     * Two optional slots meet at an optional slot over the meet of their codecs, and the meet of two
     * codecs at `never` holds the absent row.
     */
    it('meets two optional names at an optional name over the meet of the two codecs', () => {
        const Clash = meet(
            object({ nickname: optional(string) }),
            object({ nickname: optional(number) }),
        )
        expectTypeOf<Decoded<typeof Clash>>().toEqualTypeOf<{
            readonly nickname?: never
        }>()
        expect(orThrow(item(Clash).decode({}))).toEqual({})
        const Shared = meet(
            object({ nickname: optional(string('Rex', 'Fido')) }),
            object({ nickname: optional(string('Fido', 'Bo')) }),
        )
        expectTypeOf<Decoded<typeof Shared>>().toEqualTypeOf<{
            readonly nickname?: 'Fido'
        }>()
        expect(failed(item(Shared).decode({ nickname: { S: 'Rex' } }))).toBe(
            true,
        )
    })

    it('keeps the fill when two slots of one type meet', () => {
        const Legacy = object({
            petId: fill(string, 'unknown'),
        })
        const Twice = meet(Legacy, Legacy)
        expectTypeOf(Twice.spec.petId.mark).toEqualTypeOf<'fill'>()
        expect(orThrow(item(Twice).decode({}))).toEqual({ petId: 'unknown' })
    })

    /**
     * `undefinable` lies below `optional`, so the two meet at `undefinable`. A closed option that does
     * not declare the name holds `nickname` as an optional slot over `never`, so `extract` of the
     * option against an `undefinable` pattern keeps nothing, in the type as at run time.
     */
    it('meets undefinable and optional at undefinable, and extracts nothing from a closed option that lacks an undefinable name', () => {
        const Both = meet(
            object({ nickname: undefinable(string) }),
            object({ nickname: optional(string) }),
        )
        expectTypeOf<Decoded<typeof Both>>().toEqualTypeOf<{
            readonly nickname: string | undefined
        }>()
        const Closed = object({ petId: string })
        const Named = object({ nickname: undefinable(string) })
        const none = extract(Closed, Named)
        expectTypeOf<Decoded<typeof none>>().toEqualTypeOf<never>()
        expect(termOf(none)).toEqual({ kind: 'never' })
    })
})

describe('the type of a meet with a declared opaque', () => {
    const Named = object({ k: string })
    type Open = { readonly k: string } & { readonly [name: string]: unknown }

    it('keeps a codec that reads each row as its raw value', () => {
        const one = meet(string, opaque)
        expectTypeOf<Decoded<typeof one>>().toEqualTypeOf<string>()
        const field = meet(Named, object({ k: opaque }))
        expectTypeOf<Decoded<typeof field>>().toEqualTypeOf<{
            readonly k: string
        }>()
        expect(field.def).toEqual(Named.def)
    })

    it('is never where the values of the adapter are not raw', () => {
        expectTypeOf(meet(decimal, opaque)).toBeNever()
        expectTypeOf(meet(opaque, decimal)).toBeNever()
        expectTypeOf(
            meet(object({ k: decimal }), object({ k: opaque })),
        ).toBeNever()
        expect(defOf(meet(object({ k: decimal }), opaque))).toEqual(never.def)
    })

    it('refuses at the call a caller function that can give the raw value', () => {
        // @ts-expect-error `number` gives a number, and the type cannot read its function
        expect(() => meet(number, opaque)).toThrow(CodecError)
        // @ts-expect-error the refusal reads both orders
        expect(() => meet(opaque, number)).toThrow(CodecError)
    })

    it('reads a legacy by its current form', () => {
        const one = meet(legacy({ current: string, older: decimal }), opaque)
        expectTypeOf<Decoded<typeof one>>().toEqualTypeOf<string>()
        expect(orThrow(one.decode({ S: 'x' }))).toBe('x')
    })

    it('is an open object where an object meets opaque, alone and in an array', () => {
        const left = meet(Named, opaque)
        const right = meet(opaque, Named)
        expectTypeOf<Decoded<typeof left>>().toEqualTypeOf<Open>()
        expectTypeOf<Decoded<typeof right>>().toEqualTypeOf<Open>()
        const listed = meet(array(Named), opaque)
        expectTypeOf<Decoded<typeof listed>>().toEqualTypeOf<readonly Open[]>()
        const row = { M: { k: { S: 'x' }, z: { S: 'y' } } }
        expect(orThrow(left.decode(row))).toEqual({ k: 'x', z: 'y' })
        expect(orThrow(listed.decode({ L: [row] }))).toEqual([
            { k: 'x', z: 'y' },
        ])
    })

    it('refuses a factor after an open result, because the type reads no open block, and takes opaque last', () => {
        const more = object({ q: string })
        // @ts-expect-error the meet of the first two factors is open
        expect(defOf(meet(Named, opaque, more)).kind).toBe('object')
        const last = meet(Named, more, opaque)
        expectTypeOf<Decoded<typeof last>['q']>().toEqualTypeOf<string>()
        expect(defOf(last).kind).toBe('object')
    })

    it('opens a recursive codec at each level', () => {
        const Tree = scope({
            Tree: object({ v: string, n: optional(ref('Tree')) }),
        }).Tree
        const open = meet(Tree, opaque)
        type Below = NonNullable<Decoded<typeof open>['n']>
        expectTypeOf<Below['v']>().toEqualTypeOf<string>()
        expectTypeOf<Below['other']>().toEqualTypeOf<unknown>()
        const row = { M: { v: { S: 'x' }, z: { S: 'y' } } }
        expect(orThrow(open.decode(row))).toEqual({ v: 'x', z: 'y' })
    })
})
