/**
 * **A pattern splits a union into two slices that partition its values.** `extract` keeps the
 * part that the pattern names and `exclude` keeps the rest. Each value that the whole codec
 * accepts passes exactly one slice, with the answer of the whole codec. Each value that the whole
 * codec refuses passes no slice. The same holds for each attribute that the whole codec reads.
 *
 * The laws run over a drawn union of objects, a drawn pattern, and drawn values. The draw covers a
 * plain union and a dissection, a key that may be absent, a field that holds a union of objects,
 * and the positions of a fixed list. fast-check shrinks the codec, the pattern and the values, so
 * a counterexample is small.
 */

import * as fc from 'fast-check'
import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import type { AnyCodec } from '../../codec'
import {
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    exclude,
    extract,
    fill,
    list,
    object,
    optional,
    string,
    undefinable,
    union,
} from '../../codec'
import { failed } from '../../result'
import type { Term } from '../../term'
import { structuralEquals } from '../../testing'

type Erased = {
    readonly def: Term
    readonly encode: (value: unknown) => unknown
    readonly decode: (attribute: AttributeValue) => unknown
}

const TAGS = ['A', 'B', 'C', 'D', 'E'] as const
const INNER = ['p', 'q', 'r'] as const

/** A union of objects at a field: the option of each tag, and whether the field may be absent. */
type Inner = {
    readonly assign: readonly number[]
    readonly optional: boolean
}

type Shape = {
    readonly a: 'none' | 'str' | 'opt' | 'undef' | 'lit' | 'fill'
    readonly b: 'none' | 'dec' | 'bool'
    readonly pet: Inner | undefined
    readonly route: readonly Inner[] | undefined
}

type Model = {
    readonly dissection: boolean
    readonly assign: readonly number[]
    readonly shapes: readonly Shape[]
}

/** One member of a pattern, as selectors that the model resolves. */
type Member = {
    readonly k: number | undefined
    readonly b: 'dec' | 'bool' | 'str' | undefined
    readonly a: boolean
    /** A mask over the literals of the key `a`: the key is required, and holds a literal of the mask. */
    readonly al: number | undefined
    readonly pet: number | undefined
    /** The pattern holds `pet` as a key that may be absent. */
    readonly po: boolean
    /** The pattern holds the key of a list as an object, or the key of a union of objects as a list. */
    readonly x: 'route' | 'pet' | undefined
    readonly route: readonly (number | undefined)[] | undefined
}

/** One value, as selectors that the model resolves. */
type Draw = {
    readonly o: number
    readonly t: number
    readonly s: string
    readonly d: number
    readonly p: number
    readonly r: readonly number[]
    readonly dmg: number
    readonly dk: number
}

const innerArb: fc.Arbitrary<Inner> = fc.record({
    assign: fc.array(fc.nat(2), { minLength: 3, maxLength: 3 }),
    optional: fc.boolean(),
})

const shapeArb: fc.Arbitrary<Shape> = fc.record({
    a: fc.constantFrom(
        'none',
        'str',
        'opt',
        'opt',
        'opt',
        'undef',
        'undef',
        'undef',
        'lit',
        'lit',
        'lit',
        'lit',
        'lit',
        'fill',
        'fill',
    ),
    b: fc.constantFrom('none', 'dec', 'bool'),
    pet: fc.option(innerArb, { nil: undefined, freq: 4 }),
    route: fc.option(fc.array(innerArb, { minLength: 1, maxLength: 2 }), {
        nil: undefined,
        freq: 4,
    }),
})

const modelArb: fc.Arbitrary<Model> = fc.record({
    dissection: fc.boolean(),
    assign: fc.array(fc.nat(2), { minLength: 5, maxLength: 5 }),
    shapes: fc.array(shapeArb, { minLength: 5, maxLength: 5 }),
})

/** A mask over six literals: the five of the model and one that no option holds. */
const maskArb = fc.oneof(
    fc.integer({ min: 1, max: 63 }),
    fc.constantFrom(31, 32, 63),
)

/** A mask over four literals: the three of an inner union and one that no option holds. */
const innerMaskArb = fc.integer({ min: 1, max: 15 })

/** The literals of the key `a` that a `lit` option holds, and the pool of a pattern: those two and one more. */
const LITS = ['x', 'y'] as const
const LIT_POOL = ['x', 'y', 'z'] as const

/** A member that names only tags and the base of a key. */
const flatArb: fc.Arbitrary<Member> = fc.record({
    k: fc.option(maskArb, { nil: undefined, freq: 5 }),
    b: fc.option(fc.constantFrom('dec', 'bool', 'str'), {
        nil: undefined,
        freq: 3,
    }),
    a: fc.constant(false),
    al: fc.constant(undefined),
    pet: fc.constant(undefined),
    po: fc.constant(false),
    x: fc.constant(undefined),
    route: fc.constant(undefined),
})

/** A member that names a key that may be absent, a field that holds a union, or a list position. */
const nestedArb: fc.Arbitrary<Member> = fc.record({
    k: fc.option(maskArb, { nil: undefined, freq: 3 }),
    b: fc.constant(undefined),
    a: fc.boolean(),
    al: fc.option(fc.integer({ min: 1, max: 7 }), { nil: undefined, freq: 3 }),
    pet: fc.option(innerMaskArb, { nil: undefined, freq: 4 }),
    po: fc.constant(false),
    x: fc.option(fc.constantFrom('route', 'pet'), { nil: undefined, freq: 6 }),
    route: fc.option(
        fc.array(fc.option(innerMaskArb, { nil: undefined, freq: 3 }), {
            minLength: 1,
            maxLength: 2,
        }),
        { nil: undefined, freq: 2 },
    ),
})

/**
 * A member that names a key that may be absent with a literal set, or a key `pet` that may be
 * absent. The option holds a key at the same place, so the pattern meets a slot that may be absent
 * and holds a literal set, or a union at a key that may be absent.
 */
const leafArb: fc.Arbitrary<Member> = fc.record({
    k: fc.option(maskArb, { nil: undefined, freq: 4 }),
    b: fc.constant(undefined),
    a: fc.constant(false),
    al: fc.option(fc.integer({ min: 1, max: 7 }), { nil: undefined, freq: 4 }),
    pet: fc.option(innerMaskArb, { nil: undefined, freq: 4 }),
    po: fc.constant(true),
    x: fc.constant(undefined),
    route: fc.constant(undefined),
})

const memberArb = fc.oneof(
    { weight: 2, arbitrary: flatArb },
    { weight: 5, arbitrary: nestedArb },
    { weight: 3, arbitrary: leafArb },
)

const drawArb: fc.Arbitrary<Draw> = fc.record({
    o: fc.nat(2),
    t: fc.nat(4),
    s: fc.string({ maxLength: 3 }),
    d: fc.nat(15),
    p: fc.nat(63),
    r: fc.array(fc.nat(63), { minLength: 2, maxLength: 2 }),
    dmg: fc.nat(19),
    dk: fc.nat(9),
})

const literalsOf = (mask: number, pool: readonly string[]): string[] =>
    pool.filter((_, at) => (mask >> at) % 2 === 1)

/** The groups of a pool that `assign` sends to each option, without the empty groups. */
const groupsOf = <T extends string>(
    pool: readonly T[],
    assign: readonly number[],
): T[][] =>
    [0, 1, 2]
        .map((o) => pool.filter((_, at) => assign[at] === o))
        .filter((group) => group.length > 0)

const innerCodec = (inner: Inner): AnyCodec => {
    const options = groupsOf(INNER, inner.assign).map((tags) =>
        object({ s: string(...tags), n: string }),
    )
    return union(options as never) as unknown as AnyCodec
}

type Spec = Record<string, unknown>

// declared through casts, because the spec and the positions come as drawn data
const objectOf = object as unknown as (spec: Spec) => AnyCodec
const listOf = list as unknown as (
    ...positions: readonly AnyCodec[]
) => AnyCodec

const specOf = (tags: readonly string[], shape: Shape): Spec => {
    const spec: Spec = { k: string(...tags) }
    if (shape.a === 'str') spec.a = string
    if (shape.a === 'opt') spec.a = optional(string)
    if (shape.a === 'undef') spec.a = undefinable(string)
    if (shape.a === 'lit') spec.a = optional(string(...LITS))
    if (shape.a === 'fill') spec.a = fill(string, 'F')
    if (shape.b === 'dec') spec.b = decimal
    if (shape.b === 'bool') spec.b = boolean
    if (shape.pet)
        spec.pet = shape.pet.optional
            ? optional(innerCodec(shape.pet) as never)
            : innerCodec(shape.pet)
    if (shape.route) spec.route = listOf(...shape.route.map(innerCodec))
    return spec
}

/**
 * The options of the model. A dissection answers to one tag for each option, so each tag is an
 * option. A plain union groups the tags, and the shape of a group is the shape of its first tag.
 */
const optionsOfModel = (model: Model) =>
    (model.dissection
        ? TAGS.filter((_, at) => at === 0 || model.assign[at] !== 2).map(
              (tag) => [tag],
          )
        : groupsOf(TAGS, model.assign)
    ).map((tags) => ({
        tags,
        shape: model.shapes[TAGS.indexOf(tags[0] as never)] as Shape,
    }))

const build = (model: Model): Erased => {
    const options = optionsOfModel(model).map(({ tags, shape }) =>
        objectOf(specOf(tags, shape)),
    )
    return (model.dissection
        ? discriminatedUnion('k', options as never)
        : union(options as never)) as unknown as Erased
}

/** The pattern of the members, or `undefined` where the union of the members is refused. */
const patternOf = (
    model: Model,
    members: readonly Member[],
): Erased | undefined => {
    const one = (m: Member) => {
        const spec: Spec = {}
        if (m.k !== undefined)
            spec.k = string(...literalsOf(m.k, [...TAGS, 'Z']))
        if (m.b !== undefined)
            spec.b = { dec: decimal, bool: boolean, str: string }[m.b]
        if (m.a) spec.a = string
        else if (m.al !== undefined)
            spec.a = string(...literalsOf(m.al, LIT_POOL))
        // a dissection holds its members whole: the pattern names no field that holds a union
        if (!model.dissection && m.pet !== undefined) {
            const inside = objectOf({
                s: string(...literalsOf(m.pet, [...INNER, 'z'])),
            })
            spec.pet = m.po ? optional(inside) : inside
        }
        if (!model.dissection && m.route !== undefined)
            spec.route = listOf(
                ...m.route.map((at) =>
                    objectOf(
                        at === undefined
                            ? {}
                            : { s: string(...literalsOf(at, [...INNER, 'z'])) },
                    ),
                ),
            )
        if (!model.dissection && m.x === 'route') spec.route = objectOf({})
        if (!model.dissection && m.x === 'pet') spec.pet = listOf(objectOf({}))
        return objectOf(spec) as unknown as Erased
    }
    try {
        return (members.length === 1
            ? one(members[0] as Member)
            : union(members.map(one) as never)) as unknown as Erased
    } catch (error) {
        if (error instanceof CodecError) return undefined
        throw error
    }
}

const pick = <T>(items: readonly T[], at: number): T =>
    items[at % items.length] as T

/** A key to damage: a key that a pattern can name, where the value holds one, and the tag otherwise. */
const damagedKey = (keys: readonly string[], at: number): string =>
    pick(keys.filter((key) => key !== 'k').concat(keys), at)

const innerValue = (inner: Inner, n: number, s: string) => {
    const group = pick(groupsOf(INNER, inner.assign), n)
    return { s: pick(group, n >> 2), n: s }
}

/** A value of the model, damaged in one of five ways for a part of the draws. */
const valueOf = (model: Model, draw: Draw): unknown => {
    const { tags, shape } = pick(optionsOfModel(model), draw.o)
    const value: Record<string, unknown> = { k: pick(tags, draw.t) }
    if (shape.a === 'str') value.a = draw.s
    if (shape.a === 'opt' && draw.d % 2 === 0) value.a = draw.s
    if (shape.a === 'undef') value.a = draw.d % 2 === 0 ? draw.s : undefined
    if (shape.a === 'lit' && draw.d % 2 === 0) value.a = pick(LITS, draw.d >> 1)
    if (shape.a === 'fill') value.a = draw.s
    if (shape.b === 'dec') value.b = draw.d >> 2 === 0 ? '1' : '2.5'
    if (shape.b === 'bool') value.b = (draw.d >> 3) % 2 === 1
    if (shape.pet && !(shape.pet.optional && (draw.d >> 1) % 2 === 1))
        value.pet = innerValue(shape.pet, draw.p, draw.s)
    if (shape.route)
        value.route = shape.route.map((inner, at) =>
            innerValue(inner, draw.r[at] as number, draw.s),
        )
    if (draw.dmg % 4 !== 0) return value
    const keys = Object.keys(value)
    switch (Math.floor(draw.dmg / 4)) {
        case 0:
            return { ...value, k: 'Z' }
        case 1:
            return { ...value, k: pick(TAGS, draw.dk) }
        case 2: {
            const { [pick(keys, draw.dk)]: _dropped, ...rest } = value
            return rest
        }
        case 3:
            return {
                ...value,
                [damagedKey(keys, draw.dk)]: draw.dk % 2 === 0 ? 1 : {},
            }
        default:
            return 'not an object'
    }
}

const ok = (result: unknown) => !failed(result)

const answered = (result: unknown): string =>
    failed(result) ? 'a refusal' : JSON.stringify(result)

/** The first break of the partition by the whole codec and the two slices, or `undefined`. */
const partition = (
    whole: unknown,
    kept: unknown,
    rest: unknown,
    expected: boolean | undefined,
    sound: boolean,
): string | undefined => {
    if (!ok(whole))
        return ok(kept) || ok(rest)
            ? `a slice accepts what the whole refuses: ${answered(kept)} ${answered(rest)}`
            : undefined
    if (ok(kept) === ok(rest))
        return `not a partition: kept ${answered(kept)}, rest ${answered(rest)}`
    if (ok(kept) && !sound)
        return 'the extraction accepts a value that the pattern does not hold'
    if (expected !== undefined && ok(kept) !== expected)
        return `the slice ${ok(kept) ? 'kept' : 'rest'} accepts a value that the model sends to the ${expected ? 'extraction' : 'exclusion'}`
    const answer = ok(kept) ? kept : rest
    return structuralEquals(answer, whole)
        ? undefined
        : `answer ${answered(answer)} differs from the whole ${answered(whole)}`
}

/** The option of the model that holds a value, and the option that holds a tag of an inner union. */
const groupOf = (
    pool: readonly string[],
    assign: readonly number[],
    tag: unknown,
) => groupsOf(pool, assign).find((group) => group.includes(tag as never)) ?? []

/**
 * Whether the extraction keeps a value under one member. The model states the rule and reads no
 * codec. An option and an option of an inner union stay whole: a literal set fits where each of its
 * tags lies in the pattern. A pattern that names a key may be absent splits the option at presence,
 * so the value decides. A dissection keeps a member whole, so a key that may be absent never fits.
 */
const memberKeeps = (
    model: Model,
    m: Member,
    v: Record<string, unknown>,
): boolean => {
    const { tags, shape } = optionsOfModel(model).find((o) =>
        o.tags.includes(v.k as never),
    ) as {
        tags: string[]
        shape: Shape
    }
    const fits = (
        group: readonly string[],
        mask: number,
        pool: readonly string[],
    ) => group.every((tag) => literalsOf(mask, pool).includes(tag))
    if (m.k !== undefined && !fits(tags, m.k, [...TAGS, 'Z'])) return false
    if (m.b !== undefined && shape.b !== m.b) return false
    if (m.a) {
        if (shape.a === 'none') return false
        if (
            model.dissection
                ? shape.a !== 'str' && shape.a !== 'fill'
                : typeof v.a !== 'string'
        )
            return false
    } else if (m.al !== undefined) {
        // a literal set that lies outside the pattern is no union of objects, so no part of the key
        // fits: the option fits whole or not. The key may be absent where the set lies inside
        const lits = literalsOf(m.al, LIT_POOL)
        if (shape.a !== 'lit' || !LITS.every((one) => lits.includes(one)))
            return false
        if (model.dissection || typeof v.a !== 'string') return false
    }
    if (model.dissection) return true
    // a key held as an object where the option holds a list, or as a list where it holds a union: no option fits
    if (m.x !== undefined) return false
    if (m.pet !== undefined && m.po) {
        // a key that may be absent against a key that may be absent: a slot that is a field marker
        // splits nowhere, so the option fits whole where each group lies inside the pattern
        if (shape.pet !== undefined) {
            const whole = groupsOf(INNER, shape.pet.assign).every((group) =>
                fits(group, m.pet as number, [...INNER, 'z']),
            )
            if (shape.pet.optional) {
                if (!whole) return false
            } else {
                const pet = v.pet as { s: string }
                if (
                    !fits(groupOf(INNER, shape.pet.assign, pet.s), m.pet, [
                        ...INNER,
                        'z',
                    ])
                )
                    return false
            }
        }
    } else if (m.pet !== undefined) {
        const pet = v.pet as { s: string } | undefined
        if (shape.pet === undefined || pet === undefined) return false
        if (
            !fits(groupOf(INNER, shape.pet.assign, pet.s), m.pet, [
                ...INNER,
                'z',
            ])
        )
            return false
    }
    if (m.route !== undefined) {
        const route = v.route as { s: string }[] | undefined
        if (
            shape.route === undefined ||
            route === undefined ||
            shape.route.length !== m.route.length
        )
            return false
        for (const [at, mask] of m.route.entries()) {
            const inner = shape.route[at] as Inner
            const one = route[at] as { s: string }
            if (
                mask !== undefined &&
                !fits(groupOf(INNER, inner.assign, one.s), mask, [
                    ...INNER,
                    'z',
                ])
            )
                return false
        }
    }
    return true
}

/**
 * What the model knows of the extraction. One member keeps an option whole by the rule above. A
 * union pattern pools the literals of members that differ in one key, so the host keeps an option
 * that no single member keeps whole: the model states nothing for a union pattern.
 */
const keeps = (
    model: Model,
    members: readonly Member[],
    value: unknown,
): boolean | undefined =>
    members.length > 1
        ? undefined
        : typeof value === 'object' &&
          value !== null &&
          memberKeeps(
              model,
              members[0] as Member,
              value as Record<string, unknown>,
          )

/** Whether a value lies inside a member, read by the value and not by the option. */
const holds = (
    model: Model,
    m: Member,
    v: Record<string, unknown>,
): boolean => {
    const lies = (tag: unknown, mask: number, pool: readonly string[]) =>
        literalsOf(mask, pool).includes(tag as string)
    if (m.k !== undefined && !lies(v.k, m.k, [...TAGS, 'Z'])) return false
    if (m.b !== undefined) {
        const b = v.b
        if (m.b === 'bool' ? typeof b !== 'boolean' : typeof b !== 'string')
            return false
        if (m.b === 'dec' && !/^-?\d+(\.\d+)?$/.test(b as string)) return false
    }
    if (m.a) {
        if (typeof v.a !== 'string') return false
    } else if (m.al !== undefined && !lies(v.a, m.al, LIT_POOL)) return false
    // a dissection pattern names no field that holds a union
    if (model.dissection) return true
    if (m.x !== undefined) return false
    if (m.pet !== undefined) {
        const pet = v.pet as { s: string } | undefined
        if (pet === undefined ? !m.po : !lies(pet.s, m.pet, [...INNER, 'z']))
            return false
    }
    if (m.route !== undefined) {
        const route = v.route as { s: string }[] | undefined
        if (route === undefined || route.length !== m.route.length) return false
        for (const [at, mask] of m.route.entries())
            if (
                mask !== undefined &&
                !lies((route[at] as { s: string }).s, mask, [...INNER, 'z'])
            )
                return false
    }
    return true
}

/** Whether the pattern holds a value: the value lies inside a member. Each kept value does. */
const matches = (
    model: Model,
    members: readonly Member[],
    value: unknown,
): boolean =>
    typeof value === 'object' &&
    value !== null &&
    members.some((m) => holds(model, m, value as Record<string, unknown>))

const optionsOf = (codec: Erased): readonly Term[] =>
    codec.def.kind === 'union' ? codec.def.options : []

/** The attribute of a written row, damaged in one of three ways. */
const damaged = (row: unknown, draw: Draw): unknown => {
    const map = (row as { M?: Record<string, unknown> }).M
    if (map === undefined || draw.dmg % 4 !== 0) return row
    const keys = Object.keys(map)
    switch (Math.floor(draw.dmg / 4) % 3) {
        case 0:
            return { M: { ...map, k: { S: 'Z' } } }
        case 1: {
            const { [pick(keys, draw.dk)]: _dropped, ...rest } = map
            return { M: rest }
        }
        default:
            return {
                M: {
                    ...map,
                    [damagedKey(keys, draw.dk)]:
                        draw.dk % 2 === 0 ? { BOOL: true } : { M: {} },
                },
            }
    }
}

describe('extract and exclude partition the values of a union and keep its answers', () => {
    it('writes each value of the union through exactly one slice, reads each attribute through exactly one slice, and keeps each option whole under a flat pattern', () => {
        // what the run saw, so a run that tests nothing fails
        const seen = {
            draws: 0,
            discarded: 0,
            bothNonEmpty: 0,
            split: 0,
            flat: 0,
            values: 0,
            inKept: 0,
            inRest: 0,
            refused: 0,
            attributes: 0,
            readByKept: 0,
            readByRest: 0,
            oracle: 0,
            oracleKept: 0,
            presenceLeaf: 0,
            markerLeaf: 0,
            cross: 0,
            presenceSplit: 0,
            filled: 0,
        }
        fc.assert(
            fc.property(
                modelArb,
                fc.array(memberArb, { minLength: 1, maxLength: 2 }),
                fc.array(drawArb, { minLength: 1, maxLength: 8 }),
                (model, members, draws) => {
                    const whole = build(model)
                    const pattern = patternOf(model, members)
                    if (pattern === undefined) {
                        seen.discarded++
                        return
                    }
                    seen.draws++
                    const only = members.length === 1 ? members[0] : undefined
                    if (only !== undefined && !model.dissection) {
                        const options = optionsOfModel(model)
                        const lits = literalsOf(only.al ?? 0, LIT_POOL)
                        // an option whose literal set lies outside the pattern: the leaf of a slot
                        // that may be absent and holds no union of objects
                        if (
                            !only.a &&
                            only.al !== undefined &&
                            options.some(
                                (o) =>
                                    o.shape.a === 'lit' &&
                                    !LITS.every((one) => lits.includes(one)),
                            )
                        )
                            seen.presenceLeaf++
                        // a key that may be absent in the option, against a pattern that requires the key
                        if (
                            only.pet !== undefined &&
                            !only.po &&
                            options.some((o) => o.shape.pet?.optional)
                        )
                            seen.presenceSplit++
                        // a key held as another form than the option holds it
                        if (only.x !== undefined) seen.cross++
                        // a `fill` key against a pattern that names the key
                        if (
                            (only.a || only.al !== undefined) &&
                            options.some((o) => o.shape.a === 'fill')
                        )
                            seen.filled++
                        // an option whose union at a key that may be absent has a group outside the pattern
                        if (
                            only.pet !== undefined &&
                            only.po &&
                            options.some(
                                (o) =>
                                    o.shape.pet?.optional &&
                                    !groupsOf(INNER, o.shape.pet.assign).every(
                                        (group) =>
                                            group.every((tag) =>
                                                literalsOf(only.pet as number, [
                                                    ...INNER,
                                                    'z',
                                                ]).includes(tag),
                                            ),
                                    ),
                            )
                        )
                            seen.markerLeaf++
                    }
                    const kept = extract(
                        whole as never,
                        pattern as never,
                    ) as unknown as Erased
                    const rest = exclude(
                        whole as never,
                        pattern as never,
                    ) as unknown as Erased
                    const problems: string[] = []
                    const nonEmpty = (c: Erased) => c.def.kind !== 'never'
                    if (nonEmpty(kept) && nonEmpty(rest)) seen.bothNonEmpty++
                    for (const draw of draws) {
                        const value = valueOf(model, draw)
                        const written = whole.encode(value)
                        const [x, y] = [kept.encode(value), rest.encode(value)]
                        const broke = partition(
                            written,
                            x,
                            y,
                            ok(written)
                                ? keeps(model, members, value)
                                : undefined,
                            matches(model, members, value),
                        )
                        if (broke)
                            problems.push(
                                `encode ${JSON.stringify(value)}: ${broke}`,
                            )
                        seen.values++
                        if (!ok(written)) {
                            seen.refused++
                            continue
                        }
                        if (members.length === 1) {
                            seen.oracle++
                            if (ok(x)) seen.oracleKept++
                        }
                        if (ok(x)) seen.inKept++
                        if (ok(y)) seen.inRest++
                        for (const attribute of [
                            written,
                            damaged(written, draw),
                        ]) {
                            const read = whole.decode(
                                attribute as AttributeValue,
                            )
                            const [u, v] = [
                                kept.decode(attribute as AttributeValue),
                                rest.decode(attribute as AttributeValue),
                            ]
                            const off = partition(
                                read,
                                u,
                                v,
                                ok(read)
                                    ? keeps(model, members, read)
                                    : undefined,
                                matches(model, members, read),
                            )
                            if (off)
                                problems.push(
                                    `decode ${JSON.stringify(attribute)}: ${off}`,
                                )
                            seen.attributes++
                            if (ok(u)) seen.readByKept++
                            if (ok(v)) seen.readByRest++
                        }
                    }
                    // the options of a slice are the options of the union, or new parts of one
                    const originals = optionsOf(whole)
                    const parts = [...optionsOf(kept), ...optionsOf(rest)]
                    const whollyKept = originals.every(
                        (one) =>
                            optionsOf(kept).includes(one) !==
                            optionsOf(rest).includes(one),
                    )
                    if (parts.some((one) => !originals.includes(one)))
                        seen.split++
                    // a pattern that names only the tags and the base of a key splits no option
                    const flat = members.every(
                        (m) =>
                            !m.a &&
                            m.al === undefined &&
                            m.x === undefined &&
                            m.pet === undefined &&
                            m.route === undefined,
                    )
                    if (flat) {
                        seen.flat++
                        if (
                            !whollyKept ||
                            parts.some((one) => !originals.includes(one))
                        )
                            problems.push('a flat pattern splits an option')
                    }
                    expect(problems).toEqual([])
                },
            ),
            { seed: 20261129, numRuns: 1200 },
        )
        // each floor is about 60% of the count that the seed gives
        expect(seen.draws).toBeGreaterThanOrEqual(720)
        expect(seen.bothNonEmpty).toBeGreaterThanOrEqual(140)
        expect(seen.split).toBeGreaterThanOrEqual(63)
        expect(seen.flat).toBeGreaterThanOrEqual(89)
        expect(seen.refused).toBeGreaterThanOrEqual(700)
        expect(seen.inKept).toBeGreaterThanOrEqual(450)
        expect(seen.inRest).toBeGreaterThanOrEqual(1940)
        expect(seen.readByKept).toBeGreaterThanOrEqual(890)
        expect(seen.readByRest).toBeGreaterThanOrEqual(3800)
        expect(seen.oracle).toBeGreaterThanOrEqual(1200)
        expect(seen.oracleKept).toBeGreaterThanOrEqual(155)
        expect(seen.presenceLeaf).toBeGreaterThanOrEqual(27)
        expect(seen.markerLeaf).toBeGreaterThanOrEqual(22)
        expect(seen.cross).toBeGreaterThanOrEqual(74)
        expect(seen.filled).toBeGreaterThanOrEqual(34)
        expect(seen.presenceSplit).toBeGreaterThanOrEqual(52)
    })
})
