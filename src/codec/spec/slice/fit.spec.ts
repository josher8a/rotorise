/**
 * The fit of a codec at a pattern is a preorder that agrees with the run time: a union pattern reads member by member, the walk stops at a cycle, and a summand may fit in part.
 *
 * The fit of a codec at a pattern is the order of the run time, rule for rule.
 *
 * The run time decides with `below` on the terms. The type decides with the same rules on the same
 * terms, so a result type holds every option that the run time keeps. Each test below is a pair
 * that a fit by decoded type reads wrongly: the slot differs in presence, in adapter or in layout,
 * and the decoded types lie inside each other. Each test assigns a value that the run time keeps to
 * the decoded type, and decodes it.
 *
 *
 * A union pattern reads member by member, and a union of one pattern is that pattern.
 *
 * The spelling of a pattern must not change the options that a slice gives. The type of a slice
 * states one option for each part, so a run time that gives more options than the type states
 * disagrees with its own type. The pets below stand in for any union of objects at two fields.
 *
 *
 * The fit walk stops at a cycle, and the stop is a fit.
 *
 * A recursive entry reaches itself through a `ref`. The order is the greatest fixed point of its
 * rules, so a pair that the walk entered again is below. A walk that decides `'u'` at the cut keeps
 * the entry in the exclusion, and a walk with no stop does not end. Each test below excludes the
 * entry by itself, so the result type holds the other member alone.
 *
 *
 * A summand that fits a member of a union pattern only in part.
 *
 * The slice of an option goes into the field that holds a union and keeps the members that fit, in
 * place. A summand of that field can fit a member of the pattern in part: some of its values fit and
 * the others do not. The run time then splits the option and keeps the parts that fit. The type
 * must say the same, or the decoded type of the extraction excludes values that the run time keeps.
 *
 * Each case lists, for every class of value in a pool, whether the run time keeps the class and
 * whether the decoded type admits it. The two tables are one table, so a type that drops a kept
 * class, or a run time that keeps a class that the type drops, fails here.
 *
 *
 * The order of the slice, `fits`, is a preorder: each term fits a structural copy of itself, and where `a`
 * fits `b` and `b` fits `c`, then `a` fits `c`. The pool is each subterm of the codecs that the generator of
 * `core/boundary.spec.ts` draws. A copy is a new object, so the identity test of `below` gives no answer.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import type { AttributeValue } from '../../attribute'
import type { AnyCodec, Decoded, UnionCodec } from '../../codec'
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
    legacy,
    list,
    never,
    nullable,
    nullValue,
    number,
    object,
    opaque,
    optional,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    undefinable,
    union,
} from '../../codec'
import { termOf } from '../../denote'
import { failed } from '../../result'
import { below, type FitsCodec, fits } from '../../separation'
import type { Rng } from '../../term'
import { childrenOf, type Term } from '../../term'
import { rngFrom } from '../../testing'

const dog = object({ kind: string('dog') })

const dogStored = { M: { kind: { S: 'dog' } } }

const species = (kind: string) => object({ kind: string(kind) })

const color = (name: string) => object({ name: string(name) })

const Dog = species('DOG')

const Cat = species('CAT')

const Bird = species('BIRD')

const Black = color('BLACK')

const White = color('WHITE')

const Pets = object({
    species: union([Dog, Cat, Bird]),
    color: union([Black, White]),
})

const only = (kind: AnyCodec, shade: AnyCodec) =>
    object({ species: kind, color: shade })

const optionsOf = (codec: AnyCodec): number =>
    codec.def.kind === 'union' ? codec.def.options.length : 1

const rows = ['DOG', 'CAT', 'BIRD'].flatMap((kind) =>
    ['BLACK', 'WHITE'].map((name) => ({
        species: { kind },
        color: { name },
    })),
)

const admitted = (codec: AnyCodec): boolean[] =>
    rows.map(
        (row) => !failed((codec as never as AnyCodec).encode(row as never)),
    )

const stray = object({ kind: string('stray') })

const strayStored = { M: { kind: { S: 'stray' } } }

const owner = union([
    object({ type: string('PERSON'), name: string }),
    object({ type: string('SHELTER'), id: string }),
])

const pets = union([
    object({ category: string('DOG'), owner }),
    object({ category: string('CAT'), owner }),
])

const order = union([
    object({ kind: string('ADOPT'), pet: pets }),
    object({ kind: string('RETURN'), pet: pets, note: string }),
])

type Kind = 'ADOPT' | 'RETURN'

type Category = 'DOG' | 'CAT'

type Owner = 'PERSON' | 'SHELTER'

type OwnerOf<O extends Owner> = O extends 'PERSON'
    ? { readonly type: 'PERSON'; readonly name: string }
    : { readonly type: 'SHELTER'; readonly id: string }

type Value<
    K extends Kind,
    C extends Category,
    O extends Owner,
> = K extends 'RETURN'
    ? {
          readonly kind: K
          readonly pet: { readonly category: C; readonly owner: OwnerOf<O> }
          readonly note: string
      }
    : {
          readonly kind: K
          readonly pet: { readonly category: C; readonly owner: OwnerOf<O> }
      }

type Classes = {
    readonly ADOPT_DOG_PERSON: Value<'ADOPT', 'DOG', 'PERSON'>
    readonly ADOPT_DOG_SHELTER: Value<'ADOPT', 'DOG', 'SHELTER'>
    readonly ADOPT_CAT_PERSON: Value<'ADOPT', 'CAT', 'PERSON'>
    readonly ADOPT_CAT_SHELTER: Value<'ADOPT', 'CAT', 'SHELTER'>
    readonly RETURN_DOG_PERSON: Value<'RETURN', 'DOG', 'PERSON'>
    readonly RETURN_DOG_SHELTER: Value<'RETURN', 'DOG', 'SHELTER'>
    readonly RETURN_CAT_PERSON: Value<'RETURN', 'CAT', 'PERSON'>
    readonly RETURN_CAT_SHELTER: Value<'RETURN', 'CAT', 'SHELTER'>
}

/** Whether the decoded type of a slice admits a value of each class. */
type AdmittedBy<S, C> = {
    readonly [K in keyof C]: [C[K]] extends [S] ? true : false
}

const ownerRow = (type: Owner): AttributeValue => ({
    M: {
        type: { S: type },
        ...(type === 'PERSON'
            ? { name: { S: 'ann' } }
            : { id: { S: 'shelter-1' } }),
    },
})

const rowOf = (
    kind: Kind,
    category: Category,
    type: Owner,
): AttributeValue => ({
    M: {
        kind: { S: kind },
        pet: { M: { category: { S: category }, owner: ownerRow(type) } },
        ...(kind === 'RETURN' ? { note: { S: 'scratched' } } : {}),
    },
})

const classes: Record<string, AttributeValue> = Object.fromEntries(
    (['ADOPT', 'RETURN'] as const).flatMap((kind) =>
        (['DOG', 'CAT'] as const).flatMap((category) =>
            (['PERSON', 'SHELTER'] as const).map((type) => [
                `${kind}_${category}_${type}`,
                rowOf(kind, category, type),
            ]),
        ),
    ),
)

/** Whether the run time keeps a value of each class. */
const keptBy = (slice: { readonly decode: (a: AttributeValue) => unknown }) =>
    Object.fromEntries(
        Object.entries(classes).map(([name, row]) => [
            name,
            !failed(slice.decode(row)),
        ]),
    )

const none = {
    ADOPT_DOG_PERSON: false,
    ADOPT_DOG_SHELTER: false,
    ADOPT_CAT_PERSON: false,
    ADOPT_CAT_SHELTER: false,
    RETURN_DOG_PERSON: false,
    RETURN_DOG_SHELTER: false,
    RETURN_CAT_PERSON: false,
    RETURN_CAT_SHELTER: false,
} as const

const all = {
    ADOPT_DOG_PERSON: true,
    ADOPT_DOG_SHELTER: true,
    ADOPT_CAT_PERSON: true,
    ADOPT_CAT_SHELTER: true,
    RETURN_DOG_PERSON: true,
    RETURN_DOG_SHELTER: true,
    RETURN_CAT_PERSON: true,
    RETURN_CAT_SHELTER: true,
} as const

const A = object({ kind: string('A'), a: string })

const B = object({ kind: string('B'), b: number })

const as_ = (codec: AnyCodec): typeof string => codec as never

const { Tree } = scope({
    Tree: object({ name: string, kids: optional(array(ref('Tree'))) }),
})

const named: readonly (readonly [string, AnyCodec])[] = [
    ['string', string],
    ['number', number],
    ['decimal', decimal],
    ['boolean', boolean],
    ['binary', binary],
    ['null', nullValue],
    ['literal', string('A', 'B')],
    ['flags', boolean(true, false)],
    ['numbers', number(1, 2)],
    ['list', array(string)],
    ['set', set(string)],
    ['setOfBinary', set(binary)],
    ['tuple', list(string, number)],
    ['tail', list(string, spread(number), boolean)],
    [
        'object',
        object({ a: string, b: optional(number), c: fill(string, 'z') }),
    ],
    ['open', object({ a: string }, [string, optional(number)])],
    ['marks', object({ a: undefinable(string), b: optional(boolean) })],
    ['empty', object({})],
    ['nested', object({ inner: object({ list: array(string('A', 'B')) }) })],
    ['nullable', nullable(string)],
    ['opaque', opaque],
    ['lossy', opaque('lossy')],
    ['refuse', opaque('refuse')],
    ['refined', refine(string, (s): s is string => s.length > 1)],
    [
        'held',
        held(string, string, {
            encode: (s: string) => s.toUpperCase(),
            decode: (s: string) => s.toLowerCase(),
        }),
    ],
    [
        'legacy',
        legacy({
            current: string,
            older: held(number, {
                encode: () => 0,
                decode: (attribute: unknown) => String(attribute),
            }),
        }),
    ],
    ['union', union([string, number])],
    ['objects', union([A, B])],
    ['tagged', discriminatedUnion('kind', [A, B])],
    ['multi', discriminatedUnion(['kind'], [A, B])],
    ['never', never as never],
    ['arrayOfNever', array(never as never)],
    ['unionOfNever', union([never as never, string])],
    ['tree', Tree],
]

const leaves: readonly (readonly [string, AnyCodec])[] = [
    ['string', string],
    ['number', number],
    ['boolean', boolean],
    ['binary', binary],
    ['literal', string('A', 'B')],
    ['null', nullValue],
]

const grow = (rng: Rng, depth: number): readonly [string, AnyCodec] => {
    const at = <T>(xs: readonly T[]): T =>
        xs[Math.floor(rng() * xs.length)] as T
    if (depth === 0) return at(leaves)
    const [n1, c1] = grow(rng, depth - 1)
    const [n2, c2] = grow(rng, depth - 1)
    const built: readonly (() => readonly [string, AnyCodec])[] = [
        () => [`array(${n1})`, array(as_(c1))],
        () => [`list(${n1},${n2})`, list(as_(c1), as_(c2))],
        () => [`list(${n1},spread(${n2}))`, list(as_(c1), spread(as_(c2)))],
        () => [`object(a:${n1},b:${n2})`, object({ a: as_(c1), b: as_(c2) })],
        () => [`nullable(${n1})`, nullable(as_(c1))],
        () => [`union(${n1},${n2})`, union([as_(c1), as_(c2)])],
        () => [`refine(${n1})`, refine(as_(c1), (_v): _v is never => true)],
    ]
    // a constructor refuses a combination at construction, and the draw keeps the first part
    try {
        return at(built)()
    } catch (error) {
        if (error instanceof CodecError) return [n1, c1]
        throw error
    }
}

const kindsOf = (
    term: unknown,
    out = new Set<string>(),
    seen = new Set<unknown>(),
): Set<string> => {
    if (typeof term !== 'object' || term === null || seen.has(term)) return out
    seen.add(term)
    if ('kind' in term && typeof term.kind === 'string') out.add(term.kind)
    for (const part of Object.values(term)) kindsOf(part, out, seen)
    return out
}

const rng = rngFrom(20261201)

const pool: readonly (readonly [string, AnyCodec])[] = [
    ...named,
    ...Array.from({ length: 80 }, () => grow(rng, 3)).map(
        ([n, c]) => [`drawn ${n}`, c] as const,
    ),
]

const copyOf = (t: unknown, seen = new Map<object, unknown>()): unknown => {
    if (typeof t !== 'object' || t === null) return t
    if (Object.getPrototypeOf(t) !== Object.prototype && !Array.isArray(t))
        return t
    if ((t as Term).kind === 'ref') return t
    const known = seen.get(t)
    if (known) return known
    const out: Record<string, unknown> = Array.isArray(t)
        ? ([] as unknown as Record<string, unknown>)
        : {}
    seen.set(t, out)
    for (const [k, v] of Object.entries(t)) out[k] = copyOf(v, seen)
    return out
}

const subterms = (root: Term, out: Set<Term>): void => {
    if (out.has(root)) return
    out.add(root)
    if (root.kind === 'ref') return
    for (const one of childrenOf(root, 'all')) subterms(one, out)
}

const terms: Term[] = (() => {
    const all = new Set<Term>()
    for (const [, c] of pool) subterms(termOf(c), all)
    return [...all]
})()

const run = (
    f: (a: Term, b: Term) => boolean,
    a: Term,
    b: Term,
): boolean | string => {
    try {
        return f(a, b)
    } catch (error) {
        return `THROW ${error instanceof Error ? error.message.slice(0, 80) : String(error)}`
    }
}

const relations: readonly (readonly [string, (a: Term, b: Term) => boolean])[] =
    [
        ['fits', fits],
        ['below(value)', (a, b) => below(a, b, 'value')],
    ]

const hasRefine = (t: Term): boolean => kindsOf(t).has('refine')

const plain: Term[] = terms.filter((t) => !hasRefine(t))

describe('the fit reads the order of the run time at each slot of an object', () => {
    it('keeps in the exclusion the absent part of an optional slot that meets an undefinable slot', () => {
        const cat = object({ kind: string('cat'), nickname: optional(string) })
        const rest = exclude(
            union([dog, cat]),
            object({ nickname: undefinable(string) }),
        )
        expectTypeOf<Decoded<typeof dog>>().toMatchTypeOf<
            Decoded<typeof rest>
        >()
        expectTypeOf<{ readonly kind: 'cat' }>().toMatchTypeOf<
            Decoded<typeof rest>
        >()
        expect(rest.decode(dogStored)).toEqual({ kind: 'dog' })
        expect(rest.decode({ M: { kind: { S: 'cat' } } })).toEqual({
            kind: 'cat',
        })
        expect(
            failed(
                rest.decode({
                    M: { kind: { S: 'cat' }, nickname: { S: 'tom' } },
                }),
            ),
        ).toBe(true)
    })

    it('keeps in the exclusion a member whose slot meets a held pattern slot', () => {
        const named = object({ kind: string('dog'), name: string })
        const cat = object({ kind: string('cat') })
        const rest = exclude(
            union([named, cat]),
            object({ name: opaque('lossy') }),
        )
        expectTypeOf<Decoded<typeof named>>().toMatchTypeOf<
            Decoded<typeof rest>
        >()
        expectTypeOf<Decoded<typeof cat>>().toMatchTypeOf<
            Decoded<typeof rest>
        >()
        expect(
            rest.decode({ M: { kind: { S: 'dog' }, name: { S: 'rex' } } }),
        ).toEqual({ kind: 'dog', name: 'rex' })
    })

    it('keeps in the exclusion a member whose slot reads an older encoding', () => {
        const aged = object({
            kind: string('cat'),
            name: legacy({ current: string, older: decimal }),
        })
        const rest = exclude(union([aged, dog]), object({ name: string }))
        expectTypeOf<Decoded<typeof aged>>().toMatchTypeOf<
            Decoded<typeof rest>
        >()
        expectTypeOf<Decoded<typeof dog>>().toMatchTypeOf<
            Decoded<typeof rest>
        >()
        expect(
            rest.decode({ M: { kind: { S: 'cat' }, name: { S: 'tom' } } }),
        ).toEqual({ kind: 'cat', name: 'tom' })
    })
})

describe('the fit reads the layout of a list as the run time does', () => {
    it('drops from the exclusion a member whose list has no spread against a pattern with a prefix and a spread', () => {
        const owner = object({ kind: string('owner'), petIds: list(string) })
        const pattern = object({ petIds: list(string, spread(string)) })
        const rest = exclude(union([owner, dog]), pattern)
        const kept = extract(union([owner, dog]), pattern)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof dog>
        >()
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof owner>
        >()
        const stored = {
            M: { kind: { S: 'owner' }, petIds: { L: [{ S: 'p1' }] } },
        }
        expect(failed(rest.decode(stored))).toBe(true)
        expect(kept.decode(stored)).toEqual({ kind: 'owner', petIds: ['p1'] })
    })
})

describe('a list fits a pattern where each length that the option writes fits the pattern', () => {
    const a = string('a')
    const other = object({ l: string })

    it('extracts a list of fixed positions by a prefix and a spread that hold each position', () => {
        const option = object({ l: list(a, a) })
        const pattern = object({ l: list(a, spread(string)) })
        const kept = extract(union([option, other]), pattern)
        const rest = exclude(union([option, other]), pattern)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof option>
        >()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof other>
        >()
        const stored = { M: { l: { L: [{ S: 'a' }, { S: 'a' }] } } }
        expect(kept.decode(stored)).toEqual({ l: ['a', 'a'] })
        expect(failed(rest.decode(stored))).toBe(true)
    })

    it('extracts a list with a suffix by a prefix that each length holds', () => {
        const option = object({ l: list(spread(a), a) })
        const pattern = object({ l: list(a, spread(a)) })
        const kept = extract(union([option, other]), pattern)
        const rest = exclude(union([option, other]), pattern)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof option>
        >()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof other>
        >()
        const stored = { M: { l: { L: [{ S: 'a' }] } } }
        expect(kept.decode(stored)).toEqual({ l: ['a'] })
        expect(failed(rest.decode(stored))).toBe(true)
    })

    it('keeps in the exclusion a list that is shorter than the fixed positions of the pattern', () => {
        const option = object({ l: list(string) })
        const rest = exclude(
            union([option, other]),
            object({ l: list(string, string, spread(string)) }),
        )
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof option> | Decoded<typeof other>
        >()
        expect(rest.decode({ M: { l: { L: [{ S: 'x' }] } } })).toEqual({
            l: ['x'],
        })
    })

    it('keeps in the exclusion a list with a spread against a pattern of one length', () => {
        const option = object({ l: list(string, spread(string)) })
        const rest = exclude(
            union([option, other]),
            object({ l: list(string) }),
        )
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof option> | Decoded<typeof other>
        >()
        expect(
            rest.decode({ M: { l: { L: [{ S: 'x' }, { S: 'y' }] } } }),
        ).toEqual({ l: ['x', 'y'] })
    })

    it('keeps in the exclusion a list whose row with no spread element breaks the prefix of the pattern', () => {
        const option = object({ l: list(spread(a), string) })
        const rest = exclude(
            union([option, other]),
            object({ l: list(a, spread(string)) }),
        )
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof option> | Decoded<typeof other>
        >()
        expect(rest.decode({ M: { l: { L: [{ S: 'b' }] } } })).toEqual({
            l: ['b'],
        })
    })

    it('keeps in the exclusion a list that breaks the pattern only at a length past the excess', () => {
        const option = object({ l: list(spread(string), a, a) })
        const rest = exclude(
            union([option, other]),
            object({ l: list(string, a, spread(a)) }),
        )
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof option> | Decoded<typeof other>
        >()
        expect(
            rest.decode({
                M: {
                    l: { L: [{ S: 'x' }, { S: 'y' }, { S: 'a' }, { S: 'a' }] },
                },
            }),
        ).toEqual({ l: ['x', 'y', 'a', 'a'] })
    })
})

describe('the fit reads the literals of a union as the run time does', () => {
    it('keeps in the extraction the member whose decimal union lies inside the decimal literal set', () => {
        const priced = object({
            price: union([decimal('1'), decimal('2')]),
        })
        const free = object({ price: string('free') })
        const kept = extract(
            union([priced, free]),
            object({ price: decimal('1', '2') }),
        )
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof priced>
        >()
        expect(kept.decode({ M: { price: { N: '1' } } })).toEqual({
            price: '1',
        })
        expect(failed(kept.decode({ M: { price: { S: 'free' } } }))).toBe(true)
    })
})

describe('exclude of a union of one pattern gives the options that exclude of the pattern gives', () => {
    const pattern = only(Dog, Black)

    it('gives the same option count', () => {
        expect(optionsOf(exclude(Pets, union([pattern])))).toBe(
            optionsOf(exclude(Pets, pattern)),
        )
        expect(optionsOf(extract(Pets, union([pattern])))).toBe(
            optionsOf(extract(Pets, pattern)),
        )
    })

    it('admits the same rows', () => {
        expect(admitted(exclude(Pets, union([pattern])))).toEqual(
            admitted(exclude(Pets, pattern)),
        )
        expect(admitted(exclude(Pets, pattern))).toEqual([
            false,
            true,
            true,
            true,
            true,
            true,
        ])
    })
})

describe('exclude of a union of patterns gives the options that excluding each pattern in turn gives', () => {
    const patterns = [only(Dog, Black), only(Cat, White)]
    const turn = patterns.reduce<AnyCodec>(
        (rest, one) => exclude(rest, one) as AnyCodec,
        Pets,
    )

    it('gives the same option count and the same rows', () => {
        const whole = exclude(Pets, union(patterns as never))
        expect(optionsOf(whole)).toBe(optionsOf(turn))
        expect(admitted(whole)).toEqual(admitted(turn))
    })

    it('keeps the rows that no pattern fits, and extract keeps the rest', () => {
        const kept = extract(Pets, union(patterns as never))
        const left = exclude(Pets, union(patterns as never))
        expect(
            admitted(kept).map((one, at) => one !== admitted(left)[at]),
        ).toEqual(rows.map(() => true))
    })
})

/**
 * The type of a slice states the options that the run time gives. The pets have three fields, and
 * each pattern splits some of them. A union of one pattern is the pattern, a fold excludes one
 * pattern after the other, and a member that is no object holds no part of an object.
 */
describe('the type of a slice states the options that the run time gives', () => {
    type Arity<C> =
        // biome-ignore lint/suspicious/noExplicitAny: the type arguments of the union are not read
        C extends UnionCodec<any, infer O extends readonly unknown[], any>
            ? O['length']
            : never
    const kind = <const K extends string>(value: K) =>
        object({ kind: string(value) })
    const shade = <const K extends string>(value: K) =>
        object({ name: string(value) })
    const size = <const K extends string>(value: K) =>
        object({ size: string(value) })
    const Stock = object({
        species: union([kind('DOG'), kind('CAT'), kind('BIRD')]),
        color: union([shade('BLACK'), shade('WHITE')]),
        size: union([size('SMALL'), size('LARGE')]),
    })
    const dogs = object({ species: kind('DOG') })
    const whiteSmall = object({ color: shade('WHITE'), size: size('SMALL') })
    const catsLarge = object({ species: kind('CAT'), size: size('LARGE') })

    it('gives one option for a union of one pattern and for the pattern', () => {
        const wrapped = exclude(Stock, union([dogs]))
        const plain = exclude(Stock, dogs)
        expectTypeOf<Arity<typeof wrapped>>().toEqualTypeOf<1>()
        expectTypeOf<Arity<typeof plain>>().toEqualTypeOf<1>()
        expect([optionsOf(wrapped), optionsOf(plain)]).toEqual([1, 1])
    })

    it('gives two options for the exclusion and the extraction of two patterns', () => {
        const left = exclude(Stock, union([dogs, whiteSmall]))
        const kept = extract(Stock, union([dogs, whiteSmall]))
        expectTypeOf<Arity<typeof left>>().toEqualTypeOf<2>()
        expectTypeOf<Arity<typeof kept>>().toEqualTypeOf<2>()
        expect([optionsOf(left), optionsOf(kept)]).toEqual([2, 2])
    })

    it('gives the options of excluding each pattern in turn', () => {
        const turn = exclude(exclude(Stock, dogs), whiteSmall)
        expectTypeOf<Arity<typeof turn>>().toEqualTypeOf<2>()
        expect(optionsOf(turn)).toBe(2)
    })

    /**
     * TypeScript 6 states 2 options for the fold of three patterns where TypeScript 7 and the run time
     * give 3, so the type of these two is asserted at the run time only.
     */
    it('gives three options for the fold of three patterns', () => {
        const three = exclude(Stock, union([dogs, whiteSmall, catsLarge]))
        const turn = exclude(exclude(Stock, dogs), whiteSmall)
        const last = exclude(turn, catsLarge)
        expect([optionsOf(three), optionsOf(last)]).toEqual([3, 3])
    })

    it('reads a member that is no object as a part that no object fits', () => {
        const mixed = exclude(Stock, union([dogs, string]))
        const kept = extract(Stock, union([dogs, string]))
        expectTypeOf<Arity<typeof mixed>>().toEqualTypeOf<1>()
        expectTypeOf<Arity<typeof kept>>().toEqualTypeOf<1>()
        expect([optionsOf(mixed), optionsOf(kept)]).toEqual([1, 1])
    })
})

describe('the fit of a recursive entry at the entry itself', () => {
    it('removes in the exclusion a pet whose friends are pets, as the run time removes it', () => {
        const { Pet } = scope({
            Pet: object({
                kind: string('pet'),
                friends: array(ref('Pet')),
            }),
        })
        const rest = exclude(union([Pet, stray]), Pet)
        const kept = extract(union([Pet, stray]), Pet)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof stray>
        >()
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof Pet>
        >()
        expect(rest.decode(strayStored)).toEqual({ kind: 'stray' })
        expect(
            failed(
                rest.decode({
                    M: { kind: { S: 'pet' }, friends: { L: [] } },
                }),
            ),
        ).toBe(true)
    })

    it('removes in the exclusion an owner whose pets name the owner back, through two entries', () => {
        const { Owner, Pet } = scope({
            Owner: object({
                kind: string('owner'),
                pets: array(ref('Pet')),
            }),
            Pet: object({
                kind: string('pet'),
                owner: optional(ref('Owner')),
            }),
        })
        const rest = exclude(union([Owner, Pet, stray]), Owner)
        const kept = extract(union([Owner, Pet, stray]), Owner)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof Pet> | Decoded<typeof stray>
        >()
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof Owner>
        >()
        expect(rest.decode(strayStored)).toEqual({ kind: 'stray' })
        expect(rest.decode({ M: { kind: { S: 'pet' } } })).toEqual({
            kind: 'pet',
        })
        expect(
            failed(
                rest.decode({
                    M: { kind: { S: 'owner' }, pets: { L: [] } },
                }),
            ),
        ).toBe(true)
    })
})

describe('the fit of a recursive entry that a list names, at the entry itself', () => {
    it('removes in the exclusion a pet whose friends are a list of pets, as the run time removes it', () => {
        const { Pet } = scope({
            Pet: object({
                kind: string('pet'),
                friends: optional(list(ref('Pet'))),
            }),
        })
        const rest = exclude(union([Pet, stray]), Pet)
        const kept = extract(union([Pet, stray]), Pet)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof stray>
        >()
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof Pet>
        >()
        expect(rest.decode(strayStored)).toEqual({ kind: 'stray' })
        expect(
            failed(
                rest.decode({
                    M: { kind: { S: 'pet' }, friends: { L: [] } },
                }),
            ),
        ).toBe(true)
    })

    it('removes in the exclusion an owner whose list of pets names the owner back, through two entries', () => {
        const { Owner, Pet } = scope({
            Owner: object({
                kind: string('owner'),
                pets: list(ref('Pet')),
            }),
            Pet: object({
                kind: string('pet'),
                owner: optional(ref('Owner')),
            }),
        })
        const rest = exclude(union([Owner, Pet, stray]), Owner)
        const kept = extract(union([Owner, Pet, stray]), Owner)
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<
            Decoded<typeof Pet> | Decoded<typeof stray>
        >()
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof Owner>
        >()
        expect(rest.decode(strayStored)).toEqual({ kind: 'stray' })
        expect(rest.decode({ M: { kind: { S: 'pet' } } })).toEqual({
            kind: 'pet',
        })
        expect(
            failed(
                rest.decode({
                    M: { kind: { S: 'owner' }, pets: { L: [] } },
                }),
            ),
        ).toBe(true)
    })
})

describe('an older reading holds the pairs of its current form and of its older form, in the order of the meet', () => {
    const aged = termOf(legacy({ current: string, older: decimal }))

    it('is its current form where the older form holds no value', () => {
        const ab = string('a', 'b')
        const unit = termOf(legacy({ current: ab, older: never }))
        expect(fits(unit, termOf(ab))).toBe(true)
        expect(fits(termOf(ab), unit)).toBe(true)
    })

    // a union refuses a pattern that holds both forms, so the older reading is the join that the
    // host can state, and a pattern that holds one form is not above it
    it('fits no pattern that holds only one of its forms', () => {
        expect(fits(aged, termOf(string))).toBe(false)
        expect(fits(aged, termOf(decimal))).toBe(false)
    })

    // the type refuses a current form that does not hold the values of the older form, so the
    // reading of one stored term is the case of two older forms that the type admits
    it('fits an older reading whose two forms hold its two forms, and not the reverse', () => {
        expect(fits(aged, aged)).toBe(true)
        expect(
            fits(termOf(legacy({ current: string, older: string })), aged),
        ).toBe(true)
        expect(
            fits(aged, termOf(legacy({ current: string, older: string }))),
        ).toBe(false)
    })
})

describe('every summand fits a member of the union pattern in part', () => {
    // each summand of `pet` fits each member in part: a PERSON owner fits one, a SHELTER owner the other
    const both = object({
        pet: union([
            object({ owner: object({ type: string('PERSON') }) }),
            object({ owner: object({ type: string('SHELTER') }) }),
        ]),
    })
    const kept = extract(order, both)
    const rest = exclude(order, both)

    it('keeps every class that the pattern describes, and the type admits each of them', () => {
        expect(keptBy(kept)).toEqual(all)
        expectTypeOf<AdmittedBy<Decoded<typeof kept>, Classes>>().toEqualTypeOf<
            typeof all
        >()
    })

    it('rejects no class, and the type admits none', () => {
        expect(keptBy(rest)).toEqual(none)
        expectTypeOf<AdmittedBy<Decoded<typeof rest>, Classes>>().toEqualTypeOf<
            typeof none
        >()
    })
})

describe('one summand fits a member in part and another fits a member whole', () => {
    // DOG fits the first member in part (its PERSON owners), and CAT fits the second member whole
    const mixed = object({
        pet: union([
            object({ owner: object({ type: string('PERSON') }) }),
            object({ category: string('CAT') }),
        ]),
    })
    const keptClasses = {
        ADOPT_DOG_PERSON: true,
        ADOPT_DOG_SHELTER: false,
        ADOPT_CAT_PERSON: true,
        ADOPT_CAT_SHELTER: true,
        RETURN_DOG_PERSON: true,
        RETURN_DOG_SHELTER: false,
        RETURN_CAT_PERSON: true,
        RETURN_CAT_SHELTER: true,
    } as const
    const restClasses = {
        ADOPT_DOG_PERSON: false,
        ADOPT_DOG_SHELTER: true,
        ADOPT_CAT_PERSON: false,
        ADOPT_CAT_SHELTER: false,
        RETURN_DOG_PERSON: false,
        RETURN_DOG_SHELTER: true,
        RETURN_CAT_PERSON: false,
        RETURN_CAT_SHELTER: false,
    } as const
    const kept = extract(order, mixed)
    const rest = exclude(order, mixed)

    it('keeps the part of the summand that fits, and the type admits it', () => {
        expect(keptBy(kept)).toEqual(keptClasses)
        expectTypeOf<AdmittedBy<Decoded<typeof kept>, Classes>>().toEqualTypeOf<
            typeof keptClasses
        >()
    })

    it('rejects the part of the summand that does not fit, and the type admits it', () => {
        expect(keptBy(rest)).toEqual(restClasses)
        expectTypeOf<AdmittedBy<Decoded<typeof rest>, Classes>>().toEqualTypeOf<
            typeof restClasses
        >()
    })
})

describe('a pattern that is a union of objects splits the option', () => {
    // the control: the union is the pattern itself, so the run time and the type both split
    const eitherOwner = union([
        object({ pet: object({ owner: object({ type: string('PERSON') }) }) }),
        object({ pet: object({ owner: object({ type: string('SHELTER') }) }) }),
    ])
    const kept = extract(order, eitherOwner)
    const rest = exclude(order, eitherOwner)

    it('keeps every class, and the type admits each of them', () => {
        expect(keptBy(kept)).toEqual(all)
        expectTypeOf<AdmittedBy<Decoded<typeof kept>, Classes>>().toEqualTypeOf<
            typeof all
        >()
    })

    it('rejects no class, and the type admits none', () => {
        expect(keptBy(rest)).toEqual(none)
        expectTypeOf<AdmittedBy<Decoded<typeof rest>, Classes>>().toEqualTypeOf<
            typeof none
        >()
    })
})

describe('the partial fit sits two levels down', () => {
    // a PERSON owner holds a contact that is a union, so the pattern fits the owner in part
    const contact = union([
        object({ via: string('PHONE'), number: string }),
        object({ via: string('EMAIL'), address: string }),
    ])
    const owners = union([
        object({ type: string('PERSON'), name: string, contact }),
        object({ type: string('SHELTER'), id: string }),
    ])
    const deep = union([
        object({ category: string('DOG'), owner: owners }),
        object({ category: string('CAT'), owner: owners }),
    ])
    const adoption = union([
        object({ kind: string('ADOPT'), pet: deep }),
        object({ kind: string('RETURN'), pet: deep, note: string }),
    ])
    type Contact = 'PHONE' | 'EMAIL'
    type DeepOwner<O extends Owner | Contact> = O extends 'PHONE'
        ? {
              readonly type: 'PERSON'
              readonly name: string
              readonly contact: {
                  readonly via: 'PHONE'
                  readonly number: string
              }
          }
        : O extends 'EMAIL'
          ? {
                readonly type: 'PERSON'
                readonly name: string
                readonly contact: {
                    readonly via: 'EMAIL'
                    readonly address: string
                }
            }
          : { readonly type: 'SHELTER'; readonly id: string }
    type DeepValue<
        K extends Kind,
        C extends Category,
        O extends Owner | Contact,
    > = K extends 'RETURN'
        ? {
              readonly kind: K
              readonly pet: {
                  readonly category: C
                  readonly owner: DeepOwner<O>
              }
              readonly note: string
          }
        : {
              readonly kind: K
              readonly pet: {
                  readonly category: C
                  readonly owner: DeepOwner<O>
              }
          }
    type DeepClasses = {
        readonly ADOPT_DOG_PHONE: DeepValue<'ADOPT', 'DOG', 'PHONE'>
        readonly ADOPT_DOG_EMAIL: DeepValue<'ADOPT', 'DOG', 'EMAIL'>
        readonly ADOPT_DOG_SHELTER: DeepValue<'ADOPT', 'DOG', 'SHELTER'>
        readonly ADOPT_CAT_PHONE: DeepValue<'ADOPT', 'CAT', 'PHONE'>
        readonly ADOPT_CAT_EMAIL: DeepValue<'ADOPT', 'CAT', 'EMAIL'>
        readonly ADOPT_CAT_SHELTER: DeepValue<'ADOPT', 'CAT', 'SHELTER'>
        readonly RETURN_DOG_PHONE: DeepValue<'RETURN', 'DOG', 'PHONE'>
        readonly RETURN_DOG_EMAIL: DeepValue<'RETURN', 'DOG', 'EMAIL'>
        readonly RETURN_DOG_SHELTER: DeepValue<'RETURN', 'DOG', 'SHELTER'>
        readonly RETURN_CAT_PHONE: DeepValue<'RETURN', 'CAT', 'PHONE'>
        readonly RETURN_CAT_EMAIL: DeepValue<'RETURN', 'CAT', 'EMAIL'>
        readonly RETURN_CAT_SHELTER: DeepValue<'RETURN', 'CAT', 'SHELTER'>
    }
    const deepOwnerRow = (o: Owner | Contact): AttributeValue =>
        o === 'SHELTER'
            ? { M: { type: { S: 'SHELTER' }, id: { S: 'shelter-1' } } }
            : {
                  M: {
                      type: { S: 'PERSON' },
                      name: { S: 'ann' },
                      contact: {
                          M:
                              o === 'PHONE'
                                  ? {
                                        via: { S: 'PHONE' },
                                        number: { S: '555' },
                                    }
                                  : {
                                        via: { S: 'EMAIL' },
                                        address: { S: 'a@b' },
                                    },
                      },
                  },
              }
    const deepClasses: Record<string, AttributeValue> = Object.fromEntries(
        (['ADOPT', 'RETURN'] as const).flatMap((kind) =>
            (['DOG', 'CAT'] as const).flatMap((category) =>
                (['PHONE', 'EMAIL', 'SHELTER'] as const).map((o) => [
                    `${kind}_${category}_${o}`,
                    {
                        M: {
                            kind: { S: kind },
                            pet: {
                                M: {
                                    category: { S: category },
                                    owner: deepOwnerRow(o),
                                },
                            },
                            ...(kind === 'RETURN'
                                ? { note: { S: 'scratched' } }
                                : {}),
                        },
                    },
                ]),
            ),
        ),
    )
    const keptDeep = (slice: {
        readonly decode: (a: AttributeValue) => unknown
    }) =>
        Object.fromEntries(
            Object.entries(deepClasses).map(([name, row]) => [
                name,
                !failed(slice.decode(row)),
            ]),
        )
    const phoneOrCat = object({
        pet: union([
            object({
                owner: object({ contact: object({ via: string('PHONE') }) }),
            }),
            object({ category: string('CAT') }),
        ]),
    })
    const keptClasses = {
        ADOPT_DOG_PHONE: true,
        ADOPT_DOG_EMAIL: false,
        ADOPT_DOG_SHELTER: false,
        ADOPT_CAT_PHONE: true,
        ADOPT_CAT_EMAIL: true,
        ADOPT_CAT_SHELTER: true,
        RETURN_DOG_PHONE: true,
        RETURN_DOG_EMAIL: false,
        RETURN_DOG_SHELTER: false,
        RETURN_CAT_PHONE: true,
        RETURN_CAT_EMAIL: true,
        RETURN_CAT_SHELTER: true,
    } as const
    const kept = extract(adoption, phoneOrCat)

    it('keeps the contact part that fits, and the type admits it', () => {
        expect(keptDeep(kept)).toEqual(keptClasses)
        expectTypeOf<
            AdmittedBy<Decoded<typeof kept>, DeepClasses>
        >().toEqualTypeOf<typeof keptClasses>()
    })
})

describe('a dissection keeps its members whole', () => {
    it('refuses a pattern that covers a summand in part, and keeps no value that the type drops', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('ADOPT'), pet: pets }),
            object({ kind: string('RETURN'), pet: pets, note: string }),
        ])
        const part = object({
            pet: union([
                object({ owner: object({ type: string('PERSON') }) }),
                object({
                    category: string('DOG'),
                    owner: object({ type: string('SHELTER') }),
                }),
            ]),
        })
        // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
        const slice = () => extract(byKind, part)
        expect(slice).toThrow(/keeps its members whole/)
    })

    describe('a union pattern covers in turn, and the type refuses each change that the run time refuses', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('ADOPT'), pet: pets }),
            object({ kind: string('RETURN'), pet: pets, note: string }),
        ])
        const note = object({ note: string })
        const dog = object({ pet: object({ category: string('DOG') }) })
        const bird = object({ pet: object({ category: string('BIRD') }) })

        it('refuses a pattern whose later member changes a member that the earlier member rejects', () => {
            // `note` rejects ADOPT whole, and `dog` then changes it
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => extract(byKind, union([note, dog]))).toThrow(
                /keeps its members whole/,
            )
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => exclude(byKind, union([note, dog]))).toThrow(
                /keeps its members whole/,
            )
        })

        it('refuses the exclusion where a later member of the pattern leaves a changed part rejected', () => {
            // `dog` rejects the CAT part of each member, and `note` keeps the CAT part of RETURN only
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => exclude(byKind, union([dog, note]))).toThrow(
                /keeps its members whole/,
            )
        })

        it('refuses a pattern whose first member rejects each pet whole, and whose later member changes the member', () => {
            // `bird` splits the field and rejects each summand, so the member stays whole for `dog`
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => extract(byKind, union([bird, dog]))).toThrow(
                /keeps its members whole/,
            )
        })

        it('refuses a later member that keeps whole a part that an earlier member changed', () => {
            const twice = discriminatedUnion('kind', [
                object({ kind: string('SWAP'), pet: pets, prev: pets }),
                object({ kind: string('KEEP'), note: string }),
            ])
            // `first` keeps no part of SWAP, and changes each rejected part at `pet`; `dog` keeps one whole
            const first = object({
                pet: object({ category: string('DOG') }),
                prev: object({ category: string('BIRD') }),
            })
            // @ts-expect-error the type refuses a pattern that changes a member of a dissection, as the run time does
            expect(() => extract(twice, union([first, dog]))).toThrow(
                /keeps its members whole/,
            )
        })
    })

    it('keeps a member whole where the pattern covers each part of the member, though no pattern option covers the member', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('ADOPT'), pet: pets }),
            object({ kind: string('RETURN'), pet: pets, note: string }),
        ])
        const cover = object({
            pet: union([
                object({ owner: object({ type: string('PERSON') }) }),
                object({ owner: object({ type: string('SHELTER') }) }),
            ]),
        })
        const kept = extract(byKind, cover)
        expect(kept.def).toEqual(byKind.def)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<
            Decoded<typeof byKind>
        >()
    })

    it('drops a member that holds as optional a name that the pattern requires, and the exclusion keeps the member whole', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('A'), y: string('p', 'q') }),
            object({ kind: string('B'), y: optional(string('p')) }),
        ])
        const kept = extract(byKind, object({ y: string }))
        const rest = exclude(byKind, object({ y: string }))
        // a B with a `y` lies inside the pattern, and the extraction still refuses it: the member is whole
        // @ts-expect-error the extraction holds no B
        expect(kept.encode({ kind: 'B', y: 'p' })).toBeInstanceOf(CodecError)
        expect(rest.encode({ kind: 'B', y: 'p' })).not.toBeInstanceOf(
            CodecError,
        )
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly kind: 'A'
            readonly y: 'p' | 'q'
        }>()
        expectTypeOf<Decoded<typeof rest>>().toEqualTypeOf<{
            readonly kind: 'B'
            readonly y?: 'p'
        }>()
    })
    it('fits a member by the order of the run time, so an optional name does not fit an undefinable name of the pattern', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('A'), y: string('p') }),
            object({
                kind: string('B'),
                x: optional(string('p')),
                y: undefinable(string('p')),
            }),
        ])
        const pattern = union([
            object({ y: string('p') }),
            object({
                x: undefinable(string('p')),
                y: undefinable(string('p')),
            }),
        ])
        const kept = extract(byKind, pattern)
        const rest = exclude(byKind, pattern)
        // a B with no `x` and an undefined `y` lies outside each option of the pattern, so B does not fit whole
        expect(rest.encode({ kind: 'B', y: undefined })).not.toBeInstanceOf(
            CodecError,
        )
        // @ts-expect-error the extraction holds no B
        expect(kept.encode({ kind: 'B', x: 'p', y: 'p' })).toBeInstanceOf(
            CodecError,
        )
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly kind: 'A'
            readonly y: 'p'
        }>()
    })
    it('keeps the members whole at a place too, and through a second selection', () => {
        const byKind = discriminatedUnion('kind', [
            object({ kind: string('A'), y: string('p', 'q') }),
            object({ kind: string('B'), y: optional(string('p')) }),
            object({ kind: string('C'), y: optional(string('q')) }),
        ])
        const kept = extract(at(byKind, []), object({ y: string }))
        // @ts-expect-error the extraction holds no B: a B with no `y` lies outside the pattern
        expect(kept.encode({ kind: 'B', y: 'p' })).toBeInstanceOf(CodecError)
        expectTypeOf<Decoded<typeof kept>>().toEqualTypeOf<{
            readonly kind: 'A'
            readonly y: 'p' | 'q'
        }>()
        // the slice of a dissection is a dissection, so a second selection keeps its members whole
        const two = extract(
            extract(at(byKind, []), object({ kind: string('A', 'B') })),
            object({ y: string }),
        )
        // @ts-expect-error the second extraction holds no B
        expect(two.encode({ kind: 'B', y: 'p' })).toBeInstanceOf(CodecError)
        expectTypeOf<Decoded<typeof two>>().toEqualTypeOf<{
            readonly kind: 'A'
            readonly y: 'p' | 'q'
        }>()
    })
})

describe('the order of the slice is a preorder', () => {
    it('a term with no refinement fits a copy of itself, and the order is transitive over such terms', () => {
        const refl: string[] = []
        for (const t of plain)
            for (const [name, rel] of relations) {
                const r = run(rel, copyOf(t) as Term, t)
                if (r !== true) refl.push(`${name} ${t.kind} ${String(r)}`)
            }
        const sample = plain.slice(0, 220)
        const trans: string[] = []
        let triples = 0
        for (const [name, rel] of relations) {
            const m = sample.map((a) =>
                sample.map((b) => run(rel, a, b) === true),
            )
            for (let i = 0; i < sample.length; i++)
                for (let j = 0; j < sample.length; j++) {
                    if (!m[i]?.[j]) continue
                    for (let k = 0; k < sample.length; k++) {
                        if (!m[j]?.[k]) continue
                        triples++
                        if (!m[i]?.[k]) trans.push(`${name} ${i} ${j} ${k}`)
                    }
                }
        }
        console.log(
            `PLAIN terms ${plain.length} of ${terms.length}; reflexive failures ${refl.length}; transitive triples ${triples}, failures ${trans.length}`,
        )
        const rk = new Map<string, number>()
        for (const t of terms.filter(hasRefine))
            rk.set(t.kind, (rk.get(t.kind) ?? 0) + 1)
        console.log('REFINE-CONTAINING terms by kind', JSON.stringify([...rk]))
        // the plainest refine: a refine of one term against a copy of itself, with the same predicate object
        const q = { is: (_v: never) => true, what: 'x' }
        const one: Term = {
            kind: 'refine',
            inner: { kind: 'prim', base: 'string' },
            q,
        }
        const two: Term = {
            kind: 'refine',
            inner: { kind: 'prim', base: 'string' },
            q,
        }
        console.log(
            'SAME-PREDICATE refine(string) fits its copy:',
            fits(two, one),
            '; fits(string, refine(string)):',
            fits({ kind: 'prim', base: 'string' }, one),
            '; fits(refine(string), string):',
            fits(one, { kind: 'prim', base: 'string' }),
            '; identical object:',
            fits(one, one),
        )
        expect(refl).toEqual([])
        expect(trans).toEqual([])
    })

    it('each term fits a structural copy of itself', () => {
        const failures: string[] = []
        let tested = 0
        for (const t of terms)
            for (const [name, rel] of relations) {
                const copy = copyOf(t) as Term
                tested++
                const r = run(rel, copy, t)
                if (r !== true)
                    failures.push(
                        `${name} kind=${t.kind} -> ${String(r)} :: ${JSON.stringify(t, (_k, v) => (typeof v === 'function' ? '[fn]' : v)).slice(0, 140)}`,
                    )
            }
        console.log(
            `REFLEXIVE terms ${terms.length} tested ${tested} failures ${failures.length}`,
        )
        console.log(failures.slice(0, 25).join('\n'))
        expect(failures).toEqual([])
    })

    it('where a fits b and b fits c, a fits c', () => {
        const cap = Math.min(terms.length, 220)
        const sample = terms.slice(0, cap)
        const failures: string[] = []
        for (const [name, rel] of relations) {
            const m = sample.map((a) =>
                sample.map((b) => run(rel, a, b) === true),
            )
            let triples = 0
            let held = 0
            for (let i = 0; i < cap; i++)
                for (let j = 0; j < cap; j++) {
                    if (!m[i]?.[j]) continue
                    for (let k = 0; k < cap; k++) {
                        if (!m[j]?.[k]) continue
                        triples++
                        if (m[i]?.[k]) held++
                        else
                            failures.push(
                                `${name} ${sample[i]?.kind}[${i}] <= ${sample[j]?.kind}[${j}] <= ${sample[k]?.kind}[${k}]`,
                            )
                    }
                }
            console.log(
                `TRANSITIVE ${name}: terms ${cap} triples(a<=b<=c) ${triples} held ${held}`,
            )
        }
        console.log(`TRANSITIVE failures ${failures.length}`)
        console.log(failures.slice(0, 25).join('\n'))
        expect(failures).toEqual([])
    })
})

describe('one adapter over two inner terms', () => {
    /**
     * An adapter keeps the order of its inner terms, so a pin through an adapter reads its refinement
     * as a pin with no adapter does. Two calls of `held` build two adapters, so the pair is one term
     * with two inner terms.
     */
    it('fits where the inner term fits, so an adapter over a refined literal fits the adapter over the literal', () => {
        const literal: Term = { kind: 'prim', base: 'string', v: 'a' }
        const refined: Term = {
            kind: 'refine',
            inner: literal,
            q: { is: (_value: never) => true, what: 'same' },
        }
        const { def } = held(string('a'), string, {
            encode: () => 'a' as const,
            decode: () => 'x',
        })
        if (def.kind !== 'held') throw new Error('the codec has no adapter')
        const over = (inner: Term): Term => ({ ...def, inner })
        expect(fits(over(refined), over(literal))).toBe(true)
        // the host cannot read a predicate, so the literal is below no refinement of the literal
        expect(fits(over(literal), over(refined))).toBe(false)
        expect(fits(over(refined), over({ ...literal, v: 'b' }))).toBe(false)
    })
})

describe('a refinement on the side of the pattern', () => {
    const same = { is: (_value: never) => true, what: 'same' }
    const other = { is: (_value: never) => true, what: 'other' }
    const refinement = (q: typeof same, inner: Term): Term => ({
        kind: 'refine',
        inner,
        q,
    })
    const text: Term = { kind: 'prim', base: 'string' }
    const flag: Term = { kind: 'prim', base: 'boolean' }

    it('holds a refinement of the same predicate over an inner term that fits, and no other refinement', () => {
        expect(
            fits(refinement(same, text), refinement({ ...same }, text)),
        ).toBe(true)
        expect(fits(refinement(same, text), refinement(other, text))).toBe(
            false,
        )
        expect(fits(refinement(same, text), refinement(same, flag))).toBe(false)
    })

    it('holds no term that is no refinement, because the host cannot read the predicate', () => {
        expect(fits(text, refinement(same, text))).toBe(false)
        expect(fits(refinement(same, text), text)).toBe(true)
    })

    it('holds a refinement that is below one option of a pattern union', () => {
        const flags: Term = {
            kind: 'union',
            options: [
                { kind: 'prim', base: 'boolean', v: true },
                { kind: 'prim', base: 'boolean', v: false },
            ],
        }
        expect(fits(refinement(same, flag), flags)).toBe(true)
        // the option of the union is a refinement of the same predicate, which no part of the inner term reaches
        const choice: Term = {
            kind: 'union',
            options: [refinement({ ...same }, text), flag],
        }
        expect(fits(refinement(same, text), choice)).toBe(true)
        expect(fits(refinement(other, text), choice)).toBe(false)
    })
})

describe('the type of extract keeps an option whose refinement lies inside a union pattern, as the run time keeps it', () => {
    it('reads the inner term of a refinement before the union of the pattern splits it', () => {
        const option = object({
            k: string('b'),
            y: refine(string('a', 'b'), (v): v is 'a' | 'b' => v.length === 1),
        })
        const pattern = object({ y: string('a', 'b') })
        expect(fits(termOf(option), termOf(pattern))).toBe(true)
        expectTypeOf<
            FitsCodec<typeof option, typeof pattern>
        >().toEqualTypeOf<'t'>()
    })
})

describe('the type of extract keeps each value that the run time keeps where a slot splits through a ref', () => {
    it('keeps in the extraction a holder whose branch holds a leaf, though the kids of the branch reach the tree through a ref', () => {
        const leaf = object({ kind: string('leaf') })
        const { Tree } = scope({
            Branch: object({
                kind: string('branch'),
                kids: union([leaf, ref('Tree')]),
            }),
            Tree: union([leaf, ref('Branch')]),
        })
        const forest = union([
            object({ tag: string('holder'), tree: Tree }),
            object({ tag: string('other'), tree: leaf }),
        ])
        const pattern = object({
            tree: object({ kind: string('branch'), kids: leaf }),
        })
        const kept = extract(forest, pattern)
        const rest = exclude(forest, pattern)
        type Holder<T> = { readonly tag: 'holder'; readonly tree: T }
        type Leaf = { readonly kind: 'leaf' }
        expectTypeOf<
            Holder<{
                readonly kind: 'branch'
                readonly kids: Leaf
            }> extends Decoded<typeof kept>
                ? true
                : false
        >().toEqualTypeOf<true>()
        expectTypeOf<
            Holder<Leaf> extends Decoded<typeof rest> ? true : false
        >().toEqualTypeOf<true>()
        const leafStored = { M: { kind: { S: 'leaf' } } }
        expect(
            kept.decode({
                M: {
                    tag: { S: 'holder' },
                    tree: { M: { kind: { S: 'branch' }, kids: leafStored } },
                },
            }),
        ).toEqual({
            tag: 'holder',
            tree: { kind: 'branch', kids: { kind: 'leaf' } },
        })
        expect(
            rest.decode({ M: { tag: { S: 'holder' }, tree: leafStored } }),
        ).toEqual({ tag: 'holder', tree: { kind: 'leaf' } })
    })
})

describe('a fit walk decides a chain of recursive entries up to the depth bound, and answers unknown past it', () => {
    it('decides a fit that enters 13 recursive entries, and answers unknown for a fit that enters 14', () => {
        const option = scope({
            X0: object({ k: string('c'), next: ref('X1') }),
            X1: object({ k: string('c'), next: ref('X2') }),
            X2: object({ k: string('c'), next: ref('X3') }),
            X3: object({ k: string('c'), next: ref('X4') }),
            X4: object({ k: string('c'), next: ref('X5') }),
            X5: object({ k: string('c'), next: ref('X6') }),
            X6: object({ k: string('c'), next: ref('X7') }),
            X7: object({ k: string('c'), next: ref('X8') }),
            X8: object({ k: string('c'), next: ref('X9') }),
            X9: object({ k: string('c'), next: ref('X10') }),
            X10: object({ k: string('c'), next: ref('X11') }),
            X11: object({ k: string('c'), next: ref('X12') }),
            X12: object({ k: string('c'), next: ref('X13') }),
            X13: object({ k: string('c'), next: ref('X14') }),
            X14: object({ k: string('end') }),
        })
        const pattern = scope({
            X0: object({ k: string('c'), next: ref('X1') }),
            X1: object({ k: string('c'), next: ref('X2') }),
            X2: object({ k: string('c'), next: ref('X3') }),
            X3: object({ k: string('c'), next: ref('X4') }),
            X4: object({ k: string('c'), next: ref('X5') }),
            X5: object({ k: string('c'), next: ref('X6') }),
            X6: object({ k: string('c'), next: ref('X7') }),
            X7: object({ k: string('c'), next: ref('X8') }),
            X8: object({ k: string('c'), next: ref('X9') }),
            X9: object({ k: string('c'), next: ref('X10') }),
            X10: object({ k: string('c'), next: ref('X11') }),
            X11: object({ k: string('c'), next: ref('X12') }),
            X12: object({ k: string('c'), next: ref('X13') }),
            X13: object({ k: string('c'), next: ref('X14') }),
            X14: object({ k: string('other') }),
        })
        expectTypeOf<
            FitsCodec<typeof option.X1, typeof pattern.X1>
        >().toEqualTypeOf<'f'>()
        expectTypeOf<
            FitsCodec<typeof option.X0, typeof pattern.X0>
        >().toEqualTypeOf<'u'>()
    })
})
