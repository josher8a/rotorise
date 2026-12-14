/**
 * A codec at a path reads and writes the place that the path names, and `at` continues the path of a located codec.
 *
 * A codec at a path.
 *
 * Writing one attribute deep inside an item needs two things about the same place: the document
 * path to write at, and how to encode what goes there. Taking the first from `path()` and the
 * second from a generic marshaller drops out of the schema for that subtree and lets the two
 * disagree. `at` derives both from one expression, so they cannot.
 *
 *
 * **A located codec is a codec again, and `at` continues the path of the codec.** The law:
 * `at(at(c, p), q)` is `at(c, p ++ q)`. The segments join, and the preconditions conjoin, so a
 * caller can hoist the codec at a prefix and select below it.
 */

import { describe, expect, expectTypeOf, it } from 'vitest'
import {
    type Attribute,
    type AttributeMap,
    type AttributeValue,
    memberOf,
} from '../../attribute'
import {
    type AnyCodec,
    array,
    at,
    at as atOf,
    binary,
    CodecError,
    decimal,
    discriminatedUnion,
    fill,
    held,
    item,
    item as itemOf,
    legacy,
    list,
    narrow,
    never,
    number,
    object,
    opaque,
    optional,
    path,
    preconditions,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    union,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import type { CompleteAt, StartOf } from '../../scopePath'
import { atResult } from '../../scopePath'

/** The codec that `at` answers where the path cannot continue: it refuses on use, and never throws. */
type Refusing = { readonly encode: (value: never) => unknown }

const Delivery = object({
    id: string,
    scan_status: number,
    courier: optional(object({ staffId: string, handle: optional(string) })),
})

const Leg = object({
    legType: string,
    pickupRequest: optional(
        object({ id: string, expiresAt: optional(string) }),
    ),
    deliveredAt: optional(Delivery),
    pickupRequest_failedAttempts: optional(number),
})

type Fulfilment =
    | { type: 'SINGLE_LEG'; legs: readonly [Leg] }
    | { type: 'MULTI_LEG'; legs: readonly [Leg, Leg] }

type Leg = typeof Leg extends { unsafeDecode: (...a: never[]) => infer T }
    ? T
    : never

const Fulfilment = discriminatedUnion('type', [
    object({
        type: string('SINGLE_LEG'),
        legs: list(Leg),
    }),
    object({
        type: string('MULTI_LEG'),
        legs: list(Leg, Leg),
    }),
])

type Adoption = {
    adoptionId: string
    currentLegIndex: number
    tags: readonly string[]
    fulfilment: Fulfilment
}

const Adoption = itemOf(
    object({
        adoptionId: string,
        currentLegIndex: number,
        tags: array(string),
        fulfilment: Fulfilment,
    }),
)

describe('a codec at a path', () => {
    const stepIndex: number = 1

    it('gives the path and the codec from one expression', () => {
        const deliveredAt = atOf(Adoption, [
            'fulfilment',
            'legs',
            stepIndex,
            'deliveredAt',
        ])

        expect(path(deliveredAt)).toBe('fulfilment.legs[1].deliveredAt')
        expect(deliveredAt.unsafeEncode({ id: 'o1', scan_status: 3 })).toEqual({
            M: { id: { S: 'o1' }, scan_status: { N: '3' } },
        })
    })

    it('encodes through the declared codec, not a generic marshaller', () => {
        // `scan_status` is `number` in the spec, so it must reach `N` — a generic marshaller
        // would have to guess, and this is the guess that has been wrong all session
        const txStatus = atOf(Adoption, [
            'fulfilment',
            'legs',
            0,
            'deliveredAt',
            'scan_status',
        ])
        expect(path(txStatus)).toBe(
            'fulfilment.legs[0].deliveredAt.scan_status',
        )
        expect(txStatus.unsafeEncode(7)).toEqual({ N: '7' })
    })

    it('round-trips what it encodes', () => {
        const courier = atOf(Adoption, [
            'fulfilment',
            'legs',
            stepIndex,
            'deliveredAt',
            'courier',
        ])
        const value = { staffId: 'u1', handle: 'ana' }
        expect(courier.unsafeDecode(courier.unsafeEncode(value))).toEqual(value)
    })

    it('reaches a top-level attribute', () => {
        expect(path(atOf(Adoption, ['adoptionId']))).toBe('adoptionId')
        expect(atOf(Adoption, ['adoptionId']).unsafeEncode('q1')).toEqual({
            S: 'q1',
        })
    })

    it('reaches into a plain list', () => {
        const tag = atOf(Adoption, ['tags', 2])
        expect(path(tag)).toBe('tags[2]')
        expect(tag.unsafeEncode('x')).toEqual({ S: 'x' })
    })

    it('refuses a path the schema does not declare', () => {
        expect(() =>
            // @ts-expect-error there is no such attribute
            atOf(Adoption, ['fulfilment', 'legs', 0, 'nonsense']),
        ).toThrow(/no attribute is declared at 'fulfilment.legs\[0\].nonsense'/)
    })

    it.each(['id[', 'i]d', 'id[x]', 'id[1]d', 'a.b'])(
        'reads %s as one name, because the tuple carries each name as it is',
        (name) => {
            // the type refuses a name that no attribute declares, so a cast is the way in that a caller of plain JavaScript has
            const run = () => atOf(Delivery, [name] as ['id'])
            expect(run).toThrow(CodecError)
            expect(run).toThrow(`no attribute is declared at '${name}'`)
        },
    )

    it('types the codec by what lives at the path', () => {
        const located = atOf(Adoption, [
            'fulfilment',
            'legs',
            stepIndex,
            'deliveredAt',
        ])
        // thunks, so the assertion is about the types and nothing is actually encoded
        // @ts-expect-error a string is not a delivery
        const _wrongShape = () => located.unsafeEncode('not a delivery')

        const index = atOf(Adoption, ['currentLegIndex'])
        // @ts-expect-error currentLegIndex is a number
        const _wrongScalar = () => index.unsafeEncode('1')

        expect(path(located)).toBe('fulfilment.legs[1].deliveredAt')
    })
})

/**
 * **A path stops at a refinement and at an older reading.** A predicate reads the whole value, and
 * a write at a path writes one part of the value, so the write cannot keep the predicate. An older
 * encoding has another shape, which a path inside the attribute does not address.
 */
describe('a path that crosses a whole-value adapter', () => {
    it('a path that crosses a refinement is refused, because a path write cannot keep the predicate', () => {
        const Account = itemOf(
            object({
                a: refine(
                    object({ x: dynamoNumber }),
                    (v): v is { x: typeof v.x } => !v.x.digits.startsWith('-'),
                    { describe: 'a balance that is not negative' },
                ),
            }),
        )
        // @ts-expect-error a path cannot go into `refine`, at the type as at run time
        const refused = atOf(Account, ['a', 'x']) as unknown as Refusing
        const written = refused.encode('1' as never)
        expect(written).toBeInstanceOf(CodecError)
        expect((written as CodecError).message).toMatch(
            /a path cannot go into `refine` at 'x'/,
        )
        // the refined attribute itself is a path, and its codec keeps the predicate
        expect(path(atOf(Account, ['a']))).toBe('a')
    })

    it('a path that crosses an older reading is refused, because a path addresses the current shape only', () => {
        const Migrated = itemOf(
            object({
                a: legacy({
                    current: object({ x: decimal }),
                    older: held(binary, {
                        encode: () => new Uint8Array(),
                        decode: () => ({ x: '0' }),
                    }),
                }),
            }),
        )
        // @ts-expect-error a path cannot go into `legacy`, at the type as at run time
        const refused = atOf(Migrated, ['a', 'x']) as unknown as Refusing
        expect((refused.encode('1' as never) as CodecError).message).toMatch(
            /a path cannot go into `legacy` at 'x'/,
        )
    })

    it('a path into a union answers one way, whatever the option order', () => {
        const Dog = object({ kind: string('dog'), name: string })
        const Cat = object({ kind: string('cat'), name: string })
        const Adopted = held(Dog, Dog, { encode: (v) => v, decode: (v) => v })
        const Named = refine(Cat, (v): v is typeof v => v.name !== '')
        for (const options of [
            union([Adopted, Named]),
            union([Named, Adopted]),
        ]) {
            const Pets = itemOf(object({ pet: options }))
            const refused = atOf(
                Pets as never,
                ['pet', 'name'] as never,
            ) as unknown as Refusing
            expect(refused.encode('Rex' as never)).toBeInstanceOf(CodecError)
        }
    })

    it('a position past the prefix of a list with a suffix answers a codec that refuses on use, and does not throw', () => {
        const Tags = itemOf(
            object({ tags: list(string, spread(string), string) }),
        )
        const past = atOf(Tags as never, ['tags', 1] as never) as unknown as {
            encode: (value: never) => unknown
        }
        const refused = past.encode('x' as never)
        expect(refused).toBeInstanceOf(CodecError)
        expect((refused as CodecError).reason).toMatch(
            /a path cannot go to position 1 of a list with a suffix/,
        )
    })

    it('a fill over a legacy read keeps the legacy read in the type and at run time', () => {
        const Migrated = itemOf(
            object({
                a: fill(
                    legacy({
                        current: object({ x: decimal }),
                        older: held(binary, {
                            encode: () => new Uint8Array(),
                            decode: () => ({ x: '0' }),
                        }),
                    }),
                    { x: '0' },
                ),
            }),
        )
        // @ts-expect-error a path cannot go into `legacy`, at the type as at run time
        const refused = atOf(Migrated, ['a', 'x']) as unknown as Refusing
        expect((refused.encode('1' as never) as CodecError).message).toMatch(
            /a path cannot go into `legacy` at 'x'/,
        )
        const body = object({
            name: fill(legacy({ current: string, older: decimal }), 'none'),
        }).def
        expect(
            body.kind === 'object' ? body.body.fields.name : undefined,
        ).toEqual({
            kind: 'field',
            mark: 'fill',
            def: {
                kind: 'legacy',
                inner: { kind: 'prim', base: 'string' },
                from: expect.objectContaining({ kind: 'held' }),
                judged: expect.any(Function),
            },
            v: 'none',
        })
    })
})

/**
 * **A path passes an option whose stored member is not the container of the segment.** The store
 * refuses the segment on every attribute of that option, so the option has no codec at the path.
 */
describe('an option that the store keeps apart from the segment', () => {
    it('a path passes a refined number behind a scope entry, because the store holds no map at a number', () => {
        const Reading = union([
            object({ x: string }),
            refine(
                scope({ At: ref('N'), N: dynamoNumber }).At,
                (v): v is typeof v => !v.digits.startsWith('-'),
                { describe: 'a reading that is not negative' },
            ),
        ])
        const Meter = itemOf(object({ reading: Reading }))
        const x = atOf(Meter, ['reading', 'x'])
        expect(path(x)).toBe('reading.x')
        expect(x.unsafeEncode('high')).toEqual({ S: 'high' })
    })

    it('a path does not pass a refinement of a recursive list, because the member of a recursion is not read off the term', () => {
        type Nest = readonly Nest[]
        const { Nest } = scope({ Nest: array(ref('Nest')) })
        const Shape = union([
            object({ x: string }),
            refine(Nest, (v): v is Nest => v.length > 0, {
                describe: 'a nest that is not empty',
            }),
        ])
        const Drawing = itemOf(object({ shape: Shape }))
        // @ts-expect-error a path cannot go into `refine`, at the type as at run time
        const refused = atOf(Drawing, ['shape', 'x']) as unknown as Refusing
        expect((refused.encode('1' as never) as CodecError).message).toMatch(
            /a path cannot go into `refine` at 'x'/,
        )
    })

    it('a path does not pass a refinement of a union that holds a recursive entry, because the member of the recursion is not read off the term', () => {
        type Tree = { readonly kids: readonly Tree[] }
        const { Tree } = scope({ Tree: object({ kids: array(ref('Tree')) }) })
        const Shape = union([
            object({ x: string }),
            refine(
                union([Tree, object({ y: string })]),
                (v): v is typeof v => true,
                { describe: 'any tree or leaf' },
            ),
        ])
        const Drawing = itemOf(object({ shape: Shape }))
        // the objects of the union store `M`, so a position is apart from them where the walk reads
        // the term. The entry of the cycle prints as a reference and stores no member, so the walk
        // reads no member for the union, and the path stops at the refinement
        // @ts-expect-error a path cannot go into `refine`, at the type as at run time
        const refused = atOf(Drawing, ['shape', 0]) as unknown as Refusing
        expect((refused.encode('1' as never) as CodecError).message).toMatch(
            /a path cannot go into `refine` at '0'/,
        )
    })
})

/**
 * **A path under `opaque` stands at `opaque`.** `opaque` admits every value, so the attribute at
 * each segment below it admits every value too. The type of the path continues below `opaque`, as
 * the run time and the model's walk do.
 */
describe('a path under opaque', () => {
    it('a path under opaque writes any value, because opaque admits every value at every depth', () => {
        const Envelope = itemOf(object({ payload: opaque }))
        const deep = atOf(Envelope, ['payload', 'a', 'b', 2, 'c'])
        expect(path(deep)).toBe('payload.a.b[2].c')
        expect(deep.unsafeEncode({ k: 'v' })).toEqual({
            M: { k: { S: 'v' } },
        })
        // no `narrow` narrows the path, so a write needs no precondition
        expect(preconditions(deep)).toEqual([])
    })
})

describe('a path to a codec that admits no value', () => {
    const vacant = /no attribute is declared at /

    it('a path to a declared `never` is vacant, because the model reads it as a frame of `never`', () => {
        const item = itemOf(object({ a: string, b: optional(never) }))
        // @ts-expect-error a path to a declared `never` is vacant, at the type as at run time
        expect(() => atOf(item, ['b'])).toThrow(vacant)
    })

    it('a path to a `ref` whose target is `never` is vacant, as the `never` in its place is', () => {
        const { Pet } = scope({
            Pet: object({ a: string, b: optional(ref('Nothing')) }),
            Nothing: never,
        })
        // @ts-expect-error the head of the frame reads through the `ref`, at the type as at run time
        expect(() => atOf(itemOf(Pet), ['b'])).toThrow(vacant)
    })

    it('a path past a list of `never` is vacant in either option order, because the verdict reads the term and not the order', () => {
        const declares = object({ k: string('a'), x: array(never) })
        const lacks = object({ k: string('b') })
        for (const options of [
            [declares, lacks],
            [lacks, declares],
        ] as const) {
            const item = itemOf(object({ r: union(options) }))
            // @ts-expect-error a list that holds no value offers no position, at the type as at run time
            expect(() => atOf(item, ['r', 'x', 0])).toThrow(vacant)
        }
    })

    it('a `never` beside a codec is a path that some variants declare only, because a write there leaves the other variant unreadable', () => {
        const empty = object({ k: string('a'), x: optional(never) })
        const full = object({ k: string('b'), x: string })
        for (const options of [
            [empty, full],
            [full, empty],
        ] as const) {
            // @ts-expect-error a variant does not declare `x`, so the path refuses at the type as on use
            const at = atOf(itemOf(object({ r: union(options) })), ['r', 'x'])
            expect(at.decode({ S: 'v' })).toMatchObject({
                message: expect.stringMatching(
                    /declared by some variants only/,
                ),
            })
        }
    })
})

/**
 * **The codec at a path keeps the attribute it writes.** An expression library reads the category
 * of a value from its key: an `ADD` or a `DELETE` ties the path and the value to one category. So
 * the type of `encode` at a path is the attribute of the member that the model reads at the frame,
 * and a frame where the model reads no one member gives the attributes of its options.
 */
describe('the attribute that the codec at a path writes', () => {
    /** The keys that an attribute type admits: the category that an expression library reads. */
    type Category<A> = A extends unknown
        ? keyof { [K in keyof A as A[K] extends undefined ? never : K]: 0 }
        : never
    const Tree = scope({
        Node: object({ v: string, next: optional(ref('Node')) }),
    })
    const Shelf = itemOf(
        object({
            name: string,
            count: number,
            tags: set(string),
            notes: array(string),
            address: object({ city: string }),
            either: union([string, number]),
            payload: opaque,
            tree: Tree.Node,
        }),
    )

    it('a string field writes an S, because the category of the value is the member of its term', () => {
        const written = atOf(Shelf, ['name']).unsafeEncode('a')
        expect(memberOf(written)).toBe('S')
        expectTypeOf<Category<typeof written>>().toEqualTypeOf<'S'>()
    })

    it('a number field writes an N, because the float adapter writes the member of its stored term', () => {
        const written = atOf(Shelf, ['count']).unsafeEncode(1.5)
        expect(memberOf(written)).toBe('N')
        expectTypeOf<Category<typeof written>>().toEqualTypeOf<'N'>()
    })

    it('a string set writes an SS, because the member of a set follows the member of its element', () => {
        const written = atOf(Shelf, ['tags']).unsafeEncode(new Set(['a']))
        expect(memberOf(written)).toBe('SS')
        expectTypeOf<Category<typeof written>>().toEqualTypeOf<'SS'>()
    })

    it('an array writes an L, and an object writes an M, because a container has one member', () => {
        const list = atOf(Shelf, ['notes']).unsafeEncode(['a'])
        const map = atOf(Shelf, ['address']).unsafeEncode({ city: 'c' })
        expect([memberOf(list), memberOf(map)]).toEqual(['L', 'M'])
        expectTypeOf<Category<typeof list>>().toEqualTypeOf<'L'>()
        expectTypeOf<Category<typeof map>>().toEqualTypeOf<'M'>()
    })

    it('a union of a string and a number writes an S or an N, because each option writes its own member', () => {
        const either = atOf(Shelf, ['either'])
        const written = [either.unsafeEncode('a'), either.unsafeEncode(1)]
        expect(written.map(memberOf)).toEqual(['S', 'N'])
        expectTypeOf<Category<(typeof written)[number]>>().toEqualTypeOf<
            'S' | 'N'
        >()
    })

    it('opaque writes any member, because opaque admits every value', () => {
        const payload = atOf(Shelf, ['payload'])
        const written = [payload.unsafeEncode('a'), payload.unsafeEncode(true)]
        expect(written.map(memberOf)).toEqual(['S', 'BOOL'])
        expectTypeOf<Category<(typeof written)[number]>>().toEqualTypeOf<
            Category<AttributeValue>
        >()
    })

    it('a path through a scope ref writes the member of the entry that the ref names', () => {
        const value = atOf(Shelf, ['tree', 'next', 'v']).unsafeEncode('a')
        const node = atOf(Shelf, ['tree', 'next']).unsafeEncode({ v: 'a' })
        expect([memberOf(value), memberOf(node)]).toEqual(['S', 'M'])
        expectTypeOf<Category<typeof value>>().toEqualTypeOf<'S'>()
        expectTypeOf<Category<typeof node>>().toEqualTypeOf<'M'>()
    })

    it('an attribute of another category does not type-check, because the key states the category', () => {
        const count = atOf(Shelf, ['count'])
        // @ts-expect-error a number field writes an N, never an S
        const wrong: Attribute<'S'> = count.unsafeEncode(1)
        expect(memberOf(wrong)).toBe('N')
    })

    it('the root of an item writes a row and no attribute, so the root types the row', () => {
        const root = atOf(itemOf(object({ name: string })), [])
        expect(root.unsafeEncode({ name: 'a' })).toEqual({ name: { S: 'a' } })
        expectTypeOf(root.unsafeEncode).returns.toEqualTypeOf<AttributeMap>()
    })
})

/**
 * **A position of a tuple path is a non-negative safe integer.** The string form refused a position
 * that is no such integer at build, so the tuple refuses it at `at`, and `path` reads only a position
 * that `at` accepted. The type refuses a literal that is no position. A wide `number` stays accepted,
 * and the run time refuses the value.
 */
describe('a position of a tuple path is a non-negative safe integer', () => {
    const Parcel = itemOf(
        object({ id: string, tags: array(string), legs: array(Leg) }),
    )

    it('refuses a literal that is no position in the type, because the string form refused it at build', () => {
        // @ts-expect-error a position has no sign
        const negative = () => atOf(Parcel, ['tags', -1])
        // @ts-expect-error a position has no fraction
        const fraction = () => atOf(Parcel, ['tags', 1.5])
        // @ts-expect-error a position has no exponent
        const exponent = () => atOf(Parcel, ['tags', 1e21])
        for (const run of [negative, fraction, exponent])
            expect(run).toThrow(/is no position/)
    })

    it.each([-1, 1.5, Number.NaN, Number.POSITIVE_INFINITY, 2 ** 53])(
        'refuses the position %s at run time, because a position is a non-negative safe integer',
        (position) => {
            // a wide number: the type accepts it, and the run time decides
            const wide: number = position
            const run = () => atOf(Parcel, ['tags', wide])
            expect(run).toThrow(CodecError)
            expect(run).toThrow(
                /the segment 1 of the path is no position: a position is a non-negative safe integer/,
            )
        },
    )

    it('accepts the largest safe integer and zero', () => {
        expect(path(atOf(Parcel, ['tags', 0]))).toBe('tags[0]')
        expect(() =>
            atOf(Parcel, ['tags', Number.MAX_SAFE_INTEGER]),
        ).not.toThrow()
    })

    it('prints back each tuple that the type accepts', () => {
        expect(path(atOf(Parcel, ['id']))).toBe('id')
        expect(path(atOf(Parcel, ['tags', 0]))).toBe('tags[0]')
        expect(path(atOf(Parcel, ['legs', 1, 'legType']))).toBe(
            'legs[1].legType',
        )
        expect(path(atOf(Parcel, ['legs', 0, 'deliveredAt', 'id']))).toBe(
            'legs[0].deliveredAt.id',
        )
    })
})

/**
 * **An editor completes an unfinished tuple.** The editor blocks the inference at the element that
 * the user types, so that element infers as `unknown`. The member of the parameter then offers the
 * names that the place offers after the elements before it.
 */
describe('the completion of an unfinished tuple path', () => {
    const Kennel = itemOf(
        object({
            id: string,
            shipment: object({
                carrier: string,
                legs: array(object({ n: string })),
            }),
        }),
    )
    type Completed<S> = CompleteAt<StartOf<typeof Kennel>, S>

    it('offers each name of the top level for an unfinished first element', () => {
        expectTypeOf<Completed<readonly [unknown]>>().toEqualTypeOf<
            readonly ['id' | 'shipment']
        >()
    })

    it('offers each name below the elements before the unfinished element', () => {
        expectTypeOf<Completed<readonly ['shipment', unknown]>>().toEqualTypeOf<
            readonly ['shipment', 'carrier' | 'legs']
        >()
    })

    it('offers nothing for a finished tuple, because the check alone decides', () => {
        expectTypeOf<Completed<readonly ['shipment', 'carrier']>>().toBeNever()
    })
})

describe('**A located codec is a codec again, and `at` continues the path of the codec.** The law: `at(at(c, p), q)` is `at(c, p ++ q)`', () => {
    const Leg = object({ id: string, deliveredAt: optional(string) })

    const Adoption = item(
        object({
            id: string,
            shipment: object({ carrier: string, legs: array(Leg) }),
            pay: discriminatedUnion('tender', [
                object({
                    tender: string('CARD'),
                    card: object({ last4: string }),
                }),
                object({ tender: string('CASH'), drawer: number }),
            ]),
        }),
    )

    /** The facts of a located codec that the law compares. */
    const factsOf = (codec: AnyCodec) => ({
        path: path(codec),
        preconditions: preconditions(codec),
        written: codec.encode('x' as never),
    })

    describe('at continues the path of a located codec: at(at(c, p), q) is at(c, p ++ q)', () => {
        it('joins the segments of a name below a name', () => {
            const composed = at(at(Adoption, ['shipment']), ['carrier'])
            const direct = at(Adoption, ['shipment', 'carrier'])
            expect(path(composed)).toBe('shipment.carrier')
            expect(path(composed)).toBe(path(direct))
            expect(factsOf(composed)).toEqual(factsOf(direct))
            expectTypeOf(composed).toEqualTypeOf(direct)
        })

        it('joins the segments of a position and a name below a list', () => {
            const composed = at(at(Adoption, ['shipment', 'legs']), [
                1,
                'deliveredAt',
            ])
            const direct = at(Adoption, ['shipment', 'legs', 1, 'deliveredAt'])
            expect(path(composed)).toBe('shipment.legs[1].deliveredAt')
            expect(path(composed)).toBe(path(direct))
            expect(factsOf(composed)).toEqual(factsOf(direct))
            expectTypeOf(composed).toEqualTypeOf(direct)
        })

        it('conjoins the preconditions of a narrow in the prefix with the path below it', () => {
            const narrowed = narrow(
                at(Adoption, ['pay']),
                object({ tender: string('CARD') }),
            )
            const composed = at(at(narrowed, ['card']), ['last4'])
            const direct = at(narrowed, ['card', 'last4'])
            expect(path(composed)).toBe('pay.card.last4')
            expect(path(composed)).toBe(path(direct))
            expect(factsOf(composed)).toEqual(factsOf(direct))
            expect(preconditions(composed)).toEqual([
                { segments: ['pay', 'tender'], in: [{ S: 'CARD' }] },
            ])
            expectTypeOf(composed).toEqualTypeOf(direct)
        })

        /**
         * **A spread copy of a located codec keeps its location.** The copy gives the path of the
         * original, and `at` continues the path of the original, so no copy reads as a root.
         */
        it('gives a spread copy the same path and the same composition as the original', () => {
            const located = at(Adoption, ['shipment'])
            const copy = { ...located }
            expect(path(copy)).toBe(path(located))
            const composed = at(copy, ['carrier'])
            const direct = at(Adoption, ['shipment', 'carrier'])
            expect(path(composed)).toBe('shipment.carrier')
            expect(factsOf(composed)).toEqual(factsOf(direct))
        })

        /**
         * **A spread copy of an object codec keeps its item.** The reading sits at a symbol slot, and a
         * spread copies own symbol keys, so `item` of the copy is the item of the original.
         */
        it('gives a spread copy of an object codec the item of the original', () => {
            const Whole = object({ id: string })
            const copy = { ...Whole }
            expect(item(copy)).toBe(item(Whole))
            expect(item(copy).unsafeEncode({ id: 'a' })).toEqual({
                id: { S: 'a' },
            })
        })
    })

    /**
     * **A path string addresses the place that the segments address, or no string exists.** An
     * expression reads one name where the name is a letter, then letters, digits and `_`, and has no
     * escape for a name. So the string is the plain names joined by `.` for such a name, and `path`
     * throws a `CodecError` for each other name. The tuple form of `at` still builds the place.
     */
    describe('the string of a path addresses the place of its segments', () => {
        const names = {
            plain: ['name', 'owner', 'a_b', 'a1', 'Z'],
            // an expression reads a separator, a position, or the end of a path
            dot: ['owner.name', 'a.'],
            bracket: ['a[0]', 'a[', ']'],
            comma: ['a,b'],
            // an expression drops a space at an end of a name
            space: [' a', 'a '],
            // DynamoDB refuses the expression
            store: ['0', '12', '1a', '_a', 'a-b', 'a b', 'é', 'aé'],
        } as const
        const attributes = Object.fromEntries(
            Object.values(names)
                .flat()
                .map((name) => [name, string]),
        )
        const Pool = item(
            object({ ...attributes, holder: object({ ...attributes }) }),
        )
        // the pool names are data, so the segments are wide for the type of `at`
        const located = at as unknown as (
            codec: unknown,
            segments: readonly string[],
        ) => AnyCodec
        // the root is an item, so `path` gives a string
        const textOf = (codec: AnyCodec): string => {
            const text = path(codec)
            if (typeof text !== 'string') throw new Error('the root is no item')
            return text
        }

        it('gives the plain names joined by a dot, or throws a CodecError, for each class of name', () => {
            const none = {
                plain: 0,
                dot: 0,
                bracket: 0,
                comma: 0,
                space: 0,
                store: 0,
            }
            const drawn = { ...none }
            const refused = { ...none }
            for (const [kind, ofKind] of Object.entries(names)) {
                for (const name of ofKind) {
                    for (const segments of [[name], ['holder', name]]) {
                        const codec = located(Pool, segments)
                        // the place is built whatever the string does
                        expect(codec.unsafeEncode('x' as never)).toEqual({
                            S: 'x',
                        })
                        const k = kind as keyof typeof drawn
                        drawn[k] += 1
                        // only `path` may refuse: a string that differs from the plain names joined by a dot is a failure
                        let text: string | undefined
                        try {
                            text = textOf(codec)
                        } catch (cause) {
                            if (!(cause instanceof CodecError)) throw cause
                            refused[k] += 1
                        }
                        if (text !== undefined) {
                            expect(text).toBe(segments.join('.'))
                        }
                    }
                }
            }
            for (const count of Object.values(drawn))
                expect(count).toBeGreaterThan(0)
            // a plain name has a string, and each other name has none
            expect(refused).toEqual({ ...drawn, plain: 0 })
        })

        it('refuses the string at path, and builds the place at at, for a name that holds a dot', () => {
            const flat = located(Pool, ['owner.name'])
            expect(flat.unsafeEncode('x' as never)).toEqual({ S: 'x' })
            expect(() => textOf(flat)).toThrow(CodecError)
            expect(() => textOf(flat)).toThrow(/ExpressionAttributeNames/)
            // the message gives the position of the segment, and not the name
            expect(() => textOf(flat)).not.toThrow(/owner\.name/)
        })
    })
})

describe('at as a value', () => {
    // a caller inside the boundary reads the refusal as a value, so the value and the throw are one refusal
    it('gives each refusal of at as the value that at throws', () => {
        const refused: readonly (readonly [
            readonly (string | number)[],
            RegExp,
        ])[] = [
            [['nonsense'], /no attribute is declared at 'nonsense'/],
            [[''], /the segment 0 of the path is no name/],
            [['id', -1], /the segment 1 of the path is no position/],
        ]
        for (const [segments, why] of refused) {
            const value = atResult(Delivery, segments)
            expect(value).toBeInstanceOf(CodecError)
            expect((value as CodecError).message).toMatch(why)
            expect(() => atOf(Delivery, segments as never)).toThrow(
                (value as CodecError).message,
            )
        }
    })

    it('gives the codec that at gives where the path is declared', () => {
        const value = atResult(Delivery, ['id'])
        expect(value).not.toBeInstanceOf(CodecError)
        expect(path(value as never)).toEqual(path(atOf(Delivery, ['id'])))
    })
})
