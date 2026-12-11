/**
 * A path into a union reaches each option that holds it, and a clause is open at each object.
 *
 * Paths into a union.
 *
 * Without this, reaching a member-specific attribute needs a cast — `path().priceIn as Tender<'CASH'>`
 * — because `priceIn` is a union and `cardId` lives on one member of it. The cast narrows nothing
 * real: a path is a string, and the item is whatever it is. It works around a path type that only
 * offered the keys every member shares, and those are never the interesting ones — reaching a
 * member-specific attribute is the whole reason to write the path.
 *
 *
 * A clause is open at each object, at the type and at run time. The path type that knows the codecs
 * drops an option whose object lacks a key that a nested object of the clause requires.
 */

import { describe, expect, it } from 'vitest'
import {
    array,
    at,
    type Decoded,
    discriminatedUnion,
    item,
    item as itemOf,
    narrow,
    number,
    object,
    path,
    pathBuilder,
    refine,
    string,
    union,
} from '../../codec'

type Tender =
    | { tenderType: 'STORE_CREDIT'; tender: string }
    | { tenderType: 'CASH'; tender: string; cardId: string }

const AssetCodec = discriminatedUnion('tenderType', [
    object({ tenderType: string('STORE_CREDIT'), tender: string }),
    object({
        tenderType: string('CASH'),
        tender: string,
        cardId: string,
    }),
])

type Adoption = {
    adoptionId: string
    priceIn: Tender
    priceOut: Tender
    nested: { inner: Tender }
}

const Adoption = item(
    object({
        adoptionId: string,
        priceIn: AssetCodec,
        priceOut: AssetCodec,
        nested: object({ inner: AssetCodec }),
    }),
)

const A = object({ data: object({ n: number }), tag: string })

const B = object({ data: object({ m: string }), tag: string })

type Frontier =
    | {
          readonly spec: typeof A.spec
          readonly rest: undefined
          readonly t: Decoded<typeof A>
      }
    | {
          readonly spec: typeof B.spec
          readonly rest: undefined
          readonly t: Decoded<typeof B>
      }

const p = pathBuilder<Decoded<typeof A> | Decoded<typeof B>, Frontier>()

describe('a path into a union', () => {
    const p = pathBuilder<ReturnType<typeof Adoption.unsafeDecode>>()

    it('reaches a key every member shares', () => {
        expect(p.priceIn.tender.toString()).toBe('priceIn.tender')
        expect(p.priceIn.tenderType.toString()).toBe('priceIn.tenderType')
    })

    it('reaches a key only one member has, without a cast', () => {
        expect(p.priceIn.cardId.toString()).toBe('priceIn.cardId')
        expect(p.priceOut.cardId.toString()).toBe('priceOut.cardId')
    })

    it('reaches one nested inside another attribute', () => {
        expect(p.nested.inner.cardId.toString()).toBe('nested.inner.cardId')
    })

    it('still refuses a key no member has', () => {
        // @ts-expect-error neither variant states this
        const _nonsense = () => p.priceIn.notAnAttribute
        void _nonsense
    })
})

describe('a codec at a path into a union', () => {
    it('resolves the variant that has the attribute, under the clause that keeps that variant', () => {
        // only CASH declares cardId, so the clause keeps one candidate
        const cardId = at(
            narrow(
                at(Adoption, ['priceIn']),
                object({ tenderType: string('CASH') }),
            ),
            ['cardId'],
        )
        expect(path(cardId)).toBe('priceIn.cardId')
        expect(cardId.unsafeEncode('CASH')).toEqual({
            S: 'CASH',
        })
    })

    it('resolves a shared attribute the variants agree on', () => {
        const tender = at(Adoption, ['priceIn', 'tender'])
        expect(tender.unsafeEncode('AKC')).toEqual({ S: 'AKC' })
    })

    it('resolves an attribute that each variant declares with its own call of one constructor, because the two declarations are one codec', () => {
        const Shipment = discriminatedUnion('kind', [
            object({ kind: string('PARCEL'), region: string('EU', 'US') }),
            object({ kind: string('PALLET'), region: string('EU', 'US') }),
        ])
        const Order = itemOf(object({ shipment: Shipment }))
        const region = at(Order, ['shipment', 'region'])
        expect(region.unsafeEncode('EU')).toEqual({ S: 'EU' })
    })

    it('refuses an attribute that the variants refine with two different predicates, because two predicates are two codecs', () => {
        const short = (v: string): v is string => v.length < 8
        const upper = (v: string): v is string => v === v.toUpperCase()
        const Shipment = discriminatedUnion('kind', [
            object({
                kind: string('PARCEL'),
                label: refine(string, short, { describe: 'a label' }),
            }),
            object({
                kind: string('PALLET'),
                label: refine(string, upper, { describe: 'a label' }),
            }),
        ])
        const Order = itemOf(object({ shipment: Shipment }))
        // @ts-expect-error two predicates are two functions of the caller, so the type refuses the path as the run time does
        const label = at(Order, ['shipment', 'label'])
        expect(() => label.unsafeEncode('AB')).toThrow(
            /declared differently in different variants/,
        )
    })

    it('refuses at the type a path that a variant does not declare, as the walk refuses on use', () => {
        // @ts-expect-error a variant does not declare `cardId`, so the path refuses at the type as on use
        const cardId = at(Adoption, ['priceIn', 'cardId'])
        const _wrong = () => cardId.unsafeEncode(1)
        void _wrong
    })
})

/**
 * Where merging is not enough, and picking a member is.
 *
 * Merging every member's keys is right where the members are objects: each key belongs to some
 * variant, and a path is well formed whether or not this item is that variant. It stops being enough
 * where members disagree about *kind*.
 */
describe('members that disagree about kind', () => {
    type Mixed =
        | { tag: 'FLAT'; data: string; both: readonly string[] }
        | { tag: 'DEEP'; data: { nested: number }; both: { k: string } }

    const p = pathBuilder<{ mixed: Mixed }>()

    it('cannot walk through a key that is an object in one member and a string in another', () => {
        // merging `string | { nested }` reaches neither
        // @ts-expect-error the merged node is a terminal
        const _unreachable = () => p.mixed.data.nested
        void _unreachable
    })

    it('reaches it once a member is picked', () => {
        expect(
            p.mixed
                .narrow(object({ tag: string('DEEP') }))
                .data.nested.toString(),
        ).toBe('mixed.data.nested')
    })

    it('picks between a list and an object under one key', () => {
        expect(
            p.mixed
                .narrow(object({ tag: string('FLAT') }))
                .both.at(0)
                .toString(),
        ).toBe('mixed.both[0]')
        expect(
            p.mixed.narrow(object({ tag: string('DEEP') })).both.k.toString(),
        ).toBe('mixed.both.k')
    })

    it('takes a clause on more than one key', () => {
        expect(
            p.mixed
                .narrow(
                    object({
                        tag: string('DEEP'),
                        data: object({ nested: number }),
                    }),
                )
                .data.nested.toString(),
        ).toBe('mixed.data.nested')
    })

    it('takes a pattern of any kind, and the decoded types separate the members', () => {
        expect(
            p.mixed
                .narrow(union([object({ tag: string('DEEP') })]))
                .data.nested.toString(),
        ).toBe('mixed.data.nested')
        const _text = () =>
            // @ts-expect-error a string pattern separates each object member, so the path offers no name
            p.mixed.narrow(string).data
        void _text
    })

    it('adds nothing to the path', () => {
        expect(
            p.mixed.narrow(object({ tag: string('FLAT') })).data.toString(),
        ).toBe('mixed.data')
        expect(p.mixed.data.toString()).toBe('mixed.data')
    })

    it('a clause that keeps no member gives a path with no name, because the bottom declares none', () => {
        const none = p.mixed.narrow(object({ tag: string('MIDDLE') }))
        const _noName = () =>
            // @ts-expect-error the bottom declares no name
            none.data
        void _noName
    })

    it('holds the narrowing while walking further', () => {
        const _stillFlat = () =>
            // @ts-expect-error FLAT's `data` is a string
            p.mixed.narrow(object({ tag: string('FLAT') })).data.nested
        void _stillFlat
    })

    it('is absent where there is nothing to pick', () => {
        const flat = object({ tag: string('FLAT') })
        // @ts-expect-error a single-member attribute has no `narrow`
        const _notAUnion = () => p.mixed.narrow(flat).data.narrow(flat)
        void _notAUnion
    })
})

/**
 * A union with no discriminant, which is why `narrow` takes a clause on any key rather than a tag.
 *
 * A `LineItem` of `{ gift?, petId, sellerId, price } | { petIds }` — a single pet or a bundle —
 * has nothing to switch on. Narrowing by discriminant cannot reach it; a clause on a key that one
 * member declares and the other does not can.
 */
describe('a union with nothing to switch on', () => {
    type LineItem =
        | {
              gift?: boolean
              petId: string
              sellerId: string
              price: string
          }
        | { petIds: readonly string[] }

    const p = pathBuilder<{ leg: LineItem }>()

    it('merges both members without narrowing', () => {
        expect(p.leg.petId.toString()).toBe('leg.petId')
        expect(p.leg.petIds.toString()).toBe('leg.petIds')
    })

    it('narrows by shape to reach a list member', () => {
        expect(
            p.leg
                .narrow(object({ petIds: array(string) }))
                .petIds.at(1)
                .toString(),
        ).toBe('leg.petIds[1]')
    })

    it('narrows by shape to the other member', () => {
        expect(
            p.leg.narrow(object({ petId: string })).sellerId.toString(),
        ).toBe('leg.sellerId')
    })

    it('a clause on a key that neither member declares keeps no member, so the path offers no name', () => {
        const none = p.leg.narrow(object({ notAnAttribute: string }))
        const _noName = () =>
            // @ts-expect-error the bottom declares no name
            none.sellerId
        void _noName
    })
})

describe('a nested clause on a known frontier', () => {
    it('separates the option whose closed object lacks the key of the clause', () => {
        const kept = p.narrow(object({ data: object({ n: number }) }))
        expect(kept.data.n.toString()).toBe('data.n')
        // @ts-expect-error the option that declares `m` is separated
        expect(kept.data.m.toString()).toBe('data.m')
    })
})
