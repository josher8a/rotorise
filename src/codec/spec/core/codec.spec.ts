/**
 * A codec holds the capabilities that its term decides, and codecs compose without naming every piece.
 *
 * Nesting, stress-tested to the depth real entities reach.
 *
 * `Adoption.fulfilment` is a union discriminated on `type`, whose `legs` is a *tuple* of legs, each of
 * which carries `carrier` — itself a union discriminated on `carrierId` — and `priceIn` /
 * `priceOut`, which are unions discriminated on `chargeType` intersected with a `Tender` union
 * discriminated on `tenderType`. Four levels of union, three of them nested inside another.
 *
 * What does NOT fit is recorded at the bottom of this file.
 *
 *
 * A codec that a term denotes holds the capabilities that the term decides.
 *
 * A codec that a slice, a meet or a scope builds is built from a term, and a caller writes the
 * same term with a constructor. The two must give one codec: the literal call of a base, the
 * `set(...)` of a base and of a refinement, and the `.spec` of an object each come from the term,
 * so a slot of a built object holds the codec that the caller wrote.
 *
 *
 * An attribute carries its value under the member that the caller names, and under no other member.
 *
 * Each member has its own result: a value written as `N` is never read as `S`. A name that is no
 * member is a broken call, and the call throws with the name, so the error shows the broken caller.
 *
 *
 * Composing codecs without naming every piece.
 *
 * There is one kind of codec and it writes an attribute, so a codec goes wherever an attribute codec
 * is expected and nothing has to be converted on the way in. There used to be three kinds that each
 * *were* one `M` attribute and had to say so — `fulfilment: Fulfilment.attribute` at every nesting
 * point, which also forced a `const` for every sub-shape whether or not it was worth naming.
 *
 *
 * The three facts a codec used to store, read from its definition instead.
 *
 * `child`, `member` and `constant` were fields every constructor had to set and every wrapper had
 * to carry, and the carrying is what kept going wrong: `refine` dropped `child` and `member`;
 * `item`, `map`, `tagged` and `untagged` each wrote an `M` without saying so; `optional` kept a
 * `constant` it had no business keeping. There was a list — `inherited` — naming which survived a
 * wrapper, and it existed only because they were stored.
 *
 * `member` and `constantOf` read them off the term instead, so there is nothing to forget.
 * `inherited` is down to `arbitrary` and `shrink`, which are the escape hatch and not facts.
 *
 *
 *  The two answers to "does this codec decide its value", held against each other.
 */

import * as fc from 'fast-check'
import { describe, expect, it } from 'vitest'
import { z } from 'zod'
import { tableEntry } from '../../../Rotorise'
import { type AttributeName, carrying, memberOf } from '../../attribute'
import type { AnyCodec } from '../../codec'
import {
    array,
    at,
    binary,
    boolean,
    CodecError,
    codecOfTerm,
    decimal,
    discriminatedUnion,
    extract,
    held,
    item,
    item as itemOf,
    list,
    meet,
    nullable,
    number,
    object,
    opaque,
    optional,
    partial,
    path,
    pathBuilder,
    refine,
    set,
    string,
    undefinable,
    union,
} from '../../codec'
import { fieldOf } from '../../derivedItem'
import { constantOf } from '../../objects'
import { dynamoNumber } from '../../prisms'
import type { Term } from '../../term'
import { sameTerm } from '../../term'
import { checkEncodePaths, checkRoundTrip } from '../../testing'

// ── the entity ───────────────────────────────────────────────────────
type Tender =
    | { readonly tenderType: 'STORE_CREDIT'; readonly tender: string }
    | {
          readonly tenderType: 'CASH'
          readonly tender: string
          readonly cardId: string
          readonly cardDetailId?: string
      }

type Charge =
    | {
          readonly chargeType: 'FIXED'
          readonly value: string
          readonly tender: Tender
      }
    | {
          readonly chargeType: 'AUCTION'
          readonly expected: string
          readonly reservePrice: string
          readonly tolerancePercent: string
          readonly tender: Tender
      }

type CarrierData =
    | {
          readonly carrierId: 'ACME' | 'GLOBEX'
          readonly carrierRefId?: string
          readonly traits: {
              readonly type: 'scheduled'
              readonly duration: string
          }
      }
    | {
          readonly carrierId: 'PICKUP'
          readonly traits: {
              readonly type: 'walkin'
              readonly duration: string
          }
      }

type Leg = {
    readonly legType: string
    readonly fixedSide: 'IN' | 'OUT'
    readonly priceIn: Charge
    readonly priceOut: Charge
    readonly carrier?: CarrierData
    readonly pricing: {
        readonly localPriceRate: string
        readonly fee: string
    }
}

type Fulfilment =
    | { readonly type: 'SINGLE_LEG'; readonly legs: readonly [Leg] }
    | { readonly type: 'MULTI_LEG'; readonly legs: readonly [Leg, Leg] }

type Adoption = {
    readonly TAG: 'ADOPTION'
    readonly adoptionId: string
    readonly customerId: string
    readonly displayPrice: string
    readonly currentLegIndex: number
    readonly fulfilment: Fulfilment
}

// ── the codecs, composed bottom-up ───────────────────────────────────
const AssetCodec = discriminatedUnion('tenderType', [
    object({ tenderType: string('STORE_CREDIT'), tender: string }),
    object({
        tenderType: string('CASH'),
        tender: string,
        cardId: string,
        cardDetailId: optional(string),
    }),
])

// a union nested inside a union
const AmountCodec = discriminatedUnion('chargeType', [
    object({
        chargeType: string('FIXED'),
        value: decimal,
        tender: AssetCodec,
    }),
    object({
        chargeType: string('AUCTION'),
        expected: decimal,
        reservePrice: decimal,
        tolerancePercent: decimal,
        tender: AssetCodec,
    }),
])

// one option per tag: `string('ACME', 'GLOBEX')` at a discriminator was legal until arity one,
// and two options with the same shape is what it becomes — the duplication is the price of the
// tag being a lookup key rather than a set
const ProviderCodec = discriminatedUnion('carrierId', [
    object({
        carrierId: string('ACME'),
        carrierRefId: optional(string),
        traits: object({ type: string('scheduled'), duration: string }),
    }),
    object({
        carrierId: string('GLOBEX'),
        carrierRefId: optional(string),
        traits: object({ type: string('scheduled'), duration: string }),
    }),
    object({
        carrierId: string('PICKUP'),
        traits: object({ type: string('walkin'), duration: string }),
    }),
])

const StepCodec = object({
    legType: string,
    fixedSide: string('IN', 'OUT'),
    priceIn: AmountCodec,
    priceOut: AmountCodec,
    carrier: optional(ProviderCodec),
    pricing: object({
        localPriceRate: decimal,
        fee: decimal,
    }),
})

// a union whose variants differ in tuple arity
const FulfilmentCodec = discriminatedUnion('type', [
    object({
        type: string('SINGLE_LEG'),
        legs: list(StepCodec),
    }),
    object({
        type: string('MULTI_LEG'),
        legs: list(StepCodec, StepCodec),
    }),
])

const AdoptionCodec = itemOf(
    object({
        TAG: string('ADOPTION'),
        adoptionId: string,
        customerId: string,
        displayPrice: decimal,
        currentLegIndex: number,
        fulfilment: FulfilmentCodec,
    }),
)

// ── fixtures ─────────────────────────────────────────────────────────
const cashIn: Charge = {
    chargeType: 'FIXED',
    value: '100',
    tender: {
        tenderType: 'CASH',
        tender: 'AKC',
        cardId: 'CASH',
        cardDetailId: 'pd1',
    },
}

const creditOut: Charge = {
    chargeType: 'AUCTION',
    expected: '2.5',
    reservePrice: '2.4',
    tolerancePercent: '0.01',
    tender: { tenderType: 'STORE_CREDIT', tender: 'STORE-CREDIT-01' },
}

const pickupLeg: Leg = {
    legType: 'CASH_TO_CREDIT',
    fixedSide: 'IN',
    priceIn: cashIn,
    priceOut: creditOut,
    carrier: {
        carrierId: 'PICKUP',
        traits: { type: 'walkin', duration: '30' },
    },
    pricing: { localPriceRate: '40', fee: '0.5' },
}

const acmeLeg: Leg = {
    legType: 'CREDIT_TO_CASH',
    fixedSide: 'OUT',
    priceIn: creditOut,
    priceOut: cashIn,
    carrier: {
        carrierId: 'ACME',
        carrierRefId: 'q1',
        traits: { type: 'scheduled', duration: '60' },
    },
    pricing: { localPriceRate: '41', fee: '0.6' },
}

const single: Adoption = {
    TAG: 'ADOPTION',
    adoptionId: 'q1',
    customerId: 'u1',
    displayPrice: '40',
    currentLegIndex: 0,
    fulfilment: { type: 'SINGLE_LEG', legs: [pickupLeg] },
}

const multi: Adoption = {
    ...single,
    fulfilment: { type: 'MULTI_LEG', legs: [pickupLeg, acmeLeg] },
}

/**
 * What a codec that a term denotes holds at run time. The type of `codecOfTerm` promises the pair
 * and no more, so the one cast of this file reads the capabilities that the term decides.
 */
type Denoted = AnyCodec & {
    (...allowed: never[]): AnyCodec
    readonly set: (...allowed: never[]) => AnyCodec
    readonly spec: Record<string, Denoted | undefined>
}

const denoted = (term: Term): Denoted => codecOfTerm(term) as unknown as Denoted

const bytes = new Uint8Array([1])

const values: { readonly [K in AttributeName]: unknown } = {
    S: 's',
    N: '1',
    B: bytes,
    SS: ['a'],
    NS: ['1'],
    BS: [bytes],
    M: { a: { S: 'x' } },
    L: [{ S: 'x' }],
    BOOL: true,
    NULL: true,
}

const isTag = (v: string): v is `t-${string}` => v.startsWith('t-')

describe('nested variant codecs', () => {
    it('nests as M all the way down', () => {
        const item = AdoptionCodec.unsafeEncode(single)
        const leg = item.fulfilment?.M?.legs?.L?.[0]
        expect(leg?.M?.priceIn?.M?.chargeType).toEqual({ S: 'FIXED' })
        expect(leg?.M?.priceIn?.M?.tender?.M?.tenderType).toEqual({ S: 'CASH' })
        expect(leg?.M?.priceIn?.M?.tender?.M?.cardDetailId).toEqual({
            S: 'pd1',
        })
        expect(leg?.M?.carrier?.M?.traits?.M?.type).toEqual({ S: 'walkin' })
    })

    it('keeps each nested union on its own variant', () => {
        const item = AdoptionCodec.unsafeEncode(multi)
        const [first, second] = item.fulfilment?.M?.legs?.L ?? []
        // PICKUP has no carrierRefId; ACME does
        expect(first?.M?.carrier?.M).not.toHaveProperty('carrierRefId')
        expect(second?.M?.carrier?.M?.carrierRefId).toEqual({ S: 'q1' })
        // FIXED has `value`; AUCTION has `reservePrice`
        expect(first?.M?.priceIn?.M).toHaveProperty('value')
        expect(first?.M?.priceOut?.M).toHaveProperty('reservePrice')
    })

    it('refuses a legs whose arity is wrong for its variant', () => {
        const item = AdoptionCodec.unsafeEncode(multi)
        const truncated = {
            ...item,
            fulfilment: {
                M: {
                    ...item.fulfilment?.M,
                    legs: { L: [item.fulfilment?.M?.legs?.L?.[0]] },
                },
            },
        }
        expect(() => AdoptionCodec.unsafeDecode(truncated as never)).toThrow(
            CodecError,
        )
    })

    it('refuses a nested union whose discriminator names no variant', () => {
        const item = AdoptionCodec.unsafeEncode(single)
        const rogue = {
            ...item,
            fulfilment: {
                M: {
                    ...item.fulfilment?.M,
                    legs: {
                        L: [
                            {
                                M: {
                                    ...item.fulfilment?.M?.legs?.L?.[0]?.M,
                                    carrier: {
                                        M: { carrierId: { S: 'NOPE' } },
                                    },
                                },
                            },
                        ],
                    },
                },
            },
        }
        expect(() => AdoptionCodec.unsafeDecode(rogue as never)).toThrow(
            CodecError,
        )
    })

    it('patches the top level without touching the nest', () => {
        expect(
            item(partial(AdoptionCodec)).unsafeEncode({ currentLegIndex: 1 }),
        ).toEqual({
            currentLegIndex: { N: '1' },
        })
    })
})

describe('the law, over generated values', () => {
    it('decode ∘ encode = id for AdoptionCodec', () => {
        checkRoundTrip(AdoptionCodec, { count: 300, seed: 20260826 })
    })

    it('and the three encode paths agree, through every level of nesting', () => {
        checkEncodePaths(AdoptionCodec, { count: 200, seed: 20260826 })
    })
})

describe('a constant is the codec that its own term denotes', () => {
    it('gives the constant for the term of the constant, for each base', () => {
        expect(codecOfTerm(string.def)).toBe(string)
        expect(codecOfTerm(number.def)).toBe(number)
        expect(codecOfTerm(decimal.def)).toBe(decimal)
        expect(codecOfTerm(boolean.def)).toBe(boolean)
        expect(codecOfTerm(binary.def)).toBe(binary)
        expect(codecOfTerm(dynamoNumber.def)).toBe(dynamoNumber)
    })
})

describe('a term that is equal to the term of a base denotes a codec with the capabilities of the base', () => {
    it('takes the literal call at each base, as the constant does', () => {
        // the codecs write the same attribute: two `decimal` calls build two converters, so the
        // terms are compared by what they write
        const writes = (made: AnyCodec, written: AnyCodec, value: unknown) =>
            expect(made.unsafeEncode(value as never)).toEqual(
                written.unsafeEncode(value as never),
            )
        writes(
            denoted({ kind: 'prim', base: 'string' })('REX' as never),
            string('REX'),
            'REX',
        )
        writes(
            denoted({ kind: 'prim', base: 'boolean' })(true as never),
            boolean(true),
            true,
        )
        writes(
            denoted({ ...decimal.def })('1.5' as never),
            decimal('1.5'),
            '1.5',
        )
        writes(denoted({ ...number.def })(5 as never), number(5), 5)
    })

    it('takes the set of the base and the set of a literal at the base, and boolean has none', () => {
        const text = denoted({ kind: 'prim', base: 'string' })
        expect(sameTerm(set(text).def, set(string).def)).toBe(true)
        expect(
            sameTerm(
                set(text('REX' as never, 'FLUFFY' as never)).def,
                set(string('REX', 'FLUFFY')).def,
            ),
        ).toBe(true)
        expect(() => set(denoted({ kind: 'prim', base: 'boolean' }))).toThrow(
            CodecError,
        )
    })

    it('takes the set of a refinement over any term', () => {
        const named = refine(
            string,
            (value): value is string => value.length > 0,
        )
        const built = denoted({ ...named.def })
        expect(built).not.toBe(named)
        expect(sameTerm(set(built).def, set(named).def)).toBe(true)
    })
})

describe('the slots of an object that a term denotes are the codecs that the caller wrote', () => {
    it('holds the constant at a member that the term names as a base', () => {
        const pet = denoted({ ...object({ name: string }).def })
        expect(pet.spec.name).toBe(string)
    })

    it('holds that codec in the spec of a meet', () => {
        const both = meet(object({ name: string }), object({ chip: string }))
        expect(both.spec.name).toBe(string)
        expect(item(both).spec.chip('A').def).toEqual(string('A').def)
    })

    it('holds that codec in the spec of each option of the item of a union', () => {
        const pets = union([
            object({ name: string, kind: string('DOG') }),
            object({ owner: string, kind: string('CAT') }),
        ])
        expect(item(pets).spec[0]?.name).toBe(string)
        expect(item(pets).spec[1]?.owner).toBe(string)
    })

    it('holds that codec in the spec of the item of an extraction', () => {
        const pets = union([
            object({ name: string, kind: string('DOG') }),
            object({ owner: string, kind: string('CAT') }),
        ])
        const dogs = extract(pets, object({ kind: string('DOG') }))
        expect(item(dogs).spec[0]?.name).toBe(string)
    })
})

describe('what the term does not decide', () => {
    /**
     * `opaque(policy)` chooses one of three codecs by the policy, and the canonical term holds no
     * policy: the terms of the two numeric policies are other terms (a `held` with its own `via`).
     * A call on the canonical term would read a fact that the term lacks, so the term denotes a
     * codec with no call, and only the constant `opaque` has one.
     */
    it('gives no call to the canonical opaque term, and the constant has one', () => {
        expect(typeof opaque).toBe('function')
        expect(typeof codecOfTerm({ kind: 'opaq' })).toBe('object')
    })
})

describe('an attribute carries its value under the named member only', () => {
    for (const name of Object.keys(values) as AttributeName[]) {
        it(`writes ${name} as one property named ${name}`, () => {
            const written = carrying(name, values[name] as never)
            expect(Object.keys(written)).toEqual([name])
            expect(written).toEqual({ [name]: values[name] })
        })
    }

    it('throws, naming the member, for a name that is no member', () => {
        expect(() => carrying('X' as never, 'x' as never)).toThrow(
            /'X' is no member of an attribute/,
        )
    })
})

describe('the member a codec writes', () => {
    /**
     * **`number` writes `N`, and the Lean corpus structurally cannot say so.**
     *
     * `src/codec/lean/lean.ts` refuses every numeric *value*: `Double` is an axiom with no closed terms, so
     * `Value.num` is unconstructible and no positive vector at `number` can be stated. The term is
     * emittable — `Term.number` appears in the refusal cross product and in the separation pairs —
     * and only the value side is blocked, which is enough to block the vector.
     *
     * So this is one of exactly **two** members the corpus cannot pin, and the member is read off
     * the attribute rather than off a reader, which is the only instrument left.
     *
     * A trap for whoever tries to close it by adding a vector: `scalar_number` is already a
     * twenty-seventh codec, added by hand at three sites in `lean.spec.ts` with no value. Putting
     * it in `sampleVectors` would list it twice and move the pair count from 351 to 378, taking
     * the separation and refusal counts with it.
     */
    it('is `N` for `number`, which no vector in the corpus can state', () => {
        expect(memberOf(number.unsafeEncode(1))).toBe('N')
    })

    /** …and for a numeric literal, refused one level up at `GroundKind.number`'s carrier. */
    it('is `N` for a numeric literal, refused at the same axiom', () => {
        expect(memberOf(number(0, 1).unsafeEncode(1))).toBe('N')
    })

    /** What the set builder reads, and the reason a codec has to be able to say it at all. */
    it('is what lets a refined scalar still be a set element', () => {
        expect(() => set(refine(string, isTag))).not.toThrow()
        // @ts-expect-error `nullable` writes no single member, so the type declines the element
        expect(() => set(refine(nullable(string), isTag))).toThrow(CodecError)
    })
})

describe('the variants of a tagged codec decide a constant that they all state', () => {
    /**
     * A constant that an adapter puts back is a new object at each read, so the variants state one
     * constant where their two objects print the same. A single codec decides it, and the variants
     * decide it as well. The variants share one codec, because a key attribute has one codec and two
     * codecs that write the same text are refused.
     */
    it('on an adapter that gives a new object at each read, so keyUpdates asks for no component of it', () => {
        const adoptedOn = held(string('2026-01-01'), z.date(), {
            encode: (day: Date) =>
                day.toISOString().slice(0, 10) as '2026-01-01',
            decode: (text: string) => new Date(text),
        })
        const Pets = tableEntry<
            | { kind: 'DOG'; adoptedOn: Date; petId: string }
            | { kind: 'CAT'; adoptedOn: Date; petId: string }
        >()(
            { PK: ['adoptedOn', 'petId'] },
            {
                codec: item(
                    discriminatedUnion('kind', [
                        object({
                            kind: string('DOG'),
                            adoptedOn,
                            petId: string,
                        }),
                        object({
                            kind: string('CAT'),
                            adoptedOn,
                            petId: string,
                        }),
                    ]),
                ),
            },
        )
        const patch = Pets.unsafeKeyUpdates({ petId: 'p1' })
        expect(Object.keys(patch.set)).toEqual(['PK'])
    })

    it('decides a constant for a required literal, and none under any mark or refinement', () => {
        fc.assert(
            fc.property(fc.string({ minLength: 1 }), (v) => {
                const lit = string(v)
                expect(constantOf(fieldOf(lit))).toBe(v)
                expect(constantOf(fieldOf(optional(lit)))).toBeUndefined()
                expect(constantOf(fieldOf(undefinable(lit)))).toBeUndefined()
                const refined = refine(lit, (x): x is string => x === v)
                expect(constantOf(fieldOf(refined))).toBeUndefined()
            }),
        )
    })
})

describe('Composing codecs without naming every piece', () => {
    type Tender = { kind: 'CASH'; code: string } | { kind: 'PET'; coat: string }

    type Leg = { n: number }

    type Adoption = {
        id: string
        tender: Tender
        items: readonly Leg[]
        legs: readonly [Leg, Leg]
        tags: Readonly<Record<string, Leg>>
        maybe?: { m: string }
        untagged: { a: string } | { b: number }
    }

    /** Every piece built where it is used. */
    const Adoption = itemOf(
        object({
            id: string,
            tender: discriminatedUnion('kind', [
                object({ kind: string('CASH'), code: string }),
                object({ kind: string('PET'), coat: string }),
            ]),
            items: array(object({ n: number })),
            legs: list(object({ n: number }), object({ n: number })),
            tags: object([string, optional(object({ n: number }))]),
            maybe: optional(object({ m: string })),
            untagged: union([object({ a: string }), object({ b: number })]),
        }),
    )

    const adoption: Adoption = {
        id: 'q1',
        tender: { kind: 'CASH', code: 'AKC' },
        items: [{ n: 1 }],
        legs: [{ n: 1 }, { n: 2 }],
        tags: { first: { n: 3 } },
        untagged: { b: 7 },
    }

    describe('a codec used where an attribute codec is expected', () => {
        it('nests with nothing said about nesting', () => {
            const item = Adoption.unsafeEncode(adoption)
            expect(item.tender).toEqual({
                M: { kind: { S: 'CASH' }, code: { S: 'AKC' } },
            })
            expect(item.items).toEqual({ L: [{ M: { n: { N: '1' } } }] })
            expect(item.legs).toEqual({
                L: [{ M: { n: { N: '1' } } }, { M: { n: { N: '2' } } }],
            })
            expect(item.tags).toEqual({
                M: { first: { M: { n: { N: '3' } } } },
            })
            expect(item.untagged).toEqual({ M: { b: { N: '7' } } })
        })

        it('round-trips, so nesting is not the only thing that survives', () => {
            expect(
                Adoption.unsafeDecode(Adoption.unsafeEncode(adoption)),
            ).toEqual(adoption)
        })

        it('reaches a path through a piece that was never named', () => {
            expect(pathBuilder<Adoption>().tender.code.toString()).toBe(
                'tender.code',
            )
            expect(path(at(Adoption, ['legs', 1, 'n']))).toBe('legs[1].n')
            expect(at(Adoption, ['legs', 0, 'n']).unsafeEncode(4)).toEqual({
                N: '4',
            })
        })

        it('still accepts the explicit form, which is the same codec', () => {
            const Leg = object({ n: number })
            const short = itemOf(object({ leg: object({ n: number }) }))
            const explicit = itemOf(object({ leg: Leg }))
            expect(short.def).toEqual(explicit.def)
            expect(short.unsafeEncode({ leg: { n: 1 } })).toEqual({
                leg: { M: { n: { N: '1' } } },
            })
            expect(explicit.unsafeEncode({ leg: { n: 1 } })).toEqual(
                short.unsafeEncode({ leg: { n: 1 } }),
            )
        })

        it('nests inside a map, which takes them too', () => {
            const Wrapped = object({ inner: object({ n: number }) })
            expect(Wrapped.unsafeEncode({ inner: { n: 9 } })).toEqual({
                M: { inner: { M: { n: { N: '9' } } } },
            })
        })
    })
})
