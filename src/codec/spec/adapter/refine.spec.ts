/**
 * Generating values for a refined codec, and saying when that goes badly.
 *
 * `refine` takes a predicate, which is what a brand *is*. Generation is a different concern: it only
 * matters when a property run happens, so demanding an example beside every predicate would tax
 * every declaration for something most of them never reach. The search filters the inner codec's
 * values instead — and reports when that thins a run enough to matter.
 */
import { describe, expect, it, vi } from 'vitest'
import {
    array,
    CodecError,
    decimal,
    item,
    object,
    refine,
    string,
} from '../../codec'
import { failed } from '../../result'
import { checkRoundTrip, rngFrom } from '../../testing'

declare const brand: unique symbol
type Brand<T, B> = T & { [brand]: B }
type SequenceValue = Brand<string, 'sequence'>
type Uuid = Brand<string, 'uuid'>

const isSequence = (v: string): v is SequenceValue =>
    Number.isInteger(Number(v)) && Number(v) >= 0
const isUuid = (v: string): v is Uuid => /^[0-9a-f]{8}-/.test(v)

describe('a predicate the inner codec rarely satisfies', () => {
    it('reports the rate rather than thinning the run in silence', () => {
        const thin: [string, number][] = []
        const sequence = refine(decimal, isSequence, {
            describe: 'a sequence',
            onThinSearch: (what, rate) => thin.push([what, rate]),
        })
        const Entity = item(object({ sequence }))

        checkRoundTrip(Entity, { count: 100, seed: 1 })

        expect(thin).toHaveLength(1)
        const [what, rate] = thin[0] as [string, number]
        expect(what).toBe('a sequence')
        // `decimal` yields fractions and negatives, so under half survive
        expect(rate).toBeLessThan(0.5)
    })

    it('says it once, not once per generated value', () => {
        const thin: string[] = []
        const sequence = refine(decimal, isSequence, {
            describe: 'a sequence',
            onThinSearch: (what) => thin.push(what),
        })
        checkRoundTrip(item(object({ sequence })), {
            count: 300,
            seed: 2,
        })
        expect(thin).toEqual(['a sequence'])
    })

    it('reports a thin search to the callback alone, never to the console as well', () => {
        const thin: string[] = []
        const warn = vi
            .spyOn(console, 'warn')
            .mockImplementation(() => undefined)
        const sequence = refine(decimal, isSequence, {
            describe: 'a sequence',
            onThinSearch: (what) => {
                thin.push(what)
            },
        })
        checkRoundTrip(item(object({ sequence })), { count: 100, seed: 1 })
        const warnings = warn.mock.calls.length
        warn.mockRestore()
        expect(thin).toEqual(['a sequence'])
        expect(warnings).toBe(0)
    })

    it('warns on the console once when no callback is given', () => {
        const warn = vi
            .spyOn(console, 'warn')
            .mockImplementation(() => undefined)
        const sequence = refine(decimal, isSequence, { describe: 'a sequence' })
        checkRoundTrip(item(object({ sequence })), { count: 300, seed: 2 })
        const warnings = warn.mock.calls.length
        warn.mockRestore()
        expect(warnings).toBe(1)
    })

    it('says nothing when the search is healthy', () => {
        const thin: string[] = []
        const anything = refine(
            string,
            (_v): _v is Brand<string, 'any'> => true,
            {
                describe: 'anything',
                onThinSearch: (what) => thin.push(what),
            },
        )
        checkRoundTrip(item(object({ v: anything })), {
            count: 200,
            seed: 3,
        })
        expect(thin).toEqual([])
    })

    it('says nothing when an arbitrary was given, because nothing is filtered', () => {
        const thin: string[] = []
        const pick = (rng: () => number) =>
            (['0', '1', '42'] as SequenceValue[])[
                Math.floor(rng() * 3)
            ] as SequenceValue
        const sequence = refine(decimal, isSequence, {
            describe: 'a sequence',
            arbitrary: pick,
            onThinSearch: (what) => thin.push(what),
        })
        checkRoundTrip(item(object({ sequence })), {
            count: 200,
            seed: 4,
        })
        expect(thin).toEqual([])
    })
})

describe('a predicate the inner codec never satisfies', () => {
    it('still fails, because there is nothing to thin', () => {
        const uuid = refine(string, isUuid, { describe: 'a uuid' })
        expect(() =>
            checkRoundTrip(item(object({ id: uuid })), {
                count: 10,
            }),
        ).toThrow(CodecError)
    })
})

describe('the search is only reached from an arbitrary', () => {
    it('never runs while encoding or decoding', () => {
        const thin: string[] = []
        const sequence = refine(decimal, isSequence, {
            describe: 'a sequence',
            onThinSearch: (what) => thin.push(what),
        })
        const Entity = item(object({ sequence }))

        const value = { sequence: '7' as SequenceValue }
        for (let i = 0; i < 500; i++) {
            Entity.unsafeDecode(Entity.unsafeEncode(value))
        }
        expect(thin).toEqual([])
        expect(rngFrom(1)()).toBeGreaterThanOrEqual(0)
    })
})

describe('a refused value is a failure the caller receives, never a throw', () => {
    /**
     * A caller can hand `encode` a value past its type, and the closure's message names the
     * value. `JSON.stringify` throws a `TypeError` on a `bigint`, so the message itself threw, and
     * the refusal reached the caller as an exception rather than as a `CodecError`.
     */
    it('refuses a bigint with a CodecError that names it', () => {
        // no base admits a bigint, so the refusal is the one of the base, which names the value
        const uuid = refine(string, isUuid, { describe: 'a uuid' })
        const out = uuid.encode(10n as never)
        expect(out).toBeInstanceOf(CodecError)
        expect(String(out)).toContain('10')
    })
})

describe('a refinement refuses a write that its predicate refuses, as it refuses the read', () => {
    it('refuses a value that the predicate refuses on encode, and writes a value that the predicate accepts', () => {
        type Rex = Brand<string, 'rex'>
        const isRex = (v: string): v is Rex => v === 'Rex'
        const PetName = refine(string, isRex, { describe: 'the name Rex' })
        const refused = PetName.encode('Tom' as Rex)
        expect(refused).toBeInstanceOf(CodecError)
        expect(refused instanceof CodecError && refused.kind).toBe('refused')
        expect(PetName.encode('Rex' as Rex)).toEqual({ S: 'Rex' })
        expect(PetName.decode({ S: 'Tom' })).toBeInstanceOf(CodecError)
    })
})

describe('a refinement reads its predicate as true or false only', () => {
    it('refuses a value that the predicate answers with a falsy number, and keeps the value that it answers with a truthy one', () => {
        const named = ((text: string) => text.length) as unknown as (
            text: string,
        ) => text is string
        const PetName = refine(string, named, { describe: 'a name' })
        expect(PetName.decode({ S: 'Rex' })).toBe('Rex')
        expect(PetName.decode({ S: '' })).toBeInstanceOf(CodecError)
        expect(PetName.encode('Rex')).toEqual({ S: 'Rex' })
    })
})

describe('a refused write inside a refinement names the attribute that refused', () => {
    it('gives the path of the base on the write, as on the read', () => {
        const Owner = refine(
            object({ name: string, pets: array(string) }),
            (v): v is typeof v => v.pets.length > 0,
            { describe: 'an owner with a pet' },
        )
        const Store = item(object({ owner: Owner }))
        const wrote = Store.encode({
            owner: { name: 'Ann', pets: [7 as never] },
        })
        expect(failed(wrote) && wrote.path).toEqual(['owner', 'pets', 0])
        const read = Store.decode({
            owner: { M: { name: { S: 'Ann' }, pets: { L: [{ N: '7' }] } } },
        } as never)
        expect(failed(read) && read.path).toEqual(['owner', 'pets', 0])
    })
})
