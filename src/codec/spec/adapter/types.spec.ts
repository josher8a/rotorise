/**
 * `opaque.Encode` and `opaque.Decode` against `encodeUnknown` and `decodeUnknown`, branch for branch.
 *
 * Each case asserts the type with `attest` and the runtime with an encode. A refusal is checked the
 * same way: the type is an `ErrorMessage`, and the function returns a `CodecError`.
 */
import { attest } from '@ark/attest'
import { describe, expect, it } from 'vitest'
import type { ErrorMessage } from '../../../utils'
import type {
    AttributeValue,
    B,
    BOOL,
    BS,
    L,
    M,
    N,
    NS,
    NULL,
    S,
    SS,
} from '../../attribute'
import { DynamoNumber } from '../../attribute'
import type { AttributeCodec } from '../../codec'
import { failed, opaque, orThrow } from '../../codec'
import type { native } from '../../native'

/**
 * That it refuses, rather than the words it refuses with.
 *
 * The reason text is documentation and will be reworded; being a refusal at all is the contract, and
 * the runtime half below checks the wording where it matters.
 */
type Refuses<T> = [T] extends [ErrorMessage<string>] ? true : false

const wrote = (value: unknown) => opaque('lossy').encode(value)
const refused = (value: unknown, codec: AttributeCodec<unknown> = opaque) => {
    const out = codec.encode(value)
    return failed(out) ? out.reason : undefined
}

describe('what opaque writes, as a type and as a function', () => {
    it('on the scalars it carries', () => {
        attest<[opaque.Encode<null>], [NULL]>()
        attest<[opaque.Encode<string>], [S]>()
        attest<[opaque.Encode<boolean>], [BOOL]>()
        attest<[opaque.Encode<Uint8Array>], [B]>()

        expect(wrote(null)).toEqual({ NULL: true })
        expect(wrote('a')).toEqual({ S: 'a' })
        expect(wrote(true)).toEqual({ BOOL: true })
        expect(wrote(Uint8Array.from([1]))).toEqual({ B: Uint8Array.from([1]) })
    })

    it('on a DynamoNumber, which the canonical codec holds exactly', () => {
        attest<[opaque.Encode<DynamoNumber>], [N]>()
        expect(opaque.encode(orThrow(DynamoNumber.from('1.50')))).toEqual({
            N: '1.5',
        })
    })

    it('on a JS number, only once a policy says what to do with N', () => {
        attest<[opaque.Encode<number, 'lossy'>], [N]>()
        expect(wrote(1.5)).toEqual({ N: '1.5' })

        // the canonical codec refuses a float, and names the exact carrier and the policy
        attest<[Refuses<opaque.Encode<number>>], [true]>()
        expect(refused(1.5)).toMatch(/`DynamoNumber`.*opaque\('lossy'\)/)
        // and the refusing policy refuses it as before it was a `held`
        attest<[Refuses<opaque.Encode<number, 'refuse'>>], [true]>()
        expect(refused(1.5, opaque('refuse'))).toMatch(
            /a number cannot be stored/,
        )
    })

    it('on the sets it carries, and the one it does not', () => {
        attest<[opaque.Encode<ReadonlySet<string>>], [SS]>()
        attest<[opaque.Encode<ReadonlySet<Uint8Array>>], [BS]>()
        expect(wrote(new Set(['b', 'a']))).toEqual({ SS: ['a', 'b'] })

        // the canonical codec writes a set of `DynamoNumber`s as the `NS` it reads back
        attest<[opaque.Encode<ReadonlySet<DynamoNumber>>], [NS]>()
        expect(
            opaque.encode(
                new Set([
                    orThrow(DynamoNumber.from('2')),
                    orThrow(DynamoNumber.from('1')),
                ]),
            ),
        ).toEqual({ NS: ['1', '2'] })
        // a set of JS numbers has no member, and the policies write no `NS` at all
        attest<[Refuses<opaque.Encode<ReadonlySet<number>>>], [true]>()
        attest<[Refuses<opaque.Encode<ReadonlySet<number>, 'lossy'>>], [true]>()
        expect(refused(new Set([1, 2]))).toMatch(/each holds one kind/)
        expect(refused(new Set([1, 2]), opaque('lossy'))).toMatch(
            /a set of numbers cannot be stored/,
        )
    })

    it('on a bigint and a Map, which decode back as something else', () => {
        attest<[Refuses<opaque.Encode<bigint>>], [true]>()
        expect(refused(1n)).toMatch(/a bigint cannot be stored/)
        expect(refused(new Map([['a', 1]]))).toMatch(/a Map cannot be stored/)
    })

    it('on a list, and on a list of something refused', () => {
        attest<[opaque.Encode<readonly string[]>], [L<S>]>()
        expect(wrote(['a'])).toEqual({ L: [{ S: 'a' }] })

        // the refusal is the answer, rather than something buried inside an `L`
        attest<
            [opaque.Encode<readonly bigint[]>],
            [
                ErrorMessage<'[opaque] a bigint writes `N` and reads back as a `DynamoNumber`, so `1n` would not come back as `1n`. Pass `DynamoNumber.from(value.toString())`'>,
            ]
        >()
        attest<
            [opaque.Encode<readonly bigint[], 'lossy'>],
            [
                ErrorMessage<'[opaque] a bigint shares `N` with `number` and decodes as one, so `1n` would come back as `1`. Use `decimal` and pass `value.toString()`'>,
            ]
        >()
        expect(refused([1n])).toMatch(/a bigint cannot be stored/)
        expect(refused([1n], opaque('lossy'))).toMatch(/come back as `1`/)
    })

    it('on a plain object, nested', () => {
        type Row = { id: string; note?: string; inner: { at: string } }
        attest<
            [opaque.ItemEncode<Row>],
            [{ id: S; inner: M<{ at: S }>; note?: S }]
        >()
        attest<
            [opaque.Encode<Row>],
            [M<{ id: S; inner: M<{ at: S }>; note?: S }>]
        >()

        expect(wrote({ id: 'i', inner: { at: 'now' } })).toEqual({
            M: { id: { S: 'i' }, inner: { M: { at: { S: 'now' } } } },
        })
    })

    it('carries a refused attribute out of the object containing it', () => {
        attest<[Refuses<opaque.Encode<{ id: string; big: bigint }>>], [true]>()
        expect(refused({ id: 'i', big: 1n })).toMatch(/a bigint cannot be/)
    })

    /**
     * The one place the type is more permissive than the function, said out loud.
     *
     * A class instance is refused at runtime by reading the prototype, which no type can do. `Date`
     * is named because the runtime's own message names it, but an arbitrary instance is described as
     * a map where `encode` refuses it.
     */
    it('refuses a Date in both, and an arbitrary instance only at runtime', () => {
        attest<[Refuses<opaque.Encode<Date>>], [true]>()
        expect(refused(new Date(0))).toMatch(/cannot be stored/)

        class Thing {
            constructor(readonly id: string) {}
        }
        // described as a map, because the type cannot see the prototype
        attest<[opaque.Encode<Thing>], [M<{ id: S }>]>()
        // ...and refused all the same when it runs
        expect(refused(new Thing('t'))).toMatch(/an instance of Thing/)
    })
})

/**
 * One entry point, its only parameter optional — the shape {@link native} takes.
 *
 * `opaque` is the canonical codec, and a call chooses a numeric policy. The policy is the one knob
 * it has, so unlike `native` it is *fully* reflected in the type: `Encode<DynamoNumber>` is `N`,
 * `Encode<number>` is a refusal, and `Encode<number, 'lossy'>` is `N`.
 */
describe('opaque is one codec and one optional policy', () => {
    it('is the canonical codec without being called, which refuses a float', () => {
        expect(failed(opaque.encode(1))).toBe(true)
        attest<[Refuses<opaque.Encode<number>>], [true]>()
        attest<[opaque.Decode<N>], [DynamoNumber]>()
    })

    it('takes the other policy as an argument', () => {
        expect(opaque('lossy').encode(1.5)).toEqual({ N: '1.5' })
        attest<[opaque.Encode<number, 'lossy'>], [N]>()
    })
})

/**
 * What opaque reads back, as a type and as a function — the other direction.
 *
 * Each case asserts both, because the value this type has is that it says what `decodeUnknown` does,
 * and `decodeUnknown` is not the SDK's function. The three places they differ are asserted against
 * {@link native.Decode} directly, so the divergence is recorded rather than described.
 */
describe('what opaque reads back, as a type and as a function', () => {
    const read = (
        attribute: AttributeValue,
        numbers: opaque.Numbers = 'refuse',
    ) => {
        const out = opaque(numbers).decode(attribute)
        return failed(out) ? 'refused' : out
    }

    it('reads NULL, S, BOOL and B back as null, string, boolean and Uint8Array, in the type and at run time', () => {
        attest<[opaque.Decode<NULL>], [null]>()
        attest<[opaque.Decode<S>], [string]>()
        attest<[opaque.Decode<BOOL>], [boolean]>()
        attest<[opaque.Decode<B>], [Uint8Array]>()

        expect(read({ NULL: true })).toBe(null)
        expect(read({ S: 'a' })).toBe('a')
        expect(read({ BOOL: true })).toBe(true)
        expect(read({ B: Uint8Array.from([1]) })).toEqual(Uint8Array.from([1]))
    })

    it('on an N, which is a DynamoNumber, a float under lossy, and a refusal under refuse', () => {
        attest<[opaque.Decode<N>], [DynamoNumber]>()
        attest<[Refuses<opaque.Decode<N, 'refuse'>>], [true]>()
        attest<[opaque.Decode<N, 'lossy'>], [number]>()

        expect(opaque.decode({ N: '1.5' })).toEqual(
            orThrow(DynamoNumber.from('1.5')),
        )
        expect(read({ N: '1.5' })).toBe('refused')
        expect(read({ N: '1.5' }, 'lossy')).toBe(1.5)
    })

    /** Every native set comes back as a `Set`, which is not what `set(...)` decodes to. */
    it('on the three native sets', () => {
        attest<[opaque.Decode<SS>], [Set<string>]>()
        attest<[opaque.Decode<BS>], [Set<Uint8Array>]>()

        expect(read({ SS: ['a', 'b'] })).toEqual(new Set(['a', 'b']))
    })

    it('on a list and a map, nested', () => {
        attest<[opaque.Decode<L<S>>], [string[]]>()
        attest<
            [opaque.ItemDecode<{ id: S; inner: M<{ at: S }> }>],
            [{ id: string; inner: { at: string } }]
        >()

        expect(read({ L: [{ S: 'a' }] })).toEqual(['a'])
        expect(read({ M: { id: { S: 'i' } } })).toEqual({ id: 'i' })
    })

    it('carries a refused member out of the collection holding it', () => {
        attest<[Refuses<opaque.Decode<L<N>, 'refuse'>>], [true]>()
        attest<[Refuses<opaque.Decode<M<{ big: N }>, 'refuse'>>], [true]>()

        expect(read({ L: [{ N: '1' }] })).toBe('refused')
        expect(read({ M: { big: { N: '1' } } })).toBe('refused')
    })

    it('keeps an optional attribute optional', () => {
        attest<
            [opaque.ItemDecode<{ id: S; note?: S }>],
            [{ id: string; note?: string }]
        >()
    })

    /**
     * The places this differs from the SDK's reading, asserted rather than described.
     *
     * `N` and `NS` are the ones that matter: their members are decimal strings, and nothing
     * without a schema can say which of them a JS number holds faithfully. The SDK guesses. The
     * canonical codec reads the exact `DynamoNumber`, and the refusing policy refuses.
     */
    it('differs from native.Decode where the two disagree', () => {
        attest<[native.Decode<NS>], [Set<number | bigint>]>()
        attest<[opaque.Decode<NS>], [Set<DynamoNumber>]>()
        attest<[Refuses<opaque.Decode<NS, 'refuse'>>], [true]>()

        attest<[native.Decode<N>], [number | bigint]>()
        attest<[opaque.Decode<N>], [DynamoNumber]>()
        attest<[Refuses<opaque.Decode<N, 'refuse'>>], [true]>()

        // and the runtime agrees: a stored NS is exact, or refused under a policy, never guessed
        expect(opaque.decode({ NS: ['1', '2'] })).toEqual(
            new Set([
                orThrow(DynamoNumber.from('1')),
                orThrow(DynamoNumber.from('2')),
            ]),
        )
        expect(read({ NS: ['1', '2'] })).toBe('refused')
    })
})
