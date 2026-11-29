/**
 * The carrier `N` actually has.
 *
 * `N` was carried as `string` at every surface, so the numeral predicate had to be re-checked at
 * each boundary and no type ever said it had passed. `DynamoNumber` validates once and carries the
 * result, which is what makes an unvalidated numeral unrepresentable rather than merely unlikely.
 *
 * The rules below are the ones a caller can be hurt by: that construction refuses what DynamoDB
 * refuses, that nothing rounds unless the caller asks for a JS number, and that the two equalities
 * are different questions with different answers.
 */
import * as fc from 'fast-check'
import { describe, expect, expectTypeOf, it } from 'vitest'
import { DynamoNumber, isStoredNumeral } from '../../attribute'
import { CodecError, failed, orThrow, type Result } from '../../result'

/** The carrier, where the text is known good. */
const num = (digits: string): DynamoNumber => orThrow(DynamoNumber.from(digits))

describe('construction refuses what DynamoDB refuses', () => {
    /**
     * A refusal is a value here, as it is everywhere else on this surface, and it names the text
     * that failed. Returning `undefined` would be a default standing in for an error, which is the
     * one thing a caller cannot act on.
     */
    it('refuses text that is not a numeral at all, as a Result', () => {
        const refused = DynamoNumber.from('abc')
        expect(failed(refused)).toBe(true)
        expect((refused as CodecError).message).toMatch(
            /'abc' is not a number DynamoDB stores/,
        )
        expect(failed(DynamoNumber.from(''))).toBe(true)
        expect(failed(DynamoNumber.from('1.2.3'))).toBe(true)
    })

    it('refuses a point with no digit on one side, and a second sign', () => {
        for (const text of [
            '1.',
            '-1.',
            '.5',
            '+.5',
            '1.e5',
            '--1',
            '+-1',
            '-',
        ])
            expect(failed(DynamoNumber.from(text)), text).toBe(true)
    })
})

describe('the digits are the value, so nothing rounds on the way in', () => {
    /**
     * The reason the class exists. A JS number carries about 15 significant digits and `N` carries
     * 38, so a caller who routes through `number` loses the difference silently. Routing through
     * the digits does not.
     */
    it('keeps 38 significant digits, where a JS number keeps about 15', () => {
        const exact = '12345678901234567890123456789012345678'
        expect(num(exact).toString()).toBe(exact)
        expect(String(Number(exact))).not.toBe(exact)
    })

    it('converts to a JS number only when asked, and says that it is lossy', () => {
        const exact = '12345678901234567890123456789012345678'
        const n = num(exact)
        expect(n.toString()).toBe(exact)
        expect(String(n.toNumber())).not.toBe(exact)
    })

    it('refuses a JS number the service will not store', () => {
        const refused = DynamoNumber.fromNumber(Number.NaN)
        expect(failed(refused)).toBe(true)
        expect((refused as CodecError).message).toMatch(
            /NaN is not a number DynamoDB stores/,
        )
        expect(failed(DynamoNumber.fromNumber(Number.POSITIVE_INFINITY))).toBe(
            true,
        )
        expect(failed(DynamoNumber.fromNumber(1e309))).toBe(true)
    })

    it('rounds at fromNumber because the float already has, which is the one lossy door', () => {
        expect(orThrow(DynamoNumber.fromNumber(0.1 + 0.2)).toString()).toBe(
            '0.30000000000000004',
        )
        expect(num('0.3').toString()).toBe('0.3')
    })
})

describe('the store normalises, and so does the constructor', () => {
    /**
     * The oracle is exact integer arithmetic, no JS number: `String(Number(...))` writes exponent
     * form at or above `1e21` and below `1e-6`, which the store returns for no numeral.
     */
    it('holds the one spelling the store returns, and accepts a numeral exactly when the store does', () => {
        const stat = { accepted: 0, refused: 0, zero: 0, stored: 0 }
        const zeros = fc.oneof(
            { weight: 3, arbitrary: fc.constant('') },
            fc.nat(140).map((n) => '0'.repeat(n)),
        )
        // the bounds of the store are 38 digits and the exponents 125 and -130: draw at each edge
        const length = fc.oneof(fc.constantFrom(38, 39), fc.nat(45))
        const run = fc.oneof(
            fc.constantFrom('', '1'),
            fc
                .tuple(
                    length.chain((n) =>
                        fc.array(fc.nat(9), { minLength: n, maxLength: n }),
                    ),
                    zeros,
                )
                .map(([d, z]) => d.join('') + z),
        )
        const exponent = fc.option(
            fc.oneof(
                fc.constantFrom(-131, -130, -129, 124, 125, 126),
                fc.integer({ min: -200, max: 200 }),
            ),
            { nil: null, freq: 4 },
        )
        fc.assert(
            fc.property(
                fc.constantFrom('', '-', '+'),
                run,
                run,
                exponent,
                (sign, w, f, exp) => {
                    const whole = w || '0'
                    const text = `${sign}${whole}${f && `.${f}`}${exp === null ? '' : `e${exp}`}`
                    // the value is v * 10^scale, with the trailing zeros of v moved into the scale
                    let v = BigInt(whole + f)
                    let scale = (exp ?? 0) - f.length
                    while (v !== 0n && v % 10n === 0n)
                        [v, scale] = [v / 10n, scale + 1]
                    const sig = v === 0n ? '' : String(v)
                    const point = sig.length + scale
                    const ok =
                        !sig ||
                        (sig.length <= 38 && point > -130 && point <= 126)
                    const digitsOut =
                        point <= 0
                            ? `0.${'0'.repeat(-point)}${sig}`
                            : point >= sig.length
                              ? sig.padEnd(point, '0')
                              : `${sig.slice(0, point)}.${sig.slice(point)}`
                    const stored = sig
                        ? (sign === '-' ? '-' : '') + digitsOut
                        : '0'
                    const made = DynamoNumber.from(text)
                    expect(failed(made)).toBe(!ok)
                    expect(isStoredNumeral(text)).toBe(ok && text === stored)
                    if (!ok) return void stat.refused++
                    expect(orThrow(made).toString()).toBe(stored)
                    expect(isStoredNumeral(stored)).toBe(true)
                    stat.accepted++
                    stat.zero += Number(!sig)
                    stat.stored += Number(text === stored)
                },
            ),
            { numRuns: 2000 },
        )
        // a run that decides nothing must fail, and each class of input must be reached
        expect(Math.min(...Object.values(stat))).toBeGreaterThan(10)
    })

    /**
     * The strings that the real service returned, measured in us-east-1 with a raw `PutItem` and a
     * consistent `GetItem`. The constructor must land on the same string, not only on some stored
     * spelling, because a read compares the text that the store hands back.
     */
    it('holds the string that the real store returned, for each spelling that was written', () => {
        const returned: readonly (readonly [string, string])[] = [
            ['1e5', '100000'],
            ['1E+5', '100000'],
            ['1e-130', `0.${'0'.repeat(129)}1`],
            ['1e125', `1${'0'.repeat(125)}`],
            ['9.9e125', `99${'0'.repeat(124)}`],
            ['1.0', '1'],
            ['0.10', '0.1'],
            ['-0', '0'],
            ['-0.000001', '-0.000001'],
            ['100000', '100000'],
        ]
        for (const [written, stored] of returned) {
            expect([written, num(written).toString()]).toEqual([
                written,
                stored,
            ])
        }
        // the real store refuses this write with a number overflow, and so does the constructor
        expect(failed(DynamoNumber.from('1e126'))).toBe(true)
    })
})

describe('there is one equality, because there is one spelling', () => {
    /**
     * This is what normalising at construction buys, and it is the reason to do it there rather
     * than at each use. Carrying `N` as text makes two equalities: `'1.50'` and `'1.5'` are one
     * number and two numerals, so a text carrier answers "different" where a caller means "same"
     * and needs a second comparison beside the first. There is no second question to ask here.
     */
    it('the same number is the same value, however it was spelled', () => {
        expect(num('1.50').equals(num('1.5'))).toBe(true)
        expect(num('007').equals(num('7'))).toBe(true)
        expect(num('1e5').equals(num('100000'))).toBe(true)
        expect(num('-0').equals(num('0'))).toBe(true)
    })

    it('and different numbers are still different', () => {
        expect(num('1.5').equals(num('1.6'))).toBe(false)
        expect(num('1.5').equals(num('-1.5'))).toBe(false)
    })
})

/**
 * **The type holds the stored text of a literal numeral**, so a clause at a `dynamoNumber` literal
 * compares the numerals at the type as the run time does. The type computes the text by its own
 * rules, and no checker proves that the two computations agree. So each spelling below states the
 * text once, and the type and the run time must each hold that text.
 */
describe('the type holds the text that the run time holds', () => {
    it('narrows `instanceof` to a numeral of unknown text, because the test proves no text', () => {
        const seen: unknown = orThrow(DynamoNumber.from('2'))
        if (seen instanceof DynamoNumber) {
            // @ts-expect-error a numeral of unknown text is not the numeral `1`
            const one: DynamoNumber<'1'> = seen
            expect(one.digits).toBe('2')
        }
    })

    /** `text` must be the literal text of the type, and the text of the run time. */
    const holds = <S extends string>(
        held: Result<DynamoNumber<S>>,
        text: string extends S ? never : NoInfer<S>,
    ): void => {
        expect(orThrow(held).digits).toBe(text)
    }

    it('drops the sign `+`, the leading zeros, and the trailing zeros, as the run time does', () => {
        holds(DynamoNumber.from('1'), '1')
        holds(DynamoNumber.from('+1'), '1')
        holds(DynamoNumber.from('-1'), '-1')
        holds(DynamoNumber.from('01'), '1')
        holds(DynamoNumber.from('001'), '1')
        holds(DynamoNumber.from('1.0'), '1')
        holds(DynamoNumber.from('1.50'), '1.5')
        holds(DynamoNumber.from('-1.50'), '-1.5')
        holds(DynamoNumber.from('0.5'), '0.5')
        holds(DynamoNumber.from('00.05'), '0.05')
        holds(DynamoNumber.from('2.5'), '2.5')
        holds(DynamoNumber.from('10'), '10')
        holds(DynamoNumber.from('100'), '100')
        holds(DynamoNumber.from('1000.000'), '1000')
        holds(DynamoNumber.from('-007.700'), '-7.7')
        holds(DynamoNumber.from('123.456'), '123.456')
        holds(DynamoNumber.from('0.000001'), '0.000001')
        holds(
            DynamoNumber.from('12345678901234567890123456789012345678'),
            '12345678901234567890123456789012345678',
        )
    })

    it('holds one spelling of zero, as the run time does', () => {
        holds(DynamoNumber.from('0'), '0')
        holds(DynamoNumber.from('-0'), '0')
        holds(DynamoNumber.from('+0'), '0')
        holds(DynamoNumber.from('00'), '0')
        holds(DynamoNumber.from('0.0'), '0')
        holds(DynamoNumber.from('-0.0'), '0')
        holds(DynamoNumber.from('000.000'), '0')
    })

    /**
     * The type does not shift the point by an exponent, and reads no text that is no literal. There
     * it holds `string`, so a clause at such a numeral keeps every member that the run time can keep.
     */
    it('holds `string` where the type does not compute the text', () => {
        const spelled: string = '1.50'
        expectTypeOf(num(spelled).digits).toEqualTypeOf<string>()
        expectTypeOf(
            orThrow(DynamoNumber.from('1e5')).digits,
        ).toEqualTypeOf<string>()
        expectTypeOf(
            orThrow(DynamoNumber.from('-2.5e-3')).digits,
        ).toEqualTypeOf<string>()
        expectTypeOf(
            orThrow(DynamoNumber.fromNumber(1.5)).digits,
        ).toEqualTypeOf<string>()
    })
})
