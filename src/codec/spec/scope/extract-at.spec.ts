/**
 * `extract` and `exclude` at a place.
 *
 * A selection is a step of the location of a codec, as `narrow` is. `at` continues from the result,
 * `path` names the place, and `preconditions` reads the step. A bare codec is located at itself, so
 * `extract(codec, pattern)` keeps the codec that it gave before.
 */
import { describe, expect, it } from 'vitest'
import {
    at,
    CodecError,
    exclude,
    extract,
    item,
    number,
    object,
    optional,
    path,
    preconditions,
    string,
    union,
} from '../../codec'

const Doc = item(
    object({
        u: union([
            object({ k: string('A'), a: number }),
            object({ k: string('B'), b: string }),
        ]),
    }),
)

describe('a selection at a place', () => {
    it('a selection keeps the place of its codec, so `at` continues from it', () => {
        const kept = extract(at(Doc, ['u']), object({ k: string('A') }))
        const a = at(kept, ['a'])
        expect(path(a)).toBe('u.a')
        expect(a.encode(3)).toEqual({ N: '3' })
        // @ts-expect-error the extraction drops the option that declares `b`
        expect(() => at(kept, ['b'])).toThrow(
            /no attribute is declared at 'u.b'/,
        )
    })

    it('exclude keeps the other options at the place', () => {
        const rest = exclude(at(Doc, ['u']), object({ k: string('A') }))
        const b = at(rest, ['b'])
        expect(path(b)).toBe('u.b')
        expect(b.encode('x')).toEqual({ S: 'x' })
        // @ts-expect-error the exclusion drops the option that declares `a`
        expect(() => at(rest, ['a'])).toThrow(
            /no attribute is declared at 'u.a'/,
        )
    })

    it('an option whose key may be absent keeps its present part at a place, as on a bare codec', () => {
        const Maybe = item(
            object({
                u: union([
                    object({ k: optional(string('A')), a: number }),
                    object({ k: string('B'), b: string }),
                ]),
            }),
        )
        const kept = extract(at(Maybe, ['u']), object({ k: string('A') }))
        // the present part requires `k`, so the place writes 'A' and refuses an absent key
        expect(at(kept, ['k']).encode('A')).toEqual({ S: 'A' })
        expect(at(kept, ['a']).encode(1)).toEqual({ N: '1' })
        // @ts-expect-error the present part requires `k`
        expect(kept.encode({ a: 1 })).toBeInstanceOf(CodecError)
    })

    it('the guard of a selection refuses, because no precondition tells the kept options from the dropped ones', () => {
        // an item of `{ k: 'B', x: 'a' }` meets `x IN ['a']`, and the extraction drops that option
        const Wide = item(
            object({
                u: union([
                    object({ k: string('A'), x: string('a') }),
                    object({ k: string('B'), x: string }),
                ]),
            }),
        )
        const kept = extract(at(Wide, ['u']), object({ x: string('a') }))
        expect(preconditions(kept)).toBeInstanceOf(CodecError)
        expect(String(preconditions(kept))).toMatch(
            /the extract at 'u' keeps options that no precondition tells apart/,
        )
    })
})
