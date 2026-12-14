/**
 * A child of a container above every wall is an entry of the flat scope.
 *
 * The walk of a relation reads `childAt` for each such child, and `childAt` throws where the scope
 * holds no entry. No public input reaches the throw: this spec walks generated codecs that hold a
 * ref chain, a cycle, a wall, a refinement over a container and an unbound ref, and fails where one
 * walk throws.
 */

import { describe, expect, it } from 'vitest'
import {
    array,
    held,
    legacy,
    list,
    nullable,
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
    union,
} from '../../codec'
import { agrees, agreesApart, guardAt, sideOf, storedApart } from '../../scoped'
import type { Term } from '../../term'

const names = ['A', 'B', 'C'] as const

// a generated codec has no one type, so each builder is read at the loosest signature
// biome-ignore lint/suspicious/noExplicitAny: see above
type Loose = (...args: any[]) => any
const loose = (builder: unknown) => builder as Loose
const [arrayOf, setOf, objectOf, unionOf, listOf, nullableOf, optionalOf] = [
    array,
    set,
    object,
    union,
    list,
    nullable,
    optional,
].map(loose) as [Loose, Loose, Loose, Loose, Loose, Loose, Loose]
const [refOf, refineOf, heldOf, legacyOf, spreadOf, scopeOf] = [
    ref,
    refine,
    held,
    legacy,
    spread,
    scope,
].map(loose) as [Loose, Loose, Loose, Loose, Loose, Loose]

const generator = (seed: number) => {
    let s = seed
    const pick = (n: number) => {
        s = (s * 1103515245 + 12345) & 0x7fffffff
        return s % n
    }
    // biome-ignore lint/suspicious/noExplicitAny: a generated codec has no one type
    const gen = (depth: number, refs: boolean): any => {
        const next = () => gen(depth - 1, refs)
        switch (pick(depth <= 0 ? 3 : 13)) {
            case 0:
                return string
            case 1:
                return number
            case 2:
                return refs ? refOf(names[pick(3)]) : string
            case 3:
                return arrayOf(next())
            case 4:
                return setOf(next())
            case 5:
                return objectOf({ a: next(), b: optionalOf(next()) })
            case 6:
                return unionOf([next(), next()])
            case 7:
                return listOf(next(), spreadOf(next()))
            case 8:
                return nullableOf(next())
            case 9:
                return refineOf(next(), () => true, { describe: 'any' })
            case 10:
                // a wall is closed to the names below it, so its inner codec holds no ref
                return heldOf(gen(depth - 1, false), string, {
                    encode: (x: unknown) => x,
                    decode: (x: unknown) => x,
                })
            case 11:
                return legacyOf({
                    current: next(),
                    older: held(opaque, {
                        encode: () => null,
                        decode: (x: unknown) => x,
                    }),
                })
            default:
                return objectOf({ a: next() })
        }
    }
    return { pick, gen }
}

const termsOf = (seed: number): readonly Term[] | undefined => {
    const { pick, gen } = generator(seed)
    try {
        if (pick(2) === 0)
            return [
                (gen(4, true) as { def: Term }).def,
                (gen(4, true) as { def: Term }).def,
            ]
        const closed = scopeOf({
            A: gen(3, true),
            B: gen(3, true),
            C: gen(3, true),
        }) as Record<string, { def: Term }>
        return names.map((name) => (closed[name] as { def: Term }).def)
    } catch {
        // a generated scope that the constructor refuses is no input of the walk
        return undefined
    }
}

describe('a child of a container above every wall is an entry of the flat scope', () => {
    it('lets each relation and each guard walk a generated codec with no throw', () => {
        let walked = 0
        for (let seed = 1; seed <= 400; seed++) {
            const terms = termsOf(seed)
            if (terms === undefined) continue
            walked++
            for (const term of terms) {
                for (const mode of ['raw', 'caller', 'stored'] as const) {
                    const side = sideOf(term, mode)
                    if (side === undefined) continue
                    for (const j of side.bodies.keys())
                        for (const segments of [
                            [],
                            ['a'],
                            ['a', 'a'],
                            [0, 'a'],
                        ])
                            guardAt(side, { kind: 'entry', j }, segments, 4)
                }
                for (const other of terms) {
                    agrees(term, other)
                    agreesApart(term, other)
                    storedApart(term, other)
                }
            }
        }
        expect(walked).toBeGreaterThan(100)
    })
})
