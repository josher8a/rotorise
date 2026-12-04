/**
 * **A former reads the node that a `ref` names**, and not the spelling of its argument.
 *
 * A `ref` and its target are one node of the term graph, so a former gives the two spellings one
 * verdict. Each case below states one rule twice: once with the argument written directly, and once
 * with the argument written as an entry of a scope that names the argument through a `ref`. The
 * type and the run time each give the same verdict to both spellings.
 */
import { describe, expect, it } from 'vitest'
import type { AnyCodec } from '../../codec'
import {
    array,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    exclude,
    extract,
    held,
    item,
    legacy,
    list,
    meet,
    never,
    nullable,
    nullValue,
    object,
    opaque,
    optional,
    ref,
    refine,
    scope,
    set,
    string,
    union,
} from '../../codec'
import { holdsNoValue, RecursionRefused } from '../../term'

/** The definition of a codec, read through `AnyCodec` because a meet at `never` has the type `never`. */
const defOf = (codec: AnyCodec) => codec.def

/** `It`, named through the `ref` of the entry `At`. */
const NeverAt = scope({ At: ref('It'), It: never }).At
const ObjectAt = scope({ At: ref('It'), It: object({ a: string }) }).At
const KeysAt = scope({ K: ref('L'), L: string('a', 'b') }).K
const OptionAt = scope({
    X: ref('Y'),
    Y: object({ t: string('a'), x: string }),
}).X
const StringAt = scope({ At: ref('It'), It: string }).At
const EmptyAt = scope({ At: ref('It'), It: union([]) }).At
const DissectionAt = scope({
    At: ref('It'),
    It: discriminatedUnion('kind', [
        object({ kind: string('a'), x: string }),
        object({ kind: string('b'), y: boolean }),
    ]),
}).At

describe('a slot at never is refused through a ref', () => {
    it('refuses a declared list position at never, direct and through a ref', () => {
        const row = object({ a: opaque, b: boolean })
        // @ts-expect-error the type refuses the position
        expect(() => list(row, never)).toThrow(/nothing fills it/)
        // @ts-expect-error the type reads the node that the entry names
        expect(() => list(row, NeverAt)).toThrow(/nothing fills it/)
    })

    /**
     * The list is built before the scope binds the name, so the type of `list` reads a free name.
     * The run time refuses at the scope, where the name is bound.
     */
    it('refuses a list position at a ref that the scope binds to never, at the scope', () => {
        expect(() => scope({ L: list(string, ref('N')), N: never })).toThrow(
            /position 1 of the declared positions is `never`/,
        )
    })

    it('refuses a field that the row always writes at never, direct and through a ref', () => {
        // @ts-expect-error the type refuses the field
        expect(() => object({ a: never })).toThrow(/declared at `never`/)
        // @ts-expect-error the type reads the node that the entry names
        expect(() => object({ a: NeverAt })).toThrow(/declared at `never`/)
        expect(() => object({ a: optional(NeverAt) })).not.toThrow()
    })
})

describe('a meet reads the node that each factor names', () => {
    it('meets at never a factor at never, direct and through a ref', () => {
        expect(defOf(meet(never, object({ b: string })))).toEqual(never.def)
        expect(defOf(meet(NeverAt, object({ b: string })))).toEqual(never.def)
    })

    it('merges an object that a ref names as the object itself', () => {
        const direct = meet(object({ a: string }), object({ b: decimal }))
        const named = meet(ObjectAt, object({ b: decimal }))
        expect(named.def).toEqual(direct.def)
        expect(item(named).encode({ a: 'x', b: '1' })).toEqual({
            a: { S: 'x' },
            b: { N: '1' },
        })
    })

    /** A dissection is a union of objects in the term, so the meet distributes over its variants. */
    it('merges each variant of a discriminatedUnion factor, in declared order', () => {
        const Tagged = discriminatedUnion('kind', [
            object({ kind: string('a'), x: string }),
            object({ kind: string('b'), y: boolean }),
        ])
        const merged = meet(Tagged, object({ n: decimal }))
        const plain = meet(
            union([
                object({ kind: string('a'), x: string }),
                object({ kind: string('b'), y: boolean }),
            ]),
            object({ n: decimal }),
        )
        // each variant meets the pattern in one option, so the meet is a dissection at the same keys
        // and the join of the same options is that term without the key set
        expect(merged.def).toEqual({ ...plain.def, keys: ['kind'] })
        const written: {
            readonly kind: 'b'
            readonly y: boolean
            readonly n: string
        } = { kind: 'b', y: true, n: '1' }
        expect(item(merged).encode(written)).toEqual({
            kind: { S: 'b' },
            y: { BOOL: true },
            n: { N: '1' },
        })
    })

    it('refuses a factor that names a ref that no scope binds, because the merge is built at the declaration', () => {
        expect(() =>
            meet(ref('Free') as never, object({ b: decimal })),
        ).toThrow(CodecError)
    })
})

describe('an entry key and a variant read the node that a ref names', () => {
    it('declares the names of a key set that a ref names', () => {
        const direct = object([string('a', 'b'), optional(string)])
        const named = object([KeysAt, optional(string)])
        expect(named.def).toEqual(direct.def)
    })

    it('selects a variant that a ref names by its tag', () => {
        const Visit = discriminatedUnion('t', [
            OptionAt,
            object({ t: string('b'), y: boolean }),
        ])
        expect(item(Visit).encode({ t: 'a', x: 'q' })).toEqual({
            t: { S: 'a' },
            x: { S: 'q' },
        })
        expect(
            item(Visit).decode({ t: { S: 'b' }, y: { BOOL: true } }),
        ).toEqual({ t: 'b', y: true })
    })
})

describe('a set element and a slice read the node that a ref names', () => {
    /** The type accepts `set` over the attribute that the entry names, so the run time builds it. */
    it('stores a set of a refined element that a ref names', () => {
        const Tags = set(refine(StringAt, (v: string): v is string => v !== ''))
        expect(Tags.encode(new Set(['x']))).toEqual({ SS: ['x'] })
    })

    it('slices a union whose option is a ref, in the type and at run time', () => {
        const h = object({
            a: union([set(string('a', 'b')), nullValue]),
            b: decimal('1', '2.5'),
        })
        const { U } = scope({
            O: object({ m: string }),
            U: union([h, ref('O')]),
        })
        expect(() => extract(U, object({ b: decimal('1') }))).not.toThrow()
        expect(() => exclude(U, object({ b: decimal('2.5') }))).not.toThrow()
    })
})

describe('the judgment decides the obligation of a union', () => {
    /**
     * Agreement reads the meaning of two options, which no type computes, so the run time alone
     * refuses the pair. The refusal through a `ref` lands at the scope that binds the name.
     */
    it('refuses two options that are not shown compatible, direct and through a ref', () => {
        expect(() => union([decimal('1', '2'), string('1', '2')])).toThrow(
            "decimal('1', '2') and string('1') are not shown compatible",
        )
        expect(() =>
            scope({
                U: union([ref('D'), string('1', '2')]),
                D: decimal('1', '2'),
            }),
        ).toThrow(/are not shown compatible/)
    })

    it('admits two compatible options, direct and through a ref', () => {
        expect(() => union([string('A'), string])).not.toThrow()
        expect(() => union([StringAt, string('A')])).not.toThrow()
    })
})

describe('one guard refuses a recursion with no container', () => {
    /**
     * The scope guards each entry of its closed copy, and the refusal carries the model's term. The
     * type reads no cycle of the guard, so the run time alone refuses the scope. **A fragment built
     * after its scope is an open term**: the scope binds no slot of a fragment, so the fragment
     * refuses at each use, and no use reads the cycle that the scope refused.
     */
    it('refuses the entry at the scope, and a fragment built after its scope refuses at each use', () => {
        const self = ref('A')
        expect(() => scope({ A: self })).toThrow(RecursionRefused)
        expect(() => scope({ A: self })).toThrow(
            /\[scope\] 'A' reaches a recursion with no list or object on its path/,
        )
        const fragment = list(self)
        const free = /this codec reads 'A' through a `ref` that no scope binds/
        // @ts-expect-error a use needs a closed codec
        expect(String(fragment.encode(['x']))).toMatch(free)
        // @ts-expect-error a use needs a closed codec
        expect(String(fragment.encode(['x']))).toMatch(free)
        // @ts-expect-error a use needs a closed codec
        expect(String(fragment.decode({ L: [] }))).toMatch(free)
    })
})

describe('a term that holds no value is refused where never is', () => {
    it('refuses a declared list position at union([]), direct and through a ref', () => {
        // @ts-expect-error the type reads the empty union
        expect(() => list(string, union([]))).toThrow(/nothing fills it/)
        // @ts-expect-error the type reads the node that the entry names
        expect(() => list(string, EmptyAt)).toThrow(/nothing fills it/)
    })

    it('refuses a field that the row always writes at a union of empty options, direct and through a ref', () => {
        // @ts-expect-error the type reads each option
        expect(() => object({ a: union([never, union([])]) })).toThrow(
            /declared at `never`/,
        )
        // @ts-expect-error the type reads the node that the entry names
        expect(() => object({ a: EmptyAt })).toThrow(/declared at `never`/)
        expect(() => object({ a: optional(EmptyAt) })).not.toThrow()
    })

    it('refuses a field that the row always writes at a refine or a legacy over never, and keeps the optional one', () => {
        const none = (_: unknown): _ is never => false
        // @ts-expect-error the type reads through the refine to the inner term
        expect(() => object({ a: refine(never, none) })).toThrow(
            /declared at `never`/,
        )
        expect(() =>
            // @ts-expect-error the type reads through the legacy to the current codec
            object({ a: legacy({ current: never, older: never }) }),
        ).toThrow(/declared at `never`/)
        expect(() => object({ a: optional(refine(never, none)) })).not.toThrow()
    })

    it('refuses a recursive entry that has a required part on each cycle, with a plain refusal of the construction', () => {
        // the type reads one level and accepts the entry: the cycle holds no finite value, and only a run reads it
        const cycle = (): unknown =>
            scope({
                Mother: object({ tag: string, kits: list(ref('Mother')) }),
            })
        expect(cycle).toThrow(CodecError)
        expect(cycle).not.toThrow(RecursionRefused)
        expect(() =>
            scope({
                A: object({ b: ref('B') }),
                B: object({ a: ref('A') }),
            }),
        ).toThrow(CodecError)
        expect(() =>
            scope({
                Mother: object({ tag: string, kits: array(ref('Mother')) }),
            }),
        ).not.toThrow()
        expect(() =>
            scope({
                Mother: object({
                    tag: string,
                    kits: optional(list(ref('Mother'))),
                }),
            }),
        ).not.toThrow()
    })

    it('meets at never a factor at union([]), direct and through a ref', () => {
        expect(defOf(meet(union([]), object({ b: string })))).toEqual(never.def)
        expect(defOf(meet(EmptyAt, object({ b: string })))).toEqual(never.def)
    })

    /** No function decides that a closure admits nothing, so a refinement is not read as empty. */
    it('admits a position at a refinement whose predicate admits nothing', () => {
        const none = refine(string, (_: string): _ is string => false)
        expect(() => list(string, none)).not.toThrow()
    })

    /**
     * A `held` holds the values of its stored side, so a `held` over a term that holds no value holds
     * none. The adapter of such a `held` could never run, and the position is refused as `never` is.
     */
    it('refuses a list position and a field at a held over never, as never is', () => {
        const nothing = {
            encode: () => new CodecError('nothing is stored'),
            decode: () => new CodecError('nothing is stored'),
        }
        // @ts-expect-error the type reads through the held to its stored side
        expect(() => list(string, held(never, boolean, nothing))).toThrow(
            /nothing fills it/,
        )
        // @ts-expect-error the type reads through the held to its stored side
        expect(() => object({ a: held(never, boolean, nothing) })).toThrow(
            /declared at `never`/,
        )
        expect(() =>
            object({ a: optional(held(never, boolean, nothing)) }),
        ).not.toThrow()
    })

    /**
     * A term that holds no value adds no option, so the codec is `NULL` itself. The type keeps the
     * union with the null point that it states for `never`.
     */
    it('reads nullable over a term that holds no value as the null point, direct and through a ref', () => {
        expect(nullable(union([])).def).toEqual({ kind: 'prim', base: 'null' })
        expect(nullable(EmptyAt).def).toEqual({ kind: 'prim', base: 'null' })
        expect(nullable(NeverAt).def).toEqual({ kind: 'prim', base: 'null' })
        expect(nullable(EmptyAt).encode(null)).toEqual({ NULL: true })
    })
})

describe('a chain of names holds no value when its last entry holds none, at any length', () => {
    it('refuses a field that the row always writes at the end of a chain of 6 to 16 names, as the run time does', () => {
        const c6 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 6 names
        expect(() => object({ a: c6 })).toThrow(/declared at `never`/)
        const c7 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 7 names
        expect(() => object({ a: c7 })).toThrow(/declared at `never`/)
        const c8 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 8 names
        expect(() => object({ a: c8 })).toThrow(/declared at `never`/)
        const c9 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 9 names
        expect(() => object({ a: c9 })).toThrow(/declared at `never`/)
        const c10 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 10 names
        expect(() => object({ a: c10 })).toThrow(/declared at `never`/)
        const c11 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: ref('A10'),
            A10: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 11 names
        expect(() => object({ a: c11 })).toThrow(/declared at `never`/)
        const c12 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: ref('A10'),
            A10: ref('A11'),
            A11: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 12 names
        expect(() => object({ a: c12 })).toThrow(/declared at `never`/)
        const c13 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: ref('A10'),
            A10: ref('A11'),
            A11: ref('A12'),
            A12: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 13 names
        expect(() => object({ a: c13 })).toThrow(/declared at `never`/)
        const c14 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: ref('A10'),
            A10: ref('A11'),
            A11: ref('A12'),
            A12: ref('A13'),
            A13: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 14 names
        expect(() => object({ a: c14 })).toThrow(/declared at `never`/)
        const c15 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: ref('A10'),
            A10: ref('A11'),
            A11: ref('A12'),
            A12: ref('A13'),
            A13: ref('A14'),
            A14: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 15 names
        expect(() => object({ a: c15 })).toThrow(/declared at `never`/)
        const c16 = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: ref('A10'),
            A10: ref('A11'),
            A11: ref('A12'),
            A12: ref('A13'),
            A13: ref('A14'),
            A14: ref('A15'),
            A15: never,
        }).A0
        // @ts-expect-error the type reads the end of a chain of 16 names
        expect(() => object({ a: c16 })).toThrow(/declared at `never`/)
    })

    it('admits a field at the end of a chain of names that holds a value', () => {
        const chain = scope({
            A0: ref('A1'),
            A1: ref('A2'),
            A2: ref('A3'),
            A3: ref('A4'),
            A4: ref('A5'),
            A5: ref('A6'),
            A6: ref('A7'),
            A7: ref('A8'),
            A8: ref('A9'),
            A9: ref('A10'),
            A10: ref('A11'),
            A11: string,
        }).A0
        expect(() => object({ a: chain })).not.toThrow()
    })
})

describe('an entry carries the capabilities of the node that its ref chain names', () => {
    it('offers the set of an entry whose node writes S, N or B, direct and through a ref', () => {
        const { S, A, L } = scope({ S: string, A: ref('S'), L: string('a') })
        expect(set(S).encode(new Set(['x']))).toEqual({ SS: ['x'] })
        expect(set(A).encode(new Set(['x']))).toEqual({ SS: ['x'] })
        expect(set(L).encode(new Set(['a'] as const))).toEqual({ SS: ['a'] })
    })

    it('refuses a set where the node writes another member', () => {
        const { O, B } = scope({
            O: object({ a: string }),
            B: ref('T'),
            T: boolean,
        })
        // @ts-expect-error an object writes M
        expect(() => set(O)).toThrow(
            "a set holds strings, numbers or binary, and this element writes 'M'",
        )
        // @ts-expect-error a boolean writes BOOL, and DynamoDB has no set of it
        expect(() => set(B)).toThrow(/a set holds strings, numbers or binary/)
    })

    it('refuses the set of a node that writes BOOL with the text of the judge, which owns the rule of a set element', () => {
        const { B } = scope({ B: ref('T'), T: boolean })
        // @ts-expect-error a boolean writes BOOL, and DynamoDB has no set of it
        const run = () => set(B)
        expect(run).toThrow(CodecError)
        expect(run).toThrow(
            "a set holds strings, numbers or binary, and this element writes 'BOOL'",
        )
    })

    it('merges each variant of a discriminatedUnion factor that a ref names, in declared order', () => {
        const direct = scope({
            D: discriminatedUnion('kind', [
                object({ kind: string('a'), x: string }),
                object({ kind: string('b'), y: boolean }),
            ]),
        }).D
        const named = meet(DissectionAt, object({ n: decimal }))
        expect(named.def).toEqual(meet(direct, object({ n: decimal })).def)
        expect(item(named).encode({ kind: 'a', x: 'q', n: '1' })).toEqual({
            kind: { S: 'a' },
            x: { S: 'q' },
            n: { N: '1' },
        })
    })

    it('builds a recursive union of a leaf and a node, and the union holds a value through the leaf option', () => {
        const { T } = scope({
            T: union([
                object({ leaf: string }),
                object({ kids: array(ref('T')) }),
            ]),
        })
        expect(holdsNoValue(T.def)).toBe(false)
        expect(T.unsafeDecode(T.unsafeEncode({ leaf: 'x' }))).toEqual({
            leaf: 'x',
        })
    })
})
