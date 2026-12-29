/**
 * **The half of the bridge to `formal/` that runs here.**
 *
 * `src/codec/lean/lean.ts` emits Lean source; only Lean can say whether that source is *true*. What this file
 * can say — and what nothing else says — is whether the emitter produces the text it thinks it
 * does, and, more importantly, whether it **refuses everything it cannot say**. A differential test
 * whose emitter silently approximates is worse than no differential test: it produces a file that
 * compiles and proves a theorem about a codec nobody shipped.
 *
 * So the refusals are tested as carefully as the emissions, and they are the reason this file is
 * long. Each one names a fact about the model rather than about this library:
 *
 * - A JS number is a binary64 float, and `Value.num` carries an exact `WFNumeral`, so a JS number
 *   has no Lean value. A `DynamoNumber` is a numeral and emits.
 * - `refine`, `held` and `legacy` carry *functions* in the model and *closures* here.
 *   There is no expression in Lean for a closure. A declaration verdict binds a caller's closure
 *   and a caller's adapter as variables of the theorem, and every other vector refuses them.
 * - `optional` and `fill` are `Field`s and `restOf` is a `Rest`. Asking for a `Term` at
 *   one of them is a stratification error, and the emitter reports it as one rather than flattening
 *   it.
 *
 * ── the sample ─────────────────────────────────────────────────────────────────────────────────
 *
 * `formal/lean.sample.lean` is a committed file of generated output, and the last test here regenerates
 * it and compares. It exists so a human can read the *shape* of what gets proposed without running
 * anything, and the comparison exists so it cannot rot: change the emitter and this test tells you
 * the sample is stale. Every theorem in it has been checked against the real `Calculus` build.
 */
import { readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { isDeepStrictEqual } from 'node:util'
import { describe, expect, it } from 'vitest'
import type { AttributeValue } from '../attribute'
import { DynamoNumber, isNumeral, isStoredNumeral } from '../attribute'
import { codecOfTerm } from '../capabilities'
import type { AnyCodec } from '../codec'
import {
    array,
    binary,
    boolean,
    decimal,
    discriminatedUnion,
    extract,
    fill,
    held,
    item as itemOf,
    legacy,
    list,
    meet,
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
} from '../codec'
import { accepts, termOf } from '../denote'
import { dynamoNumber } from '../prisms'
import { CodecError, failed, orThrow } from '../result'
import { storedApart } from '../scoped'
import type { RefSlot, Term } from '../term'
import {
    cycleEntryOf,
    fillEquals,
    fillField,
    optionsOf,
    RecursionRefused,
} from '../term'
import type {
    DisjointPair,
    Dissection,
    ItemRead,
    LegacyRead,
    PathStep,
    ReadResolution,
    ReadVerdict,
    Refusal,
    Resolution,
    Separation,
    Sliceable,
    Vector,
} from './lean'
import {
    disjointRows,
    type FillConstruction,
    fillsTyped,
    hostAt,
    LeanUnemittable,
    type LegacyConstruction,
    leanAttrOf,
    leanClosedOf,
    leanClosedOfTerm,
    leanDisjointRowModule,
    leanFormerGuard,
    leanGraphOf,
    leanGuard,
    leanLegacyReadRowModule,
    leanPath,
    leanReadRowModule,
    leanReadVector,
    leanReadVectorModule,
    leanResolutionRowModule,
    leanSeparationRowModule,
    leanShapes,
    leanSliceModules,
    leanValueOf,
    leanVector,
    leanVectorModule,
    leanVectorRowModule,
    legacyReadOf,
    legacyReadRows,
    readOf,
    readVectorIsUnstatable,
    readVerdictRows,
    resolutionRows,
    type SetConstruction,
    separationForm,
    separationRows,
    sliceableOf,
    sliceWalks,
    vectorRows,
    type WalkRow,
} from './lean'

/** The emitter takes the erased codec; the constructors return precise ones. */
const erase = (codec: unknown): AnyCodec => codec as AnyCodec

/** Whether the emitter can state this codec's term at all, which is a different axis from
 * whether its value has a Lean form. */
const statesTerm = (codec: AnyCodec, name: string): boolean => {
    try {
        leanGraphOf(codec, name)
        return true
    } catch {
        return false
    }
}

/** The root entry of a closed codec of one entry, as the scoped printer prints the entry. */
const rootOf = (codec: AnyCodec): string => {
    const printed = leanClosedOf(codec)
    const entry =
        /^\(⟨1, \(fun i => match i with \| ⟨0, _⟩ => \((.*) : Scoped\.Term 1 0\) \| ⟨_ \+ 1, h⟩ => absurd h \(Nat\.not_lt_of_le \(Nat\.le_add_left _ _\)\)\), 0⟩ : Closed\)$/.exec(
            printed,
        )
    if (entry?.[1] === undefined)
        throw new Error(`not a closed codec of one entry: ${printed}`)
    return entry[1]
}

/**
 * **The entries of a closed codec**, as the scoped printer prints each entry, in the order of the
 * scope. Each child of a container is an entry, so a container prints the index of each child.
 */
const entriesOf = (codec: AnyCodec): readonly string[] =>
    [
        ...leanClosedOf(codec).matchAll(
            /⟨(\d+), _⟩ => \((.*?) : Scoped\.Term \d+ \1\)(?= \| ⟨)/g,
        ),
    ].map((arm) => arm[2] as string)

/** What the emitter refused, and why — the part of a failure worth asserting on. */
const refusal = (emit: () => unknown): { at: string; reason: string } => {
    try {
        emit()
    } catch (error) {
        if (error instanceof LeanUnemittable) {
            return { at: error.at, reason: error.reason }
        }
        throw error
    }
    throw new Error('expected the emitter to refuse, and it did not')
}

describe('terms', () => {
    it('emits the ground terms by name', () => {
        expect(rootOf(erase(string))).toBe('Scoped.Term.string')
        expect(rootOf(erase(dynamoNumber))).toBe('Scoped.Term.number')
        // `decimal` is an adapter over that native, and the model names its pair
        expect(rootOf(erase(decimal))).toBe(
            '(Scoped.Term.held false (Scoped.Graph.Term.number) (Scoped.Graph.Term.string) (.decimalText, false) [])',
        )
        expect(rootOf(erase(boolean))).toBe('Scoped.Term.boolean')
        expect(rootOf(erase(binary))).toBe('Scoped.Term.binary')
        expect(rootOf(erase(nullValue))).toBe('Scoped.Term.null')
    })

    /**
     * `literal` is base-indexed in the model and value-indexed here, and the two agree only at the
     * string base. `GroundKind` is the index and `k.Carrier` the value — so the premise line of the rule `(literal)`
     * (`g ground`, `ℓ ⊆ T`) is discharged by the type and the emitter writes one value.
     *
     * **Several alternatives are a union of singletons**, which is what the model says a set of
     * alternatives is. `string('A', 'B', 'C')` builds that union, so the emitter writes it.
     */
    it('emits a string literal as its base and its one value', () => {
        expect(rootOf(erase(string('only')))).toBe(
            'Scoped.Term.literal GroundKind.string "only"',
        )
        expect(rootOf(erase(string('A', 'B', 'C')))).toBe(
            'Scoped.Term.union [Scoped.Term.literal GroundKind.string "A", Scoped.Term.literal GroundKind.string "B", Scoped.Term.literal GroundKind.string "C"]',
        )
    })

    /**
     * **A name, a literal or a tag outside ASCII reaches the model as a string Lean accepts.**
     *
     * Lean takes exactly four hex digits after `\u` and has no `\u{...}` form, so this emitted
     * `invalid hexadecimal numeral` for every non-ASCII character until the first one arrived.
     * Above `U+FFFF` no escape is correct at all — `\u1d538` lexes as `\u1d53` then `8` — so a
     * printable character goes raw and the control range keeps a four-digit escape.
     *
     * `literal_non_ascii` in the corpus is the vector, which is what makes this a gated rule
     * rather than an assertion about a string.
     */
    it('emits a character outside ASCII as one Lean accepts, at every code point', () => {
        // the BMP, where a four-digit escape would also have worked
        expect(rootOf(erase(string('⊥')))).toBe(
            'Scoped.Term.literal GroundKind.string "⊥"',
        )
        // above `U+FFFF`, where no escape is correct and the raw character is the only spelling
        expect(rootOf(erase(string('𝔸')))).toBe(
            'Scoped.Term.literal GroundKind.string "𝔸"',
        )
        // an object's names and a tag go through the same writer
        expect(entriesOf(erase(itemOf(object({ π: string }))))[0]).toContain(
            '"π"',
        )
        // and the control range keeps an escape, zero-padded to the four digits Lean wants
        expect(rootOf(erase(string('\u0001')))).toBe(
            'Scoped.Term.literal GroundKind.string "\\u0001"',
        )
    })

    /**
     * **A decimal literal is a literal at the native base, under the named pair.** `decimal` was a
     * `GroundKind` with a `StoredNumeral` carrier, so an alternative was a pair gated by `by
     * decide`. The base is gone: `dynamoNumber` is the one native at `number` and `decimal` is
     * `held` over it, so the alternative is a `WFNumeral` and the gate it used to carry is the
     * adapter's own.
     *
     * The literal sits *under* the adapter and not beside it, which is what makes the pair
     * cancel: `numeralOfStoredText` carries the caller's text to the numeral the literal names.
     */
    it('emits a decimal literal at the native base, under the named pair', () => {
        expect(rootOf(erase(decimal('-1.5')))).toBe(
            '(Scoped.Term.held false (Scoped.Graph.Term.literal GroundKind.number (WFNumeral.of "-1.5")) (Scoped.Graph.Term.literal GroundKind.string "-1.5") (.decimalText, false) [])',
        )
        expect(rootOf(erase(decimal('1', '2.5')))).toBe(
            '(Scoped.Term.held false (Scoped.Graph.Term.union [Scoped.Graph.Term.literal GroundKind.number (WFNumeral.of "1"), Scoped.Graph.Term.literal GroundKind.number (WFNumeral.of "2.5")]) (Scoped.Graph.Term.union [Scoped.Graph.Term.literal GroundKind.string "1", Scoped.Graph.Term.literal GroundKind.string "2.5"]) (.decimalText, false) [])',
        )
    })

    /**
     * And a binary literal, which was refused for a reason that was never true: `leanValueOf` has
     * emitted `Value.bin` for a `Uint8Array` all along, so a vector at a binary literal can state
     * both halves. Kernel-checked the same way.
     */
    it('emits a binary literal as its octets', () => {
        expect(rootOf(erase(binary(new Uint8Array([0, 127, 255]))))).toBe(
            'Scoped.Term.literal GroundKind.binary [0, 127, 255]',
        )
    })

    /**
     * **`number` is refused because its conversion has no name, and the refusal is permanent.**
     *
     * It used to be refused because `GroundKind.number` carried the `Double` axiom. That axiom is
     * deleted, and `dynamoNumber` above emits. What is refused now is the *adapter*: `number`
     * carries a JS float over the native, so its pair is binary64 rounding, and writing that down
     * is the axiom this development removed. The model names one pair and this is not it.
     */
    it('refuses a numeric literal, permanently', () => {
        const why = refusal(() => leanClosedOf(erase(number(1)))).reason
        expect(why).toContain('numeralOfStoredText')
        expect(why).toContain('binary64 rounding')
    })

    /** Each child of a container is an entry, so a container prints the index of each child. */
    it('emits the containers structurally', () => {
        expect(entriesOf(erase(array(string)))).toEqual([
            'Scoped.Term.array (1)',
            'Scoped.Term.string',
        ])
        expect(entriesOf(erase(object([string, optional(boolean)])))).toEqual([
            'Scoped.Term.object (Scoped.Body.mk ∅ (fun k => absurd k.2 (Finset.notMem_empty k.1)) (some (1)))',
            'Scoped.Term.boolean',
        ])
        expect(entriesOf(erase(list(string, boolean)))).toEqual([
            'Scoped.Term.tuple [1, 2] none',
            'Scoped.Term.string',
            'Scoped.Term.boolean',
        ])
    })

    /**
     * A set prints as `Term.set` of its element term, because the model's `Term.set` takes one:
     * the set is the finite-powerset lift of its element.
     */
    it('emits a set as the set of its element term', () => {
        expect(entriesOf(erase(set(string)))).toEqual([
            'Scoped.Term.set (1)',
            'Scoped.Term.string',
        ])
        expect(entriesOf(erase(set(dynamoNumber)))).toEqual([
            'Scoped.Term.set (1)',
            'Scoped.Term.number',
        ])
        expect(entriesOf(erase(set(binary)))).toEqual([
            'Scoped.Term.set (1)',
            'Scoped.Term.binary',
        ])
    })

    /**
     * **A set of an adapter prints as the set of the adapter**, because the conversion rides at the
     * element. `decimal` has a pair the model names, so its set prints. The float adapter has no
     * name in the model, so its set is refused for the reason its scalar is.
     */
    it('emits the set of a named adapter, and refuses the set of an unnamed one', () => {
        expect(entriesOf(erase(set(decimal)))).toEqual([
            'Scoped.Term.set (1)',
            '(Scoped.Term.held false (Scoped.Graph.Term.number) (Scoped.Graph.Term.string) (.decimalText, false) [])',
        ])
        const why = refusal(() => leanClosedOf(erase(set(number)))).reason
        expect(why).toContain('numeralOfStoredText')
    })

    /**
     * A *restricted* element prints at the element. `set(string('a','b'))` is the set of the union
     * of the two literals.
     *
     * **A closure element is still refused, and permanently.** The predicate is a caller's
     * JavaScript function; the registry recognises two by reference and there is no expression for
     * any other. That refusal is not waiting on a pass.
     */
    it('prints a set of a literal element, and refuses one over a closure', () => {
        expect(entriesOf(erase(set(string('a', 'b'))))).toEqual([
            'Scoped.Term.set (1)',
            'Scoped.Term.union [Scoped.Term.literal GroundKind.string "a", Scoped.Term.literal GroundKind.string "b"]',
        ])
        const positive = refine(
            decimal,
            (value: string): value is string => !value.startsWith('-'),
            { describe: 'non-negative' },
        )
        expect(() => leanClosedOf(erase(set(positive)))).toThrow(
            /not one this library ships/,
        )
    })

    /**
     * The refusal that had no test, and it needs a cast to reach.
     *
     * A codec's definition is a term, so nothing well typed hands the emitter a field and the branch
     * reads as dead. It is not: a brand is not a proof and a cast defeats a brand, which is why the
     * entry takes a declaration and refuses one, and why this is asserted through `erase` rather than
     * left to the type. `ObjectSlot.optional` is emitted where a field belongs — in an object's table —
     * and the two spellings are what the field stratum means.
     */
    it('refuses a field where a term belongs, reached past a cast', () => {
        expect(() => leanClosedOf(erase(optional(string)))).toThrow(
            /a \*field\*, not a term/,
        )
        expect(() => leanClosedOf(erase(fill(string, 'x')))).toThrow(
            /`optional`\/`fill` denote `Field`/,
        )
        expect(entriesOf(erase(object({ a: optional(string) })))[0]).toContain(
            'Scoped.ObjectSlot.optional',
        )
    })

    /**
     * The field table is a `Finset Name` with a function on it, not a list of pairs — so an object
     * emits a key set and a chain of key tests, and the last field is the `else`. That is total
     * because the subtype's inhabitants are exactly the declared keys.
     */
    it('emits an object as a key set and a function on it', () => {
        expect(
            entriesOf(erase(object({ a: string, b: optional(boolean) }))),
        ).toEqual([
            'Scoped.Term.object (Scoped.Body.mk {"a", "b"} (fun k => if k.1 = "a" then Scoped.ObjectSlot.req (1) else Scoped.ObjectSlot.optional (2)) none)',
            'Scoped.Term.string',
            'Scoped.Term.boolean',
        ])
    })

    /** The empty key set has no `else` to fall through to, so the function is the absurd one. */
    it('emits an object with no fields as the absurd function', () => {
        expect(rootOf(erase(object({})))).toBe(
            'Scoped.Term.object (Scoped.Body.mk ∅ (fun k => absurd k.2 (Finset.notMem_empty k.1)) none)',
        )
    })

    /**
     * **A field's fill value is a fill slot.** The fill value is data, so it prints as a `Value`, and an
     * older reader of a present value stays in the term.
     */
    it('emits a missing-value field as a fill slot that carries its fill value', () => {
        expect(
            entriesOf(
                erase(
                    object({
                        a: fill(string, 'd'),
                    }),
                ),
            ),
        ).toEqual([
            'Scoped.Term.object (Scoped.Body.mk {"a"} (fun k => Scoped.ObjectSlot.fill (1) (Value.str "d")) none)',
            'Scoped.Term.string',
        ])
    })

    it('emits an open object as the one open block', () => {
        expect(
            entriesOf(
                erase(object({ a: string }, [string, optional(boolean)])),
            ),
        ).toEqual([
            'Scoped.Term.object (Scoped.Body.mk {"a"} (fun k => Scoped.ObjectSlot.req (1)) (some (2)))',
            'Scoped.Term.string',
            'Scoped.Term.boolean',
        ])
    })

    /**
     * **The place the emitter used to guess.**
     *
     * `Def` recorded the rest *codec*, and both `'drop'` and `'refuse'` recorded nothing — so
     * the definition alone could not tell them apart and this wrote `Rest.drop` for either. It was
     * not wrong for the vectors this module writes: `objectCodecCore`'s payload map is `objAt sems rc?`,
     * which never sees the `kn` filter the policy decides, and `rcOf` is `none` for both, so the two
     * denote the *same* `e`. It was wrong about the codec, and a decode-direction vector — whose `p`
     * is exactly where they differ — would have been silently false. `Body['rest']` now carries
     * the policy, and the emitter reads it rather than guessing.
     */
    it('emits the strict object policy', () => {
        expect(entriesOf(erase(object({ a: string })))).toEqual([
            'Scoped.Term.object (Scoped.Body.mk {"a"} (fun k => Scoped.ObjectSlot.req (1)) none)',
            'Scoped.Term.string',
        ])
    })

    it('emits a union as its option list', () => {
        expect(rootOf(erase(union([string, boolean])))).toBe(
            'Scoped.Term.union [Scoped.Term.string, Scoped.Term.boolean]',
        )
        // `nullable` is a builder, so the null point emits as the union it is
        expect(rootOf(erase(nullable(string)))).toBe(
            'Scoped.Term.union [Scoped.Term.string, Scoped.Term.null]',
        )
    })

    /**
     * **A dissection emits as the `Term.union` of objects it is.**
     *
     * There is one sum, so there is one row. The members are `Term.object` terms, each declaring
     * its discriminator as a required literal in its own body, and the tag table is the builder's
     * own index that no term carries.
     */
    it('emits a discriminated union as the union of objects it is', () => {
        const entries = entriesOf(
            erase(
                discriminatedUnion('kind', [
                    object({ kind: string('a'), x: string }),
                    object({ kind: string('b'), y: string }),
                ]),
            ),
        )
        const emitted = entries[0] ?? ''
        // **there is one sum, so there is one row.** The members are `object` terms and the tag
        // table is the builder's own index, carried by no term — so what reaches the model is the
        // union the declaration always was, and the discriminators are the required literals in
        // each member's body, each an entry of its own
        expect(emitted).toContain('Scoped.Term.union [Scoped.Term.object')
        expect(entries).toContain('Scoped.Term.literal GroundKind.string "a"')
        expect(entries).toContain('Scoped.Term.literal GroundKind.string "b"')
        expect(emitted).not.toContain('Scoped.Term.dunion')
        expect(emitted.split('Scoped.Body.mk')).toHaveLength(3)
    })

    it('prints a ref that closes no cycle as the term it names', () => {
        expect(rootOf(erase(scope({ At: ref('S'), S: string }).At))).toBe(
            'Scoped.Term.string',
        )
    })

    /**
     * **A `ref` that no scope binds is an open fragment, and the emitter refuses it.** The thunk
     * names a codec not yet declared, so no scope holds an entry for it.
     */
    it('refuses a ref that no scope binds, which has no scoped form', () => {
        expect(refusal(() => leanClosedOf(array(undeclared))).reason).toContain(
            'an open fragment',
        )
    })

    /**
     * **A caller's function is a variable of a row's term.** The model has no expression for a
     * caller's closure or adapter, so the `def` of a term binds one variable for each function, and
     * the row applies the `def` to the function of the file. One function is one variable on both
     * sides of the pair. Outside a verdict the emitter refuses the function, because no vector
     * states a value there.
     */
    it('binds each caller function of a declaration verdict as a variable, and refuses it elsewhere', () => {
        const module = leanSeparationRowModule([
            { name: 'numbers', left: textNumbers, right: decimalNumbers },
        ])
        expect(module).toContain('(q0 : Value → Bool) : Closed :=')
        expect(module).toContain('(Pred.closure q0)')
        expect(refusal(() => leanClosedOf(textNumbers)).reason).toContain(
            'Value → Bool',
        )
    })

    /**
     * **An older reader is a variable of a row's term**, as a caller's function is. The decision
     * reads a `legacy` term as an opaque leaf, so the verdict holds at every reader. Outside a
     * verdict the emitter refuses the reader, because no vector can run it.
     */
    it('binds the caller pair of an older form in a verdict, and refuses it elsewhere', () => {
        const migrated = legacy({
            current: string,
            older: held(binary, {
                encode: () => new Uint8Array(),
                decode: () => 'older' as string,
            }),
        })
        const module = leanSeparationRowModule([
            { name: 'migrated', left: migrated, right: number },
        ])
        expect(module).toContain('(κ : Callers)')
        expect(module).toContain(
            '(Scoped.Term.legacyFrom (Scoped.Graph.Term.string) ((Scoped.Graph.Term.held false (Scoped.Graph.Term.binary) (Scoped.Graph.Term.opaq) (.caller 0, false) [])))',
        )
        expect(refusal(() => leanClosedOf(migrated)).reason).toContain(
            'no evaluation vector',
        )
    })

    /**
     * **The canonical `opaque` is the model's exact `opaq`**, and a numeric policy has no
     * term there. Each policy is a `held` over the canonical term whose pair converts a JS number,
     * and the model names no such pair, so the emitter refuses it as it refuses a caller's closure.
     */
    it('emits the total opaque as the exact opaq, and refuses each numeric policy', () => {
        expect(rootOf(erase(opaque))).toBe('Scoped.Term.opaq')
        expect(rootOf(erase(opaque()))).toBe('Scoped.Term.opaq')
        for (const numbers of ['lossy', 'refuse'] as const) {
            expect(
                refusal(() => leanClosedOf(erase(opaque(numbers)))).reason,
            ).toContain('Value → Value')
        }
    })

    /**
     * **In a declaration verdict a numeric policy is a generator**, as a caller's adapter is: the
     * analysis reads an adapter by its sides and its identity, and the verdict holds at every pair.
     * The host reads two `opaque('lossy')` as one adapter, so the two print one generator.
     */
    it('emits each numeric policy of a declaration verdict as a generator, one for each adapter', () => {
        const verdict = leanSeparationRowModule([
            {
                name: 'policies',
                left: erase(opaque('lossy')),
                right: erase(object({ a: opaque('lossy') })),
            },
        ])
        expect(verdict).toContain('(.caller 0, false)')
        expect(verdict).not.toContain('(.caller 1, false)')
        const both = leanSeparationRowModule([
            {
                name: 'two_policies',
                left: erase(opaque('lossy')),
                right: erase(opaque('refuse')),
            },
        ])
        expect(both).toContain('(.caller 1, false)')
    })
})

describe('what cannot be emitted', () => {
    /**
     * **A JS float is refused, and a numeral is not. The line moved and this is where.**
     *
     * `Value.num` carried a `Double`, an axiom with no constructor, so *no* numeric value could be
     * written and the refusal was permanent on both sides. `Value.num` carries a `WFNumeral` now:
     * the digits are the value, so a numeral is a closed term and `dynamoNumber` emits in both
     * directions.
     *
     * What is refused is the conversion, not the carrier. A JS number is a binary64 float, so
     * putting one into a `WFNumeral` is IEEE-754 rounding, which is exactly the axiom this
     * development deleted rather than a gap to be filled later.
     */
    it('refuses a JS float, and emits the numeral the carrier holds', () => {
        expect(rootOf(erase(dynamoNumber))).toBe('Scoped.Term.number')
        expect(leanValueOf(orThrow(DynamoNumber.from('1.5')))).toBe(
            'Value.num (WFNumeral.of "1.5")',
        )
        expect(refusal(() => leanValueOf(1.5)).reason).toContain('WFNumeral')
        expect(refusal(() => leanValueOf(new Set([1, 2]))).reason).toContain(
            'binary64 float',
        )
    })

    /**
     * And a `number` literal, which is refused as the *adapter* it is rather than for its
     * alternatives. `dynamoNumber('1.5')` is a literal at `GroundKind.number` and emits; `number(1,
     * 2)` is that literal under a pair the model does not name.
     */
    it('refuses a numeric literal, which is the adapter and not the base', () => {
        const why = refusal(() => leanClosedOf(erase(number(1, 2)))).reason
        expect(why).toContain('binary64 rounding')
        expect(
            rootOf(erase(dynamoNumber(orThrow(DynamoNumber.from('1.5'))))),
        ).toBe('Scoped.Term.literal GroundKind.number (WFNumeral.of "1.5")')
    })

    /**
     * Four constructors of the term language carry functions. The model's `refine` holds `q : Value → Bool`;
     * this library holds a JavaScript predicate. Nothing translates one into the other, and
     * emitting a *different* predicate — `fun _ => true`, say — would produce a file that compiles
     * and proves the wrong theorem, which is the failure mode this whole module exists to avoid.
     */
    it('refuses the four function-carrying terms', () => {
        const notEmpty = refine(
            string,
            (value: string): value is string => value.length > 0,
            { describe: 'non-empty' },
        )
        expect(refusal(() => leanClosedOf(erase(notEmpty))).reason).toContain(
            'Value → Bool',
        )
        const adapted = held(set(string), array(string), {
            encode: (value: readonly string[]) => new Set(value),
            decode: (holding: ReadonlySet<string>) => [...holding],
        })
        expect(refusal(() => leanClosedOf(erase(adapted))).reason).toContain(
            'Value → Value',
        )
        const older = legacy({
            current: string,
            older: held(binary, {
                encode: () => new Uint8Array(),
                decode: () => 'older' as string,
            }),
        })
        // a `legacy` carries no function: the pair of the held older term is the function
        expect(refusal(() => leanClosedOf(erase(older))).reason).toContain(
            'Value → Value',
        )
    })

    /**
     * The field stratum, reported as itself. `optional(c)` denotes a `Field` and no `Term`
     * position accepts one — the model makes that a fact about the types (`Field` is a separate
     * inductive), and this library makes it a fact about markers. Asking the emitter for a `Term`
     * at one is a category error, and it says so rather than unwrapping to the inner term, which
     * would quietly emit a *required* field where the caller declared an optional one.
     */
    it('refuses a field where a term is asked for', () => {
        expect(
            refusal(() => leanClosedOf(erase(optional(string)))).reason,
        ).toContain('a *field*, not a term')
        expect(
            refusal(() => leanClosedOf(erase(fill(string, 'd')))).reason,
        ).toContain('a *field*, not a term')
    })

    /**
     * The attribute domain types all three wire sets as `℘⁺fin`, so `NEFinset` has no empty inhabitant and an empty
     * set has no expression at all. This library refuses an empty set too — but at encode time,
     * with a `CodecError`; here it is refused at emit time, with the model's reason.
     */
    it('refuses an empty wire set', () => {
        expect(refusal(() => leanAttrOf({ SS: [] })).reason).toContain('℘⁺fin')
    })

    /**
     * **A recursive schema is an entry of a scope.** A thunk that returns a term of the cycle prints
     * as the `ref` of that entry. The emitter ends on every cycle.
     */
    it('prints a schema that recurses below a list as an entry whose reference sits in the list', () => {
        expect(rootOf(json)).toBe(
            'Scoped.Term.union [Scoped.Term.string, Scoped.Term.array (0)]',
        )
        // the top thunk of `Category` returns the object, and the object holds the same thunk
        expect(entriesOf(erase(Category))).toContain('Scoped.Term.array (0)')
    })

    /**
     * **A thunk that returns its own term is a graph, and the guard refuses it.** Its stages never
     * grow, so the model has no limit for it, and `Graph.guarded` answers `false`.
     * `.vectors.full.lean` carries the verdict.
     */
    it('prints a thunk that returns itself as a graph the guard refuses', () => {
        expect(
            leanGuard({ name: 'self_thunk', codec: selfThunk, guarded: false }),
        ).toContain(
            '((⟨1, fun i => match i with | ⟨0, _⟩ => (Scoped.Graph.Term.ref 0 : Scoped.Graph.Term 1)⟩ : Graph)).guarded = false := kernel_rfl%',
        )
    })

    /**
     * **The two sides agree about what a tag is now, at two of the three bases.**
     *
     * The host carries a tag as `S` or `N`, so `discriminatedUnion` admits a discriminator at
     * `string`, `number` or `decimal` and refuses `boolean` and `binary`. The model reads a
     * discriminator as the literal it is, through `Calculus.Closed.belowAt`, at `string` and at
     * `decimal` alike — a decimal literal holds its numeral as text — so a decimal discriminator
     * emits on both halves.
     *
     * **`number` stays refused, and the refusal is the adapter's**: a `number` tag is a literal at
     * the native base under a pair whose content is binary64 rounding, and the model names no such
     * pair.
     */
    it('refuses a tag at the numeric adapter, whose pair has no name', () => {
        const numeric = erase(
            discriminatedUnion('kind', [
                object({ kind: number(0), a: string }),
                object({ kind: number(1), b: string }),
            ]),
        )
        // the refusal is the adapter's, not a row about tags: a numeric discriminator is a
        // `number` literal field, and `number` is `held` over the native wherever it appears.
        // Deleting the tagged row lost no refusal, only a second statement of this one
        const why = refusal(() => leanClosedOf(numeric)).reason
        expect(why).toContain('binary64 rounding')

        // **a decimal tag emits now**, which is the half of the disagreement that closed: it is
        // stored in an `N` and carried as text, and both of the model's tag readers answer that
        const decimals = erase(
            discriminatedUnion('v', [
                object({ v: decimal('1'), a: string }),
                object({ v: decimal('2'), b: string }),
            ]),
        )
        expect(entriesOf(decimals)[0]).toContain('Scoped.Term.union')
        expect(entriesOf(decimals).join(' ')).toContain('.decimalText')

        // and a string tag emits, which it always did
        expect(
            entriesOf(
                erase(
                    discriminatedUnion('kind', [
                        object({ kind: string('A'), a: string }),
                        object({ kind: string('B'), b: string }),
                    ]),
                ),
            )[0],
        ).toContain('Scoped.Term.union')
    })

    /**
     * **A path vector certifies the meaning of the host's decision.** The row states each frame of
     * the model's frontier as a frame that prints as the node that the host resolves. A host that
     * resolves `a` to the node of `b` holds a decision that the model does not reach, and the
     * emitter refuses the path rather than print a row that states another meaning.
     */
    it('refuses a resolved path whose node holds no frame of the model frontier', () => {
        const codec = erase(object({ a: string, b: boolean }))
        const one = { name: 'p', codec, paths: [['a']] }
        expect(leanPath(one)).toContain('.resolved')
        const wrong: typeof hostAt = (c) => hostAt(c, ['b'])
        expect(refusal(() => leanPath(one, wrong))).toEqual({
            at: 'p.path0',
            reason: 'the model reaches a frame that is no position of the resolved node',
        })
    })
})

describe('values and attributes', () => {
    it('emits each scalar value and each scalar attribute as the term that the model reads', () => {
        expect(leanValueOf('hi')).toBe('Value.str "hi"')
        expect(leanValueOf(true)).toBe('Value.bool true')
        expect(leanValueOf(null)).toBe('Value.null')
        expect(leanValueOf(new Uint8Array([1, 2]))).toBe('Value.bin [1, 2]')
        expect(leanAttrOf({ N: '1.5' })).toBe('Attr.n (WFNumeral.of "1.5")')
    })

    /**
     * `M` is a key set with a function on it on both sides of the attribute domain, so a map value and a map
     * attribute emit the same shape. The empty one is the interesting case: there is no key to
     * test, so the function is `absurd` on the membership proof.
     */
    it('emits a map as a key set and a chain of key tests', () => {
        expect(leanValueOf({ a: 'x', b: 'y' })).toBe(
            'Value.map {"a", "b"} (fun k => if k.1 = "a" then Value.str "x" else Value.str "y")',
        )
        expect(leanValueOf({})).toBe(
            'Value.map ∅ (fun k => absurd k.2 (Finset.notMem_empty k.1))',
        )
    })

    /**
     * The `optional` of a field is about *presence*, so an absent attribute is a name the key set does not
     * have. Emitting `Value.null` for it would be a different vector — one about `nullable` — and
     * would pass or fail for the wrong reason.
     */
    it('drops an absent optional rather than writing null for it', () => {
        expect(leanValueOf({ a: 'x', b: undefined })).toBe(
            'Value.map {"a"} (fun k => Value.str "x")',
        )
    })

    /**
     * Lean's escape language and JSON's overlap and disagree, silently, and this test asserted the
     * disagreement backwards. Lean has no `\u{...}` form: it takes exactly four hex digits, so
     * everything this wrote outside printable ASCII was a file that does not parse. A printable
     * character goes out raw, at every code point, and the control range keeps a padded escape.
     */
    it('escapes strings the way Lean reads them, not the way JSON writes them', () => {
        expect(leanValueOf('a\tb')).toBe('Value.str "a\\tb"')
        expect(leanValueOf('q"\\')).toBe('Value.str "q\\"\\\\"')
        expect(leanValueOf('\u0001')).toBe('Value.str "\\u0001"')
        expect(leanValueOf('é')).toBe('Value.str "é"')
    })
})

describe('the equality of two fill values', () => {
    /**
     * **Two fill values agree where the model reads one `Value`.** The host decides `fillEquals`
     * and the emitter prints `leanValueOf`, so the equality of the host is the equality of the
     * printed `Value`, over each kind that the emitter reads.
     */
    it('two fill values agree where the model reads one Value', () => {
        const number = (text: string) => orThrow(DynamoNumber.from(text))
        const values: unknown[] = [
            'rex',
            'fido',
            '',
            true,
            false,
            null,
            undefined,
            number('1'),
            number('1.50'),
            number('2'),
            new Uint8Array([1, 2]),
            new Uint8Array([1, 3]),
            new Set(['a', 'b']),
            new Set(['a']),
            new Set([number('1'), number('2')]),
            [],
            ['rex'],
            ['rex', 'fido'],
            ['fido', 'rex'],
            {},
            { nick: 'rex' },
            { nick: 'rex', age: undefined },
            { nick: 'fido' },
            { nick: 'rex', tags: ['a'] },
        ]
        for (const one of values) {
            for (const other of values) {
                expect(
                    fillEquals(one, other),
                    `${String(one)} against ${String(other)}`,
                ).toBe(leanValueOf(one) === leanValueOf(other))
            }
        }
        // a `Finset` and a map have no order, and the printed text of each has one
        expect(
            fillEquals(
                { nick: 'rex', tags: ['a'] },
                { tags: ['a'], nick: 'rex' },
            ),
        ).toBe(true)
        expect(fillEquals(new Set(['a', 'b']), new Set(['b', 'a']))).toBe(true)
        expect(
            fillEquals(
                new Set([number('1'), number('2')]),
                new Set([number('2'), number('1')]),
            ),
        ).toBe(true)
    })
})

describe('a whole vector', () => {
    /**
     * The attribute is not an argument: it is read out of the library by running the encode the
     * theorem is about. That is what makes this a differential test rather than a restatement — a
     * change to a codec that changes what it writes makes the Lean file stop compiling, and no
     * human has to remember to update an expected value.
     */
    it('takes its right-hand side from the library, not from the caller', () => {
        const emitted = leanVector({
            name: 'scalar_string',
            codec: erase(string),
            value: 'hello',
        })
        expect(emitted).toContain('theorem scalar_string :')
        expect(emitted).toContain(
            '(Closed.meaning (libTable noCallers) (⟨1, (fun i => match i with | ⟨0, _⟩ => (Scoped.Term.string : Scoped.Term 1 0) | ⟨_ + 1, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left _ _))), 0⟩ : Closed)).e',
        )
        expect(emitted).toContain('(Value.str "hello")')
        expect(emitted).toContain('(some (Attr.s "hello")) = .same')
    })

    /**
     * The same claim in the older protocol, an equation that a tactic proves. A family that reads
     * only the meaning states the equation on `Closed.meaning`, and the generated file carries the
     * tactic. The protocol cannot state a refusal. On a map `rfl` does not fail but diverges, so
     * the protocol is not the default.
     */
    it('still emits the bare equation when asked for it', () => {
        const emitted = leanVector(
            { name: 'scalar_string', codec: erase(string), value: 'hello' },
            'equation',
        )
        expect(emitted).toContain('= some (Attr.s "hello")')
        expect(emitted).not.toContain('check ')
        expect(emitted.trimEnd().endsWith('vector')).toBe(true)
    })

    it('sanitizes a name into a Lean identifier', () => {
        expect(
            leanVector({
                name: 'set of string',
                codec: erase(string),
                value: 'x',
            }),
        ).toContain('theorem set_of_string :')
    })

    it('imports the comparator the default protocol is cashed against', () => {
        const module = leanVectorModule([])
        expect(module).toContain('import Calculus.Bridge.Vectors')
        expect(module).toContain('namespace Calculus')
        expect(
            module.trimEnd().endsWith('end Calculus\n\n#assert_axioms_module'),
        ).toBe(true)
    })

    /** The equation protocol carries its own proof, so its preamble is the one with the tactic. */
    it('carries the tactic and the imports the equation protocol needs', () => {
        const module = leanVectorModule([], 'equation')
        expect(module).toContain('import Calculus.Dynamo.Alg.Frontier')
        expect(module).toContain('import Mathlib.Tactic.FinCases')
        expect(module).toContain('macro "vector" : tactic')
        expect(
            module.trimEnd().endsWith('end Calculus\n\n#assert_axioms_module'),
        ).toBe(true)
    })
})

/**
 * **The recursive schemas the host accepts**, each a cycle of term objects closed by a thunk below a
 * list or an object. The model states each as an entry of a scope, with a `ref` at the thunk.
 */
const recursive = scope({
    json: union([string, array(ref('json'))]),
    tree: object({ v: string, kids: array(ref('tree')) }),
    Category: object({
        name: string,
        children: optional(array(ref('Category'))),
    }),
    Tree: object({ name: string, children: optional(array(ref('Tree'))) }),
    /** A recursive union whose recursion sits under an optional field of an object. */
    underObject: union([string, object({ m: optional(ref('underObject')) })]),
    /** A recursive union of decimals: a library adapter below a binder. */
    decimalJson: union([decimal, array(ref('decimalJson'))]),
})
const json: AnyCodec = erase(recursive.json)
const tree: AnyCodec = erase(recursive.tree)
const { Category, Tree, decimalJson } = recursive
const underObject: AnyCodec = erase(recursive.underObject)

/**
 * **Two entries of one scope that read each other**: `A` reads `B` below a list, and `B` reads `A`
 * above every guard. So the closed codec holds one scope of two entries, and `A` comes first.
 */
const mutual = scope({
    A: object({ b: array(ref('B')) }),
    B: union([nullValue, ref('A')]),
})

/** The vector of the two entries, which the committed samples carry for the write and the read. */
const mutualSample: Vector = {
    name: 'mutual_scope',
    codec: erase(mutual.A),
    value: { b: [null, { b: [] }] },
}
/**
 * **A `ref` that names its own term**: no container sits between the binder and its variable.
 * The scope refuses the cycle at construction, so the term is built by hand, and the guard vector
 * states that the model refuses it too.
 */
const selfSlot: RefSlot = { name: 'Self' }
const selfTerm: Term = { kind: 'ref', slot: selfSlot }
selfSlot.bound = { Self: selfTerm }
const selfThunk: AnyCodec = erase(codecOfTerm(selfTerm))

/** The guard verdicts of the full cross product, beside the guard of each recursive admission. */
const fullGuards = [
    { name: 'self_thunk__unguarded', codec: selfThunk, guarded: false },
] as const

/**
 * **A `ref` that no scope binds**: a free variable. The `ref` has no target, so the host's tests read it as
 * a free variable, and the emitter prints a variable that no binder of the term binds. The host's
 * guard reads it as the root of the option, and the emitter states that reading for the guard.
 */
const undeclared = erase(ref('Undeclared'))
/** A caller's type guard over every number, and two caller adapters to a number. */
const anyNumber = (value: number): value is number => typeof value === 'number'
const textNumber = held(string, number, {
    encode: (value: number) => String(value),
    decode: (text: string) => Number(text),
})
const decimalNumber = held(decimal, number, {
    encode: (value: number) => String(value),
    decode: (text: string) => Number(text),
})
/** A set of a caller's adapter: the caller side of a set needs a refinement to have a set. */
const textNumbers = set(refine(textNumber, anyNumber))
const decimalNumbers = set(refine(decimalNumber, anyNumber))
/** A caller's type guard over text, which the model names by no predicate. */
const nonEmpty = (value: string): value is string => value.length > 0
/** A caller's type guard that asks the shipped `isNumeral`, and is itself the caller's closure. */
const numeralText = (value: string): value is string => isNumeral(value)

/**
 * The vectors in the committed sample, in the order they appear there.
 *
 * Chosen to cover one of each *shape the emitter has a branch for*, not one of each codec: the
 * emitter's branches are where it can be wrong, and the model's branches are where the two can
 * disagree. Every one of these has been checked against a real `Calculus` build.
 */
export const sampleVectors: readonly Vector[] = [
    { name: 'scalar_string', codec: erase(string), value: 'hello' },
    { name: 'scalar_decimal', codec: erase(decimal), value: '1.5' },
    { name: 'scalar_boolean', codec: erase(boolean), value: true },
    {
        name: 'scalar_binary',
        codec: erase(binary),
        value: new Uint8Array([0, 127, 255]),
    },
    { name: 'scalar_null', codec: erase(nullValue), value: null },
    {
        name: 'scalar_number',
        codec: erase(dynamoNumber),
        value: orThrow(DynamoNumber.from('1.5')),
    },
    // a shipped predicate, so the model names it, and a stored numeral, so the predicate holds
    {
        name: 'refine_stored_numeral',
        codec: erase(refine(decimal, isStoredNumeral as never)),
        value: '1.5',
    },
    {
        name: 'literal_alternatives',
        codec: erase(string('A', 'B')),
        value: 'B',
    },
    {
        name: 'literal_decimal',
        codec: erase(decimal('1', '2.5')),
        value: '2.5',
    },
    // one alternative in the BMP and one above `U+FFFF`, which is where no escape is correct
    {
        name: 'literal_non_ascii',
        codec: erase(string('⊥', '𝔸')),
        value: '𝔸',
    },
    {
        name: 'literal_binary',
        codec: erase(binary(new Uint8Array([0, 127, 255]))),
        value: new Uint8Array([0, 127, 255]),
    },
    {
        name: 'set_of_string',
        codec: erase(set(string)),
        value: new Set(['b', 'a']),
    },
    /**
     * A set over a **literal** element: the set of the union of the literals, with the
     * restriction at the element.
     */
    {
        name: 'set_of_literal',
        codec: erase(set(string('a', 'b'))),
        value: new Set(['b', 'a']),
    },
    // **at the native, not at `decimal`.** `set(decimal)` is an adapter over this one, and the
    // model has no name for a set-level pair yet, so the vector states the base the model has
    {
        name: 'set_of_number',
        codec: erase(set(dynamoNumber)),
        value: new Set([
            orThrow(DynamoNumber.from('1.5')),
            orThrow(DynamoNumber.from('2')),
        ]),
    },
    { name: 'array_of_string', codec: erase(array(string)), value: ['a', 'b'] },
    /**
     * **The two shapes that put `meetLists` and the common lengths of two spreading shapes to the
     * model.**
     *
     * Before these, every list in the corpus was `array` or `tuple`: three shapes with a spread
     * and an empty prefix and suffix, and one with a prefix of two and no spread. So the rows of
     * two spreading shapes were only ever asked about a shape against itself, and the
     * fixed-arity branch only ever answered `never`. The bridge never asked the model about a
     * suffix, about a flattening that survives, or about the refusal at all.
     *
     * These two are the smallest pair that asks all four, and it takes two because the refusal
     * needs *two* shapes neither of which dominates. Against the corpus they state:
     * the meet of a prefix against a plain spread, where the prefix side dominates
     * (`array_of_string`); the meet against a fixed arity that **flattens and survives**
     * (`list_spread_suffix` against `tuple_pair`, which answers the tuple itself); and the
     * window where neither dominates, `p1 s0` against `p0 s1`, which answers `none`.
     * The disjointness row of that window reads the lengths one and two.
     */
    {
        name: 'list_prefix_spread',
        codec: erase(list(string, spread(string))),
        value: ['a', 'b', 'c'],
    },
    {
        name: 'list_spread_suffix',
        codec: erase(list(spread(string), boolean)),
        value: ['a', 'b', true],
    },
    { name: 'array_empty', codec: erase(array(string)), value: [] },
    {
        name: 'tuple_pair',
        codec: erase(list(string, boolean)),
        value: ['a', true],
    },
    {
        name: 'open_of_string',
        codec: erase(object([string, optional(string)])),
        value: { a: 'x', b: 'y' },
    },
    {
        name: 'open_empty',
        codec: erase(object([string, optional(string)])),
        value: {},
    },
    {
        name: 'object_two_fields',
        codec: erase(object({ a: string, b: boolean })),
        value: { a: 'x', b: true },
    },
    {
        name: 'object_optional_absent',
        codec: erase(object({ a: string, b: optional(boolean) })),
        value: { a: 'x' },
    },
    {
        name: 'object_fallback_present',
        codec: erase(
            object({
                a: fill(string, 'stand-in'),
            }),
        ),
        value: { a: 'x' },
    },
    {
        name: 'object_open',
        codec: erase(object({ a: string }, [string, optional(boolean)])),
        value: { a: 'x', z: true },
    },
    {
        name: 'object_nested',
        codec: erase(object({ a: object({ b: string }) })),
        value: { a: { b: 'x' } },
    },
    /**
     * **Two open objects, each with a refinement.** Both meet an object at `none`, because the model refuses a pair unless both open blocks are absent. The
     * bridge asserts that refusal in both orders.
     */
    {
        name: 'open_of_restricted_set',
        codec: erase(object([string, optional(set(string('a', 'b')))])),
        value: { a: new Set(['a']) },
    },
    {
        name: 'object_restricted_rest',
        codec: erase(
            object({ a: set(string('b', 'c')) }, [
                string,
                optional(set(string('b', 'c'))),
            ]),
        ),
        value: { a: new Set(['b']), z: new Set(['c']) },
    },
    {
        name: 'map_inside_a_list',
        codec: erase(array(object([string, optional(string)]))),
        value: [{ a: 'x' }],
    },
    /**
     * **An object that declares a name reduces inside a list.** The `vector` tactic splits the list
     * before `rfl`, because `rfl` on the whole list cannot reduce the lookup at a declared name.
     * Under a tactic that runs `rfl` first, both vectors exhaust the heartbeat budget.
     */
    {
        name: 'object_with_a_name_inside_a_list',
        codec: erase(array(object({ a: string }))),
        value: [{ a: 'x' }],
    },
    {
        name: 'open_object_absent_name_inside_a_list',
        // `array` refuses this object at the type level: an optional name beside an open rest
        // writes `undefined` into the index signature of the attribute. The element is erased
        codec: erase(
            array(
                erase(
                    object({ a: string, b: optional(boolean) }, [
                        string,
                        optional(boolean),
                    ]),
                ),
            ),
        ),
        value: [{ a: 'x', z: true }],
    },
    {
        name: 'union_of_two',
        codec: erase(union([string, boolean])),
        value: true,
    },
    { name: 'nullable_null', codec: erase(nullable(string)), value: null },
    // **The vector pass 7 owed.** Two object options with the *same* names, told apart by a
    // required literal and by nothing else. The names alone resolve neither, and admission by
    // attempt resolves both, because one option admits the value. Nothing in this corpus
    // exercised the literal half of admission before, which is why the bridge passed unchanged
    // while the model gained it.
    {
        name: 'union_by_literal',
        codec: erase(
            union([
                object({ kind: string('a'), x: string }),
                object({ kind: string('b'), x: boolean }),
            ]),
        ),
        value: { kind: 'a', x: 'v' },
    },
    {
        name: 'discriminated_union',
        codec: erase(
            discriminatedUnion('kind', [
                object({ kind: string('a'), x: string }),
                object({ kind: string('b'), y: boolean }),
            ]),
        ),
        value: { kind: 'a', x: 'v' },
    },
    // a meet at disjoint names, so the bridge sees a product: the merged body is an ordinary `object` term
    {
        name: 'product_two_objects',
        codec: erase(meet(object({ a: string }), object({ n: boolean }))),
        value: { a: 'x', n: true },
    },
    // the distribution: a meet over a union of objects is a flat union of the merges
    {
        name: 'product_union_object',
        codec: erase(
            meet(
                union([object({ a: string }), object({ b: boolean })]),
                object({ n: decimal }),
            ),
        ),
        value: { a: 'x', n: '1' },
    },
    // and the fold, left
    {
        name: 'product_three',
        codec: erase(
            meet(
                object({ p: string }),
                object({ q: boolean }),
                object({ r: decimal }),
            ),
        ),
        value: { p: 'x', q: true, r: '1' },
    },
    // **a two-key dissection**, which is a union of three objects each pinning two required
    // literals. Built through `discriminatedUnion`, where it used to be a hand-written term: there is one sum
    // now, so the builder's result is an ordinary union and the public surface makes it
    {
        name: 'dunion_two_keys',
        codec: erase(
            discriminatedUnion(
                ['kind', 'size'],
                [
                    object({
                        kind: string('pet'),
                        size: string('small'),
                        toy: string,
                    }),
                    object({
                        kind: string('pet'),
                        size: string('large'),
                        pen: string,
                    }),
                ],
            ),
        ),
        value: { kind: 'pet', size: 'small', toy: 'ball' },
    },
    { name: 'opaque_map', codec: erase(opaque), value: { a: 'x' } },
    {
        name: 'lazy_string',
        codec: erase(scope({ At: ref('S'), S: string }).At),
        value: 'x',
    },
    { name: 'recursive_json', codec: json, value: ['a', ['b', []]] },
    {
        name: 'recursive_tree',
        codec: tree,
        value: { v: 'r', kids: [{ v: 'c', kids: [] }] },
    },
    {
        name: 'recursive_category',
        codec: erase(Category),
        value: { name: 'pets', children: [{ name: 'dogs' }] },
    },
    {
        name: 'recursive_tree_optional',
        codec: erase(Tree),
        value: { name: 'root' },
    },
]

/**
 * The refusal corpus, both readings of it.
 *
 * {@link allRefusals} is every pair from the positive corpus the codec refuses — the full cross
 * product, which `scripts/gate.sh` generates and elaborates. {@link sampleRefusals} is the
 * readable subset committed to `lean.sample*.lean`: **one per codec kind**, the first corpus value
 * that codec turns down. The subset says its own size against the full count in the file header,
 * because a subset that does not say it is one is the same defect as a count nobody can reproduce.
 *
 * `number` is in the codec list and in no positive vector, which is the point: `Term.number` is a
 * closed term whose *values* are unwritable, so it has refusals and no agreements.
 *
 * `opaque` is the one codec with **no** refusal, and that is a result rather than a gap: it is the
 * fixpoint of everything self-identifying, so it admits every value in this corpus. A codec that
 * refuses nothing contributes no refusal vector, and the subset says one less than the whole
 * for that reason.
 */
const refusalCodecs: readonly (readonly [string, AnyCodec])[] = [
    ...sampleVectors.map((v) => [v.name, v.codec] as const),
    ['never', erase(never)] as const,
    // a refusal vector states the term and no value, so a codec whose *term* the model cannot
    // spell states nothing here either. The read-side test pins that the corpus holds none
].filter(([cn, codec]) => statesTerm(codec, cn))

export const allRefusals = (): readonly Refusal[] => {
    const out: Refusal[] = []
    for (const [cn, codec] of refusalCodecs) {
        for (const vector of sampleVectors) {
            if (accepts(codec, vector.value)) continue
            out.push({
                name: `${cn}__refuses__${vector.name}`,
                codec,
                value: vector.value,
            })
        }
    }
    return out
}

/**
 * The other half of the cross product: every pair that the codec admits, off the diagonal, as a
 * positive vector. A refusal list alone checks one direction: a refusal that turns into an admission
 * leaves the list and fails nothing. With both lists, each cross pair carries the host verdict, and
 * a flip either way stops the gate's file elaborating. The diagonal is the committed sample already.
 */
export const allAdmissions = (): readonly Vector[] => {
    const out: Vector[] = []
    for (const [cn, codec] of refusalCodecs) {
        for (const vector of sampleVectors) {
            if (cn === vector.name || !accepts(codec, vector.value)) continue
            out.push({
                name: `${cn}__admits__${vector.name}`,
                codec,
                value: vector.value,
            })
        }
    }
    return out
}

/** Whether the emitter can state this codec's term at all, which is a different axis from its
 * value. The read-side test pins that every corpus entry passes it. */
const emittable = (one: Vector): boolean => statesTerm(one.codec, one.name)

/**
 * The **read** vectors the committed sample carries: the same "one per kind" rule the refusals use.
 *
 * `.readvectors.lean` holds each emittable vector and the gate elaborates every one. A sample is for reading, so
 * it takes the ground scalars, one container, one object and one union — enough that a reader sees
 * what the shape of a read vector is without scrolling through the corpus.
 */
const readSample: readonly Vector[] = sampleVectors.filter((one) =>
    [
        'scalar_string',
        'scalar_boolean',
        'set_of_string',
        'array_of_string',
        'object_two_fields',
        'union_of_two',
    ].includes(one.name),
)

export const sampleRefusals: readonly Refusal[] = refusalCodecs.flatMap(
    ([cn, codec]) => {
        const first = sampleVectors.find((v) => !accepts(codec, v.value))
        return first
            ? [
                  {
                      name: `${cn}__refuses__${first.name}`,
                      codec,
                      value: first.value,
                  },
              ]
            : []
    },
)

describe('the `check` protocol', () => {
    /**
     * The second protocol exists because `formal/Calculus/Bridge/Vectors.lean` does — a hand-written
     * three-valued comparator with `check_same` proved about it, so `.same` is a *proof* of
     * equality and not a comparator's opinion. Where it is available it is the better target: no
     * tactic, no `funext` gymnastics, and it can state a negative vector, which an equation cannot.
     *
     * The fuel is computed from the attribute rather than fixed generously, because `aeq` recurses
     * on the budget — only structural recursion reduces in the kernel — so the emitter owes it a
     * number. One layer per `L` or `M`, one for the scalar at the bottom.
     */
    it('states the claim through `check`, with fuel for the attribute it wrote', () => {
        expect(
            leanVector(
                { name: 'scalar', codec: erase(string), value: 'x' },
                'check',
            ),
        ).toContain('check 1')
        expect(
            leanVector(
                {
                    name: 'nested',
                    codec: erase(object({ a: object({ b: string }) })),
                    value: { a: { b: 'x' } },
                },
                'check',
            ),
        ).toContain('check 3')
        expect(
            leanVector(
                { name: 'scalar', codec: erase(string), value: 'x' },
                'check',
            ).trimEnd(),
        ).toMatch(/= \.same := kernel_rfl%$/)
    })

    it('imports the comparator instead of carrying a tactic', () => {
        const module = leanVectorModule([], 'check')
        expect(module).toContain('import Calculus.Bridge.Vectors')
        expect(module).not.toContain('macro "vector"')
    })
})

/**
 * A string that an older encoding also read. The older reader is caller code, so a verdict binds it
 * as a variable; the corpus pairs it with the bottom, a disjoint scalar, its own scalar, and itself.
 */
const migratedString = erase(
    legacy({
        current: string,
        older: held(decimal, {
            encode: () => '0',
            decode: () => 'older' as string,
        }),
    }),
)
/**
 * A field that reads an absent name as a fill value. The corpus pairs it with the two verdicts the
 * host pins (a closed object that requires another name; an `optional` and a `req` field at the
 * same name) and with each row of the fill value test: beside `req`, beside `optional`, and beside a
 * closed body.
 */
const filled = erase(object({ a: fill(string, 'stand-in') }))
/**
 * A fill value that one value states twice: a second codec with the text of `filled`, a third with
 * another text, and two with an object constant, equal at one value and apart at two objects.
 */
const filledAgain = erase(object({ a: fill(string, 'stand-in') }))
const filledOther = erase(object({ a: fill(string, 'other') }))
const nameOf = (nick: string) =>
    erase(
        object({
            a: fill(object({ nick: string }), { nick }),
        }),
    )
/**
 * Two pairs that the generated pool found, each where the host and the model disagreed before a
 * fix. An `undefinable` field is the model's `optional`, so the field is apart from a required
 * field whose term is disjoint. A legacy read of `decimal` holds a `held`, and its caller view is
 * the view of `decimal`, so a required boolean keeps the two views apart.
 */
const undefinableBoolean = erase(object({ a: undefinable(boolean) }))
/**
 * Two options that share a node, which two scopes refuse and one scope accepts: one adapter under
 * two objects, under two lists, and one entry through two `ref`s. The two options sit in one term,
 * so lexical scope binds each name once for both. Two declarations of one adapter, and two nodes of
 * one structure, are two nodes, and the two scopes refuse them as before.
 */
const sharedNode = legacy({ current: string, older: string })
const sharedRefs = (() => {
    const { Pair } = scope({
        Node: object({ v: legacy({ current: string, older: string }) }),
        Pair: union([ref('Node'), ref('Node')]),
    })
    const options = (
        Pair as unknown as {
            readonly def: { readonly options: readonly Term[] }
        }
    ).def.options
    return options.map((option) => erase(codecOfTerm(option)))
})()
const twoFields = erase(object({ a: string, n: boolean }))
const legacyDecimalRestNumber = erase(
    object(
        {
            a: legacy({
                current: decimal,
                older: held(binary, {
                    encode: () => new Uint8Array(),
                    decode: () => '1' as string,
                }),
            }),
        },
        [string, optional(number)],
    ),
)
const fillPairs = <P>(
    sep: string,
    make: (name: string, left: AnyCodec, right: AnyCodec) => P,
): P[] => [
    make(`stand_in${sep}priced`, filled, erase(object({ b: decimal }))),
    make(
        `stand_in${sep}optional_boolean`,
        filled,
        erase(object({ a: optional(boolean) })),
    ),
    make(`stand_in${sep}req_boolean`, filled, erase(object({ a: boolean }))),
    make(`stand_in${sep}req_string`, filled, erase(object({ a: string }))),
    make(`stand_in${sep}empty_object`, filled, erase(object({}))),
    make(`stand_in${sep}stand_in`, filled, filledAgain),
    make(`stand_in${sep}other_stand_in`, filled, filledOther),
    make(`object_stand_in${sep}object_stand_in`, nameOf('rex'), nameOf('rex')),
    make(
        `object_stand_in${sep}other_object_stand_in`,
        nameOf('rex'),
        nameOf('fido'),
    ),
]

const legacyPairs = <P>(
    sep: string,
    make: (name: string, left: AnyCodec, right: AnyCodec) => P,
): P[] => [
    make(`migrated_string${sep}never`, migratedString, erase(never)),
    make(`migrated_string${sep}scalar_number`, migratedString, erase(number)),
    make(`migrated_string${sep}scalar_string`, migratedString, erase(string)),
    make(
        `migrated_string${sep}migrated_string`,
        migratedString,
        migratedString,
    ),
]

/**
 * Every option pair the corpus offers. `leanGraphOf` is what bounds it: a pair either side of which
 * is term-inexpressible cannot be put to the model at all.
 */
const separationPairs = (): readonly Separation[] => {
    const codecs: readonly (readonly [string, AnyCodec])[] = [
        ...sampleVectors.map((v) => [v.name, v.codec] as const),
        ['never', erase(never)] as const,
    ]
    const out: Separation[] = []
    for (let x = 0; x < codecs.length; x++) {
        for (let y = x + 1; y < codecs.length; y++) {
            const [an, left] = codecs[x] as readonly [string, AnyCodec]
            const [bn, right] = codecs[y] as readonly [string, AnyCodec]
            try {
                leanGraphOf(left, an)
                leanGraphOf(right, bn)
            } catch {
                continue
            }
            out.push({ name: `${an}__vs__${bn}`, left, right })
        }
    }
    // two numeric literal sets, one under the `decimal` adapter, which the disjointness test of
    // two numbers separates. No sample pairs a numeric literal with a literal decimal
    const numeral = (text: string) => orThrow(DynamoNumber.from(text))
    out.push({
        name: 'pinned_numerals__vs__literal_decimal_23',
        left: erase(dynamoNumber(numeral('0'), numeral('1'))),
        right: erase(decimal('2', '3')),
    })
    // a literal string beside a literal decimal of the same texts: both write "1", at S and at N
    out.push({
        name: 'literal_strings_12__vs__literal_decimal_12',
        left: erase(string('1', '2.5')),
        right: erase(decimal('1', '2.5')),
    })
    // a literal decimal beside a wider literal decimal: one adapter, and each side of the first is
    // below one option of a union of literals on the second
    out.push({
        name: 'literal_decimal_1__vs__literal_decimal_12',
        left: erase(decimal('1')),
        right: erase(decimal('1', '2.5')),
    })
    // a caller's closure refinement beside a list of adapters. The meet answers the bottom,
    // because `string` meets the list at the bottom, so the verdict holds at every closure
    out.push({
        name: 'numeral_text__vs__array_of_decimal',
        left: refine(string, numeralText),
        right: array(decimal),
    })
    // a caller's closure refinement of text beside the text adapter: both write a string
    out.push({
        name: 'caller_text__vs__scalar_decimal',
        left: refine(string, nonEmpty),
        right: decimal,
    })
    // a set of a caller's adapter beside three sets: the caller sides of two such sets meet at
    // the sets of numbers
    out.push(
        {
            name: 'text_numbers__vs__decimal_numbers',
            left: textNumbers,
            right: decimalNumbers,
        },
        {
            name: 'text_numbers__vs__decimal_set',
            left: textNumbers,
            right: set(decimal),
        },
        {
            name: 'text_numbers__vs__string_set',
            left: textNumbers,
            right: set(string),
        },
    )
    // a library adapter below a binder, beside three partners
    out.push(
        {
            name: 'recursive_decimal_json__vs__scalar_binary',
            left: decimalJson,
            right: binary,
        },
        {
            name: 'recursive_decimal_json__vs__scalar_string',
            left: decimalJson,
            right: string,
        },
        {
            name: 'recursive_decimal_json__vs__never',
            left: decimalJson,
            right: never,
        },
    )
    out.push(
        ...legacyPairs('__vs__', (name, left, right) => ({
            name,
            left,
            right,
        })),
        ...fillPairs('__vs__', (name, left, right) => ({
            name,
            left,
            right,
        })),
        {
            name: 'two_fields__vs__legacy_decimal_rest_number',
            left: twoFields,
            right: legacyDecimalRestNumber,
        },
        {
            name: 'object_over_shared_node__vs__object_over_shared_node',
            left: erase(object({ v: sharedNode })),
            right: erase(object({ v: sharedNode })),
        },
        {
            name: 'array_of_shared_node__vs__array_of_shared_node',
            left: erase(array(sharedNode)),
            right: erase(array(sharedNode)),
        },
        {
            name: 'ref_to_shared_entry__vs__ref_to_shared_entry',
            left: sharedRefs[0] as AnyCodec,
            right: sharedRefs[1] as AnyCodec,
        },
        {
            name: 'object_over_two_adapters__vs__object_over_two_adapters',
            left: erase(
                object({
                    v: legacy({ current: string, older: string }),
                }),
            ),
            right: erase(
                object({
                    v: legacy({ current: string, older: string }),
                }),
            ),
        },
    )
    return out
}

/**
 * Every pair of corpus terms, for the disjointness differential.
 *
 * Bounded the same way the separation pairs are — a term the emitter has no closed expression for
 * cannot be put to the model. The bound is a skip and not a failure.
 *
 * Every pair is emitted, the declines included: `false` states nothing about a pair, and a port
 * that answered `true` where the model answers `false` would be unsound.
 */
const disjointPairs = (): readonly DisjointPair[] => {
    const codecs: readonly (readonly [string, AnyCodec])[] = [
        ...sampleVectors.map((v) => [v.name, v.codec] as const),
        ['never', erase(never)] as const,
    ]
    const out: DisjointPair[] = []
    for (let x = 0; x < codecs.length; x++) {
        for (let y = x + 1; y < codecs.length; y++) {
            const [an, left] = codecs[x] as readonly [string, AnyCodec]
            const [bn, right] = codecs[y] as readonly [string, AnyCodec]
            const one: DisjointPair = {
                name: `${an}__disjoint__${bn}`,
                left,
                right,
            }
            try {
                disjointRows([one]).rows(leanShapes(() => 'f'))
            } catch {
                continue
            }
            out.push(one)
        }
    }
    // two recursive unions whose bodies share `string`, and the same pair under one required field
    out.push(
        {
            name: 'recursive_json__disjoint__recursive_under_object',
            left: json,
            right: underObject,
        },
        {
            name: 'field_json__disjoint__field_under_object',
            left: erase(object({ a: json as never })),
            right: erase(object({ a: underObject as never })),
        },
    )
    out.push(
        ...legacyPairs('__disjoint__', (name, left, right) => ({
            name,
            left,
            right,
        })),
        ...fillPairs('__disjoint__', (name, left, right) => ({
            name,
            left,
            right,
        })),
        {
            name: 'undefinable_boolean__disjoint__req_string',
            left: undefinableBoolean,
            right: erase(object({ a: string })),
        },
        {
            name: 'two_fields__disjoint__legacy_decimal_rest_number',
            left: twoFields,
            right: legacyDecimalRestNumber,
        },
    )
    return out
}

/**
 * **The two read decisions that no other row reaches**: a refinement and the bottom.
 *
 * A refinement reads with the inner codec, then asks the predicate. The rows carry the shipped
 * `isNumeral`, and a caller's predicate, which the theorem binds as a variable. The bottom reads
 * nothing, so each row puts `never` at a position that a read reaches.
 */
const readDecisions: readonly (readonly [string, AnyCodec])[] = [
    ['refine_string_isNumeral', erase(refine(string, isNumeral as never))],
    ['refine_string_caller', erase(refine(string, nonEmpty))],
    [
        'refine_decimal_isStoredNumeral',
        erase(refine(decimal, isStoredNumeral as never)),
    ],
    ['never', erase(never)],
    ['array_never', erase(array(never))],
    ['object_optional_never', erase(object({ a: optional(never) }))],
]

/**
 * Every (codec, attribute) pair the corpus offers, for the read-side differential.
 *
 * The attributes are what the corpus actually *writes*, plus six raw shapes for the members no
 * corpus vector produces alone. Bounded by `leanAttrOf` the way the pairs are bounded by
 * `leanGraphOf`: an attribute the model has no closed expression for cannot be put to it.
 */
const readVerdicts = (): readonly ReadVerdict[] => {
    const codecs: readonly (readonly [string, AnyCodec])[] = [
        ...sampleVectors.map((v) => [v.name, v.codec] as const),
        ...readDecisions,
    ]
    const attributes: [string, AttributeValue][] = []
    for (const v of sampleVectors) {
        try {
            attributes.push([
                v.name,
                v.codec.unsafeEncode(v.value as never) as AttributeValue,
            ])
        } catch {
            // a value its own codec refuses writes no attribute to read back
        }
    }
    attributes.push(['raw_S', { S: 'x' } as AttributeValue])
    attributes.push(['raw_N', { N: '1.5' } as AttributeValue])
    attributes.push(['raw_BOOL', { BOOL: true } as AttributeValue])
    attributes.push(['raw_NULL', { NULL: true } as AttributeValue])
    attributes.push(['raw_L_empty', { L: [] } as AttributeValue])
    attributes.push(['raw_M_empty', { M: {} } as AttributeValue])
    // an attribute that each predicate of `readDecisions` admits, and one that each refuses
    attributes.push(['raw_S_numeral', { S: '12' } as AttributeValue])
    attributes.push(['raw_S_empty', { S: '' } as AttributeValue])
    // no non-stored numeral: a term reads each well-formed numeral, `storeCodec` states the stored form, and the host refuses at its read
    attributes.push(['raw_L_string', { L: [{ S: 'x' }] } as AttributeValue])
    attributes.push(['raw_M_a', { M: { a: { S: 'x' } } } as AttributeValue])

    const out: ReadVerdict[] = []
    for (const [cn, codec] of codecs) {
        for (const [an, attribute] of attributes) {
            const one = { name: `${cn}__reads__${an}`, codec, attribute }
            try {
                readVerdictRows([one]).rows(leanShapes(() => 'f'))
            } catch (error) {
                if (error instanceof LeanUnemittable) continue
                throw error
            }
            out.push(one)
        }
    }
    return out
}

/**
 * The unions this bridge resolves, and why they are a list rather than the corpus.
 *
 * `sampleVectors` carries two — `union_of_two` and `discriminated_union` — and both are already
 * pinned in the committed sample. These widen that: the pair `ff75c6b` un-refused
 * (`set(string)`/`set(number)`, which the certificate certifies), objects chosen by name, two literals,
 * a `nullValue` arm, an `optional` inside a variant, and a three-way `dunion`. Every one is legal
 * at the declaration and emittable.
 */
const resolutionUnions = (): readonly (readonly [string, AnyCodec])[] => [
    ['u_string_boolean', erase(union([string, boolean]))],
    ['u_string_null', erase(union([string, nullValue]))],
    ['u_setstring_setnumber', erase(union([set(string), set(dynamoNumber)]))],
    [
        'u_objects_by_name',
        erase(union([object({ a: string }), object({ b: boolean })])),
    ],
    ['u_literal_pair', erase(union([string('A'), string('B')]))],
    // **the slice, as a term the model can read.** An extraction is a `union` over the members it
    // kept, so what the bridge elaborates here is the filter of the options by `Calculus.Closed.belowAt`, spelled as
    // an ordinary union — which is the whole claim: the slice builds no new kind of term
    [
        'u_extracted',
        erase(
            extract(
                union([
                    object({ kind: string('a'), x: string }),
                    object({ kind: string('b'), x: boolean }),
                    object({ kind: string('c'), x: decimal }),
                ]),
                object({ kind: string('a', 'b') }),
            ),
        ),
    ],
    [
        'u_objects_by_literal',
        erase(
            union([
                object({ kind: string('a'), x: string }),
                object({ kind: string('b'), x: boolean }),
            ]),
        ),
    ],
    [
        'u_optional_inner',
        erase(union([string, object({ z: optional(boolean) })])),
    ],
    [
        'd_two_variants',
        erase(
            discriminatedUnion('kind', [
                object({ kind: string('a'), x: string }),
                object({ kind: string('b'), y: boolean }),
            ]),
        ),
    ],
    [
        'd_three_variants',
        erase(
            discriminatedUnion('t', [
                object({ t: string('p'), v: string }),
                object({ t: string('q'), v: boolean }),
                object({ t: string('r'), v: decimal }),
            ]),
        ),
    ],
]

const writeResolutions = (): readonly Resolution[] =>
    resolutionUnions().flatMap(([un, u]) =>
        sampleVectors.flatMap((v) => {
            try {
                leanValueOf(v.value, v.name)
            } catch {
                return []
            }
            return [{ name: `ur_${un}__${v.name}`, union: u, value: v.value }]
        }),
    )

const readResolutions = (): readonly ReadResolution[] => {
    const attributes: [string, AttributeValue][] = []
    for (const v of sampleVectors) {
        try {
            attributes.push([
                v.name,
                v.codec.unsafeEncode(v.value as never) as AttributeValue,
            ])
        } catch {
            // a value its own codec refuses writes no attribute to read back
        }
    }
    attributes.push(['raw_S', { S: 'x' } as AttributeValue])
    attributes.push(['raw_BOOL', { BOOL: true } as AttributeValue])
    attributes.push(['raw_NULL', { NULL: true } as AttributeValue])
    return [
        ...resolutionUnions().flatMap(([un, u]) =>
            attributes.flatMap(([an, attribute]) => {
                try {
                    leanAttrOf(attribute, an)
                } catch {
                    return []
                }
                return [{ name: `rr_${un}__${an}`, union: u, attribute }]
            }),
        ),
        // the read value at an absent fill name: the fill value, which a read vector cannot reach,
        // because the codec's own encode always writes the name
        {
            name: 'rr_stand_in__open_empty',
            union: filled,
            attribute: { M: {} },
        },
    ]
}

/**
 * The dissections whose index the read through an item reaches, and the items put to each.
 *
 * Three dissections carry the probed rows: a tag at `string`, a tag at `decimal`, and two keys.
 * Each row holds an item that a member reads, or an item that the index refuses: a tag that names
 * no member, an absent tag, a tag in the wrong attribute member, a combination of tags that no
 * member carries, and an item that the chosen member refuses. Each numeral is a stored numeral,
 * because the host refuses any other.
 */
const dissections = (): readonly (readonly [
    string,
    Dissection,
    readonly (readonly [string, Readonly<Record<string, AttributeValue>>])[],
])[] => {
    const s = (value: string) => ({ S: value }) as AttributeValue
    const n = (value: string) => ({ N: value }) as AttributeValue
    return [
        [
            'tag_string',
            dissection(
                discriminatedUnion('k', [
                    object({ k: string('A'), x: string }),
                    object({ k: string('B'), y: string }),
                ]),
            ),
            [
                ['found_A', { k: s('A'), x: s('p') }],
                ['found_B', { k: s('B'), y: s('p') }],
                ['not_variant', { k: s('C'), x: s('p') }],
                ['tag_absent', { x: s('p') }],
                [
                    'tag_bool',
                    { k: { BOOL: true } as AttributeValue, x: s('p') },
                ],
                ['tag_as_n', { k: n('5'), x: s('p') }],
                ['member_refuses', { k: s('A'), y: s('p') }],
            ],
        ],
        [
            'tag_decimal',
            dissection(
                discriminatedUnion('k', [
                    object({ k: decimal('1'), x: string }),
                    object({ k: decimal('2'), y: string }),
                ]),
            ),
            [
                ['found_1', { k: n('1'), x: s('p') }],
                ['found_2', { k: n('2'), y: s('p') }],
                ['tag_as_s', { k: s('1'), x: s('p') }],
            ],
        ],
        [
            'two_keys',
            dissection(
                discriminatedUnion(
                    ['k', 'j'],
                    [
                        object({ k: string('A'), j: string('X'), x: string }),
                        object({ k: string('B'), j: string('X'), y: string }),
                        object({ k: string('A'), j: string('Y'), z: string }),
                    ],
                ),
            ),
            [
                ['found_AX', { k: s('A'), j: s('X'), x: s('p') }],
                ['found_BX', { k: s('B'), j: s('X'), y: s('p') }],
                ['found_AY', { k: s('A'), j: s('Y'), z: s('p') }],
                ['no_combination', { k: s('B'), j: s('Y'), y: s('p') }],
            ],
        ],
    ]
}

/** The public dissection, erased to the reading that the emitter takes. */
const dissection = (codec: unknown): Dissection => codec as Dissection

/**
 * Every read through the index of a dissection: the probed rows, and each other dissection of the
 * corpus at each item that the corpus writes.
 */
const itemReads = (): readonly ItemRead[] => {
    const items: [string, Readonly<Record<string, AttributeValue>>][] = []
    for (const v of sampleVectors) {
        try {
            const written = v.codec.unsafeEncode(v.value as never)
            if (written.M !== undefined) items.push([v.name, written.M])
        } catch {
            // a value its own codec refuses writes no item to read back
        }
    }
    const corpus: (readonly [string, Dissection])[] = [
        ...sampleVectors
            .filter((v) =>
                ['discriminated_union', 'dunion_two_keys'].includes(v.name),
            )
            .map((v) => [v.name, dissection(v.codec)] as const),
        ...resolutionUnions()
            .filter(([un]) => un.startsWith('d_'))
            .map(([un, u]) => [un, dissection(u)] as const),
    ]
    return [
        ...dissections().flatMap(([dn, d, rows]) =>
            rows.map(([an, item]) => ({
                name: `ir_${dn}__${an}`,
                dissection: d,
                item,
            })),
        ),
        ...corpus.flatMap(([dn, d]) =>
            items.map(([an, item]) => ({
                name: `ir_${dn}__${an}`,
                dissection: d,
                item,
            })),
        ),
    ]
}

describe('union resolution, model against library', () => {
    /**
     * **Coverage.** A positive vector is an agreement about which option answered, because the
     * attribute it names is the one that option produced. The value of this test is the corpus and
     * not the question: each new corpus entry adds the resolutions of the unions that it takes part
     * in.
     */
    it('the emitter drops no union resolution: it offers 450 write pairs and every one of 481 read pairs', () => {
        expect(writeResolutions().length).toBe(450)
        const reads = readResolutions()
        expect(reads.length).toBe(481)
        /**
         * **Every pair is stated, and no filter decides otherwise.** A read value with no Lean
         * form makes `leanValueOf` throw, so a pair becoming unstatable fails the emission rather
         * than leaving the module in silence.
         */
        const stated = resolutionRows([], reads, []).rows(leanShapes(() => 'f'))
        expect(stated.length).toBe(reads.length)
    })

    /**
     * The five a `Value` comparator closed, named — they read back to a map, whose `Value.map`
     * carries a function, and `aeq`/`check` compare `Attr` only. `veq` is that comparator and
     * these are the pairs it was built for, so they are pinned as **statable** rather than as a
     * shortfall, and pinned by the fact that they go through `vcheck`.
     */
    it('states the five map-valued reads that wanted `veq`', () => {
        const byName = new Map(
            readResolutions().map((one) => [one.name, one] as const),
        )
        for (const name of [
            'rr_u_objects_by_name__object_optional_absent',
            'rr_u_objects_by_name__object_fallback_present',
            'rr_u_objects_by_name__opaque_map',
            'rr_u_optional_inner__open_empty',
            'rr_d_two_variants__discriminated_union',
        ]) {
            const one = byName.get(name) as ReadResolution
            expect(
                readOf(() => one.union.decode(one.attribute as never)).did,
            ).toBe(true)
        }
    })

    it('reads an absent fill name as the fill value, not as a refusal', () => {
        const one = readResolutions().find(
            (r) => r.name === 'rr_stand_in__open_empty',
        )
        expect(
            one && readOf(() => one.union.decode(one.attribute as never)).read,
        ).toEqual({ a: 'stand-in' })
    })

    /**
     * **The index of a dissection reads an item as the union of its members reads the item.** The
     * host reads the tags and looks the member up. The model has no index: its union reads
     * `Attr.m` of the item. Each row states the read of the index as the read of the union, both
     * where a member reads the item and where the index refuses the item.
     */
    it('reads an item through the index of its tags as the union of its members reads it, and the emitter drops none of the 90 item reads', () => {
        const reads = itemReads()
        expect(reads.length).toBe(90)
        const byName = new Map(reads.map((one) => [one.name, one] as const))
        const didRead = (name: string) => {
            const one = byName.get(name) as ItemRead
            return readOf(() => itemOf(one.dissection).decode(one.item)).did
        }
        for (const name of [
            'ir_tag_string__found_A',
            'ir_tag_string__found_B',
            'ir_tag_decimal__found_1',
            'ir_tag_decimal__found_2',
            'ir_two_keys__found_AX',
            'ir_two_keys__found_BX',
            'ir_two_keys__found_AY',
        ]) {
            expect(didRead(name), name).toBe(true)
        }
        for (const name of [
            'ir_tag_string__not_variant',
            'ir_tag_string__tag_absent',
            'ir_tag_string__tag_bool',
            'ir_tag_string__tag_as_n',
            'ir_tag_string__member_refuses',
            'ir_tag_decimal__tag_as_s',
            'ir_two_keys__no_combination',
        ]) {
            expect(didRead(name), name).toBe(false)
        }
    })

    it('emits them for the gate to elaborate', () => {
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(
                join(process.cwd(), 'formal', '.resolutions.lean'),
                leanResolutionRowModule(
                    writeResolutions(),
                    readResolutions(),
                    itemReads(),
                ),
            )
        }
        const module = leanResolutionRowModule(
            writeResolutions(),
            readResolutions(),
            itemReads(),
        )
        expect(module).toContain('import Calculus.Bridge.Rows')
        expect(module).toContain('481 on the read side')
        expect(module).toContain('vcheck')
    })
})

/**
 * The codecs whose older reader the legacy read gate reaches.
 *
 * `literal_A` reads `A` at `N 1` and `B` at `N 2` from its older reader, and the current literal
 * writes `A` alone: the gate reads the first answer and refuses the second. `nested_A` puts the
 * gate under an object. `throws` and `undefined_reader` give no answer. The corpus adds its three
 * codecs with an older reader. `older_o` is the generated pool's older reader, which answers `'o'`
 * at every attribute, put over each codec of the corpus that reaches no cycle. A wall reaches no
 * cycle, so the host refuses an older reader over a codec on a cycle.
 */
const legacyCodecs = (): readonly (readonly [string, AnyCodec])[] => {
    const literalA = erase(
        legacy({
            current: string('A'),
            // the pair answers each stored number, as a pair of the model does: the current
            // literal writes 'A' alone
            older: held(decimal, {
                encode: () => '1',
                decode: (text: string) =>
                    text === '1' ? 'A' : text === '2' ? 'B' : 'C',
            }) as never,
        }),
    )
    return [
        ['literal_A', literalA],
        ['nested_A', erase(object({ f: literalA, g: string }))],
        // a stored term that is not `opaque`, with a pair that is not the identity: the pin names
        // the value that the stored term reads and hands to `decode`
        [
            'decimal_from_text',
            erase(
                legacy({
                    current: decimal,
                    older: held(string, {
                        encode: () => '',
                        decode: (text) => text.trim(),
                    }),
                }),
            ),
        ],
        [
            'set_legacy_string',
            erase(
                set(
                    legacy({
                        current: string('new', 'b'),
                        older: held(string('old', 'c'), string('new', 'b'), {
                            encode: (now: 'new' | 'b') =>
                                now === 'new'
                                    ? ('old' as const)
                                    : ('c' as const),
                            decode: (old) =>
                                old === 'old'
                                    ? ('new' as const)
                                    : ('b' as const),
                        }),
                    }),
                ),
            ),
        ],
        ['migrated_string', migratedString],
        ['legacy_decimal_rest_number', legacyDecimalRestNumber],
        ...sampleVectors
            .filter(
                (v) =>
                    cycleEntryOf([v.codec.def]) === undefined &&
                    storedApart(v.codec.def, binary.def),
            )
            .map(
                (v) =>
                    [
                        `older_o_${v.name}`,
                        erase(
                            legacy({
                                current: v.codec as never,
                                older: held(binary, {
                                    encode: () => new Uint8Array(),
                                    decode: () => 'o' as never,
                                }),
                            }),
                        ),
                    ] as const,
            ),
    ]
}

/**
 * Every (legacy codec, attribute) pair: the attributes that the corpus writes, and raw shapes at
 * which the probed older readers answer. Bounded by the emitter, as the read verdicts are.
 */
const legacyReads = (): readonly LegacyRead[] => {
    const attributes: [string, AttributeValue][] = []
    for (const v of sampleVectors) {
        try {
            attributes.push([
                v.name,
                v.codec.unsafeEncode(v.value as never) as AttributeValue,
            ])
        } catch {
            // a value its own codec refuses writes no attribute to read back
        }
    }
    attributes.push(['raw_S_A', { S: 'A' } as AttributeValue])
    attributes.push(['raw_S_B', { S: 'B' } as AttributeValue])
    attributes.push(['raw_S_padded', { S: ' 7 ' } as AttributeValue])
    attributes.push(['raw_S_a', { S: 'a' } as AttributeValue])
    attributes.push(['raw_N_1', { N: '1' } as AttributeValue])
    attributes.push(['raw_N_2', { N: '2' } as AttributeValue])
    attributes.push(['raw_BOOL', { BOOL: true } as AttributeValue])
    attributes.push(['raw_SS_merge', { SS: ['old', 'new'] } as AttributeValue])
    attributes.push(['raw_SS_add', { SS: ['old', 'c', 'b'] } as AttributeValue])
    attributes.push(['raw_SS_older', { SS: ['old', 'c'] } as AttributeValue])
    attributes.push(['raw_SS_current', { SS: ['b'] } as AttributeValue])
    attributes.push(['raw_NS_12', { NS: ['1', '2'] } as AttributeValue])
    attributes.push([
        'raw_M_f1',
        { M: { f: { N: '1' }, g: { S: 'q' } } } as AttributeValue,
    ])
    attributes.push([
        'raw_M_f2',
        { M: { f: { N: '2' }, g: { S: 'q' } } } as AttributeValue,
    ])
    const out: LegacyRead[] = []
    for (const [cn, codec] of legacyCodecs()) {
        for (const [an, attribute] of attributes) {
            const one = { name: `lr_${cn}__${an}`, codec, attribute }
            try {
                legacyReadRows([one]).rows(leanShapes(() => 'f'))
            } catch (error) {
                if (error instanceof LeanUnemittable) continue
                throw error
            }
            out.push(one)
        }
    }
    return out
}

/**
 * Each construction of a `legacy` over a grid of current and stored terms, as the host answers it:
 * with a closure reader, and with the older codec alone. The row states the answer of the host, and
 * the model's `Closed.legacyOk` gives the same.
 */
const legacyTerms: readonly (readonly [string, AnyCodec])[] = [
    ['string', erase(string)],
    ['string_A', erase(string('A'))],
    ['string_B', erase(string('B'))],
    ['number', erase(number)],
    ['decimal', erase(decimal)],
    ['binary', erase(binary)],
    ['boolean', erase(boolean)],
    ['opaque', erase(opaque)],
    ['object', erase(object({ x: string }))],
    ['list', erase(list(string))],
    ['set', erase(set(string))],
]

/**
 * Each `set` over a `legacy` element of the grid, as the host answers it. The element is a `legacy`
 * over two terms with no reader, which the host builds where the two terms read no attribute in
 * common or read one value at each. The row states whether the host builds the set. The model
 * builds the set where the member of the element is `S`, `N` or `B`, and a `legacy` stores the member
 * that its two terms agree on, so a set over two carriers is a refusal on both sides.
 */
const legacySetConstructions = (): readonly SetConstruction[] =>
    legacyTerms.flatMap(([cn, current]) =>
        legacyTerms.flatMap(([fn, from]) => {
            let element: AnyCodec
            try {
                element = legacy({ current, older: from } as never)
            } catch (error) {
                if (error instanceof CodecError) return []
                throw error
            }
            let built = true
            try {
                set(element as never)
            } catch (error) {
                if (!(error instanceof CodecError)) throw error
                built = false
            }
            return [{ name: `set_${cn}_over_${fn}`, element, built }]
        }),
    )

/**
 * Each `set` over a union whose options store one member, as the host answers it. The model builds
 * the set where the element also reads values of one member of `S`, `N` or `B` (`νG`), and the
 * value member of a union is unanimous over its options. A `number` and a `decimal` both store `N`,
 * and read a number and a string, so a set over their union is a refusal on both sides.
 */
const valueSetConstructions = (): readonly SetConstruction[] =>
    (
        [
            ['number_or_decimal', union([number(1), decimal('2')])],
            ['decimal_or_decimal', union([decimal('1'), decimal('2')])],
            ['number_or_number', union([number(1), number(2)])],
        ] as const
    ).map(([name, element]) => {
        let built = true
        try {
            set(element as never)
        } catch (error) {
            if (!(error instanceof CodecError)) throw error
            built = false
        }
        return { name: `set_${name}`, element: erase(element), built }
    })

/**
 * Each object with a fill, as the host answers it: the codec of the fill slot writes the constant,
 * or it does not, at the root and in a nested object. The public `fill` throws at a constant that
 * its codec refuses, so only the term layer holds a refused fill: `fillField` builds the slot that
 * `fill` builds after its check, and the cast is the one that `fill` makes.
 */
const fillConstructions = (): readonly FillConstruction[] => {
    const refused = fillField(termOf(boolean), 'stand-in') as never
    return [
        { name: 'pet_name_boolean', codec: erase(object({ name: refused })) },
        {
            name: 'pet_name_string',
            codec: erase(object({ name: fill(string, 'stand-in') })),
        },
        {
            name: 'pet_owner_name_boolean',
            codec: erase(object({ owner: object({ name: refused }) })),
        },
    ]
}

const legacyConstructions = (): readonly LegacyConstruction[] => {
    const terms = legacyTerms
    return terms.flatMap(([cn, current]) =>
        terms.flatMap(([fn, from]) =>
            [true, false].map((identity) => {
                // the row states the older codec that the host built, so a held form states its `held`
                const older: AnyCodec = identity
                    ? from
                    : erase(
                          held(from, {
                              encode: () => undefined as never,
                              decode: () => undefined,
                          }),
                      )
                let built = true
                try {
                    legacy({ current, older } as never)
                } catch (error) {
                    if (!(error instanceof CodecError)) throw error
                    built = false
                }
                return {
                    name: `${cn}_over_${fn}_${identity ? 'identity' : 'held'}`,
                    current,
                    from: older,
                    built,
                }
            }),
        ),
    )
}

describe('the legacy read gate, against the model', () => {
    /**
     * **An older answer is read only where the current codec writes the answer.** The host checks
     * the answer of the older reader against the current codec, and the model's `extendRead` reads
     * the answer only where the current term writes the answer. Each row pins the reader at the
     * attributes that the host asked, and leaves every other attribute to the variable.
     */
    it('reads an older answer only where the current codec writes it', () => {
        const byName = new Map(
            legacyReads().map((one) => [one.name, one] as const),
        )
        const decided = (name: string) =>
            legacyReadOf(byName.get(name) as LegacyRead)
        // the pair answers `A`, which the current literal writes
        expect(failed(decided('lr_literal_A__raw_N_1').read)).toBe(false)
        expect(failed(decided('lr_nested_A__raw_M_f1').read)).toBe(false)
        // the pair answers `B`, which the current literal cannot write
        expect(failed(decided('lr_literal_A__raw_N_2').read)).toBe(true)
        expect(failed(decided('lr_nested_A__raw_M_f2').read)).toBe(true)
        // a stored term pins the value that it reads and hands to the pair, as the model does: the
        // read of ' 7 ' hands over ' 7 '
        expect(failed(decided('lr_decimal_from_text__raw_S_padded').read)).toBe(
            false,
        )
        expect(decided('lr_decimal_from_text__raw_S_padded').table).toContain(
            'if veq 1 x (Value.str " 7 ") = .same then (Value.str "7") else (κ 0).2 x',
        )
        // the pair answers 'a', which the current decimal cannot write
        expect(failed(decided('lr_decimal_from_text__raw_S_a').read)).toBe(true)
        // the current read answers first, and the host asks the pair nothing
        expect(decided('lr_literal_A__raw_S_A').table).toBe('κ')
    })

    /**
     * **A codec writes each value that it reads**, so a stored attribute migrates to the attribute
     * that the current codec writes. The migration row states the write after the read, and the
     * model's `Codec.mig` must give the same attribute. A refused write after an answered read
     * breaks the canon law of `LawfulCore`.
     */
    it('migrates an older attribute to the attribute that the current codec writes', () => {
        const reads = legacyReads().map(legacyReadOf)
        const answered = reads.filter((one) => !failed(one.read))
        expect(answered.length).toBeGreaterThan(0)
        expect(answered.filter((one) => one.written === undefined)).toEqual([])
        expect(answered.filter((one) => failed(one.written))).toEqual([])
        // a second migration changes nothing: the host reads its own write and writes it again
        expect(
            answered.filter(
                (one) => !isDeepStrictEqual(one.again, one.written),
            ),
        ).toEqual([])
        const byName = new Map(
            legacyReads().map((one) => [one.name, one] as const),
        )
        const written = (name: string) =>
            legacyReadOf(byName.get(name) as LegacyRead).written
        // an older number migrates to the current string that the pair answers
        expect(written('lr_migrated_string__raw_N_1')).toEqual({ S: 'older' })
        // an older binary migrates to the current string through the caller's decode
        expect(written('lr_older_o_union_of_two__scalar_binary')).toEqual({
            S: 'o',
        })
        // a current attribute migrates to itself
        expect(written('lr_literal_A__raw_S_A')).toEqual({ S: 'A' })
    })

    it('states no read where the decode of a caller refuses, because a caller pair of the model is total', () => {
        const refusing = erase(
            legacy({
                current: string,
                older: held(decimal, {
                    encode: () => '1',
                    decode: () => new CodecError('no older encoding'),
                }) as never,
            }),
        )
        expect(() =>
            legacyReadOf({
                name: 'refusing',
                codec: refusing,
                attribute: { N: '1' } as AttributeValue,
            }),
        ).toThrow(LeanUnemittable)
    })

    it('builds a held over a stored term that shares no attribute, and refuses one that shares', () => {
        const built = new Map(
            legacyConstructions().map((one) => [one.name, one.built]),
        )
        expect(built.get('decimal_over_binary_held')).toBe(true)
        expect(built.get('number_over_number_held')).toBe(false)
        expect(built.get('string_over_string_identity')).toBe(true)
        expect(built.get('decimal_over_number_identity')).toBe(false)
        expect(built.get('string_over_opaque_held')).toBe(false)
    })

    it('a set over a legacy element is built where its two terms read one carrier, as the member of the model is unanimous over the two', () => {
        const built = new Map(
            legacySetConstructions().map((one) => [one.name, one.built]),
        )
        expect(built.get('set_string_over_decimal')).toBe(false)
        expect(built.get('set_string_over_binary')).toBe(false)
        expect(built.get('set_decimal_over_string')).toBe(false)
        expect(built.get('set_string_A_over_string_B')).toBe(true)
        expect(built.get('set_string_over_string_A')).toBe(true)
        expect(built.get('set_decimal_over_decimal')).toBe(true)
    })

    it('a set over a union whose options read two kinds of value is refused, as the value member of the model is unanimous over the options', () => {
        const built = new Map(
            valueSetConstructions().map((one) => [one.name, one.built]),
        )
        expect(built.get('set_number_or_decimal')).toBe(false)
        expect(built.get('set_decimal_or_decimal')).toBe(true)
        expect(built.get('set_number_or_number')).toBe(true)
    })

    it('a fill is typed where the codec of its slot writes the constant, at the root and in a nested object', () => {
        const typed = new Map(
            fillConstructions().map((one) => [
                one.name,
                fillsTyped(one.codec, one.name),
            ]),
        )
        expect(typed.get('pet_name_boolean')).toBe(false)
        expect(typed.get('pet_name_string')).toBe(true)
        expect(typed.get('pet_owner_name_boolean')).toBe(false)
    })

    it('the emitter drops none of the 2596 legacy reads, so the gate elaborates each', () => {
        const reads = legacyReads()
        expect(reads.length).toBe(2596)
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(
                join(process.cwd(), 'formal', '.legacyreads.lean'),
                leanLegacyReadRowModule(
                    reads,
                    legacyConstructions(),
                    [...legacySetConstructions(), ...valueSetConstructions()],
                    fillConstructions(),
                ),
            )
        }
    })
})

describe("the read side, against the model's read row", () => {
    /**
     * `decode` agrees with `Closed.AdmA` at every pair that the kernel can check, because `decode`
     * validates: it parses data that another writer wrote, where `encode` trusts the type of its
     * argument. A port of `Closed.AdmA` for the resolver would be a second description of one thing,
     * so this differential is the guard.
     *
     * **Every pair is asserted.** `scalar_number__reads__scalar_decimal`,
     * `scalar_number__reads__literal_decimal` and `scalar_number__reads__raw_N`, each a `number`
     * codec against an `N` attribute, are theorems in `.readverdicts.lean` like every other pair:
     * the model has no axiom at them, and `Closed.AdmA` at `number` decides a concrete numeral `.n`
     * by `rfl`.
     */
    it('offers 2805 pairs, and asserts every one', () => {
        const verdicts = readVerdicts()
        expect(verdicts.length).toBe(2805)
        const rows = readVerdictRows(verdicts).rows(leanShapes(() => 'f'))
        expect(rows.length).toBe(2805)
        for (const name of [
            'scalar_number__reads__scalar_decimal',
            'scalar_number__reads__literal_decimal',
            'scalar_number__reads__raw_N',
        ]) {
            expect(rows.map((one) => one.name)).toContain(name)
        }
    })

    /**
     * **A refinement and the bottom each reach the kernel on the read side.** A refinement reads
     * only where its predicate admits the value read, and `never` reads no attribute. Each row
     * below holds an attribute that the host reads or one that the host refuses. A caller's
     * predicate is a variable, and the theorem assumes the answer of the closure at the value read.
     */
    it('states the read of a refinement and of the bottom, both ways', () => {
        const rows = readVerdictRows(readVerdicts()).rows(leanShapes(() => 'f'))
        for (const name of [
            'refine_string_isNumeral__reads__raw_S_numeral',
            'refine_string_isNumeral__reads__raw_S',
            'refine_string_caller__reads__raw_S',
            'refine_string_caller__reads__raw_S_empty',
            'refine_string_caller__reads__raw_N',
            'refine_decimal_isStoredNumeral__reads__raw_N',
            'never__reads__raw_S',
            'array_never__reads__raw_L_empty',
            'array_never__reads__raw_L_string',
            'object_optional_never__reads__raw_M_empty',
            'object_optional_never__reads__raw_M_a',
        ]) {
            expect(rows.map((one) => one.name)).toContain(name)
        }
        // the row pins the predicate where the theorem assumed its answer: `veq_pin` makes a
        // predicate with that answer its own pin, so the row at that predicate is the theorem
        const row = readVerdictRows(
            readVerdicts().filter(
                (one) =>
                    one.name === 'refine_string_caller__reads__raw_S_empty',
            ),
        ).rows(leanShapes(() => '(π 0)'))
        expect(row.map((one) => one.row)).toEqual([
            '((t0 (fun x => if veq 1 x (Value.str "") = .same then false else (π 0) x)), Attr.s "", false)',
        ])
    })

    it('emits them for the gate to elaborate', () => {
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(
                join(process.cwd(), 'formal', '.readverdicts.lean'),
                leanReadRowModule(readVerdicts()),
            )
        }
        const module = leanReadRowModule(readVerdicts())
        expect(module).toContain('import Calculus.Bridge.Rows')
        expect(module).toContain('All 2805 pairs are asserted here.')
    })
})

describe("the declaration guard, against the model's classifier", () => {
    /**
     * **Each pair carries the warrant of the host's verdict**, and the gate elaborates each one.
     * An accepted pair carries the model's proof that the pair is compatible, through the warrant
     * the host used. Two options that share a node, where two scopes refuse, carry the model's proof
     * over one scope. A refused pair carries `Closed.compatPair x y = false`: the host decides
     * the model's decision, so the model refuses what the host refuses.
     *
     * **The counts pin a fact no law has, deliberately.** They are a property of this corpus, so
     * widening the corpus is meant to fail here and be looked at.
     */
    it("accepts only pairs the model proves compatible, and refuses only pairs the model's decision refuses", () => {
        const forms = separationPairs().map(separationForm)
        const count = (form: string) =>
            forms.filter((one) => one === form).length
        expect(forms.length).toBe(
            count('accepted') + count('acceptedShared') + count('refused'),
        )
        expect([
            count('accepted'),
            count('acceptedShared'),
            count('refused'),
        ]).toEqual([1015, 4, 45])
    })

    /**
     * **Two fills agree at absence where the fill values are one value.** The model reads a fill value as
     * a `Value`, and the host reads it through `fillEquals`, so two options at one name are
     * compatible exactly where their fill values are equal: at a text and at an object.
     */
    it('accepts two fill values that are one value and refuses two that are not, at a text and at an object', () => {
        const pairs = separationPairs()
        const formOf = (name: string) => {
            const pair = pairs.find((one) => one.name === name)
            if (pair === undefined) throw new Error(`no pair ${name}`)
            return separationForm(pair)
        }
        for (const name of [
            'stand_in__vs__stand_in',
            'object_stand_in__vs__object_stand_in',
        ]) {
            expect(formOf(name), name).toBe('accepted')
        }
        for (const name of [
            'stand_in__vs__other_stand_in',
            'object_stand_in__vs__other_object_stand_in',
        ]) {
            expect(formOf(name), name).toBe('refused')
        }
    })

    /**
     * **A recursive option is decided per half, as the model decides it.** The model reads a
     * variable as held-free, and bounds each stage of a held-free binder by `opaque`. So `json`
     * beside `array(string)` is accepted: both options are held-free, and the top bounds both. `json`
     * beside a number is accepted because the two are disjoint, and `json` beside `decimal` is
     * refused, because `decimal` writes a text that `json` writes to another attribute.
     */
    it('decides a recursive option per half, and bounds a held-free binder by the top, as the model does', () => {
        const recursive = separationPairs().filter((one) =>
            one.name.includes('recursive'),
        )
        const forms = recursive.map(separationForm)
        const byDecision = forms.filter((one) => one === 'accepted')
        const refused = forms.filter((one) => one === 'refused')
        expect([byDecision.length, refused.length]).toEqual([173, 4])
        expect(byDecision.length + refused.length).toBe(recursive.length)
        const form = (left: AnyCodec, right: AnyCodec) =>
            separationForm({ name: 'probe', left, right })
        expect(form(erase(dynamoNumber), json)).toBe('accepted')
        expect(form(erase(array(string)), json)).toBe('accepted')
        expect(form(erase(decimal), json)).toBe('refused')
        expect(form(erase(string), tree)).toBe('accepted')
        // `tree` requires `v` and `Category` holds no `v`, and both are held-free
        expect(form(tree, erase(Category))).toBe('accepted')
    })

    it('emits them for the gate to elaborate', () => {
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(
                join(process.cwd(), 'formal', '.separations.lean'),
                leanSeparationRowModule(separationPairs(), 'corpus'),
            )
        }
        // `Bridge.Rows` reaches `Agree` and `Store`: a verdict spells `libTable`, which only
        // `Store` declares, and without the import Lean auto-binds the name and every verdict
        // fails to elaborate
        expect(leanSeparationRowModule([], 'corpus')).toContain(
            'import Calculus.Bridge.Rows',
        )
    })

    /**
     * **A term that a scope refuses reaches no union, so its guard verdict is a vector alone.** The
     * refusal carries the term of the entry, and the vector states that the flat guard refuses
     * the graph of the term too. A term that the host's guard accepts gets no vector, because the vector would
     * state a refusal that the host does not make.
     */
    it('the guard that a scope refuses with is stated in the kernel', () => {
        const refusedTerm = (make: () => unknown): Term => {
            try {
                make()
            } catch (thrown) {
                if (thrown instanceof RecursionRefused) return thrown.term
                throw thrown
            }
            throw new Error('expected the scope to refuse, and it did not')
        }
        const same = { encode: (v: unknown) => v, decode: (v: unknown) => v }
        const closed = leanFormerGuard({
            name: 'closed',
            term: refusedTerm(() =>
                scope({
                    L: held(ref('L') as never, string as never, same as never),
                }),
            ),
        })
        expect(closed).toContain(
            '(⟨1, fun i => match i with | ⟨0, _⟩ => ((Scoped.Graph.Term.held false (Scoped.Graph.Term.ref 0) (Scoped.Graph.Term.string) (.caller 0, false) []) : Scoped.Graph.Term 1)⟩ : Graph).guarded = false :=\n  of_decide_eq_true kernel_rfl%',
        )
        const quantified = leanFormerGuard({
            name: 'quantified',
            term: refusedTerm(() =>
                scope({
                    L: refine(
                        ref('L') as never,
                        (_v: unknown): _v is unknown => true,
                    ),
                }),
            ),
        })
        expect(quantified).toContain(
            [
                'theorem quantified (q0 : Value → Bool) :',
                '    (⟨1, fun i => match i with | ⟨0, _⟩ => (Scoped.Graph.Term.refine (Scoped.Graph.Term.ref 0) (Pred.closure q0) () : Scoped.Graph.Term 1)⟩ : Graph).guarded = false :=',
                '  kernel_rfl%',
            ].join('\n'),
        )
        const { tree } = scope({
            tree: object({ v: string, kids: array(ref('tree')) }),
        })
        expect(
            refusal(() => leanFormerGuard({ name: 'accepted', term: tree.def }))
                .at,
        ).toBe('accepted')
    })

    /**
     * **Disjointness, both directions.** `Closed.disjoint` and `disjoint` are one function written
     * twice, so a disagreement either way is a defect on one side. The raw terms and the two pairs
     * of views are asserted apart.
     */
    it("puts every corpus pair to the model's disjointness test", () => {
        const pairs = disjointPairs()
        expect(pairs.length).toBe(1052)
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(
                join(process.cwd(), 'formal', '.disjoints.lean'),
                leanDisjointRowModule(pairs, 'corpus'),
            )
        }
        expect(leanDisjointRowModule([], 'corpus')).toContain(
            'import Calculus.Bridge.Rows',
        )
    })

    /** A pair `src/` accepts carries the decision the host ran, and a refused pair its refusal. */
    it('states the warrant of each verdict, both ways', () => {
        expect(
            separationForm({
                name: 'accepted',
                left: erase(string),
                right: erase(boolean),
            }),
        ).toBe('accepted')
        expect(
            separationForm({
                name: 'refused',
                left: erase(string),
                right: erase(decimal),
            }),
        ).toBe('refused')
    })
})

describe('the full cross product, for the gate', () => {
    /**
     * **The subset is committed for reading; this is what gets verified.**
     *
     * `scripts/gate.sh` runs this with `EMIT_LEAN_REFUSALS=1` and elaborates the file it writes,
     * which is why the file is gitignored rather than committed: a 599-line artifact regenerated
     * on every gate run has nothing to gain from being in the tree, and a diff nobody reads is a
     * diff nobody checks. The committed sample is the readable half and says so in its header.
     */
    it('emits the host verdict of every cross pair, a refusal or an admission', () => {
        const refusals = allRefusals()
        const admissions = allAdmissions()
        expect(refusals.length).toBeGreaterThan(sampleRefusals.length)
        // each pair off the diagonal lands in one list, so no verdict leaves the file in silence
        const diagonal = refusalCodecs.filter(([cn]) =>
            sampleVectors.some((v) => v.name === cn),
        ).length
        expect(refusals.length + admissions.length).toBe(
            refusalCodecs.length * sampleVectors.length - diagonal,
        )
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(
                join(process.cwd(), 'formal', '.vectors.full.lean'),
                leanVectorRowModule(admissions, refusals, fullGuards),
            )
        }
        // every corpus value is refused by some codec, which is what makes the cross product a
        // corpus rather than a sample of one
        const values = new Set(
            refusals.map((r) => r.name.split('__refuses__')[1]),
        )
        expect(values.size).toBe(sampleVectors.length)
    })
})

/**
 * **The read side of every corpus codec, which the write vectors could not reach.**
 *
 * A write vector asserts `(Closed.meaning α t).e v = some a` and a refusal vector asserts `= none`. Both are
 * about `e`. The model's `p` was asserted only where a union had to choose — `.resolutions.lean`
 * states `(Closed.meaning α t).p a = some v` per read resolution — so for the corpus at large one half of
 * every pair was proposed to the model and the other half was not.
 *
 * These close that. Both halves come from running the library: `a` is what `encode` wrote for the
 * corpus value, `v` is what the same codec's `decode` read back from `a`. So the theorem says the
 * model's `p`, given what this library wrote, answers what this library read — and a change to
 * either direction stops the file compiling.
 */
describe("the read side of every corpus codec, against the model's `p`", () => {
    /**
     * **None is skipped.**
     *
     * No *value* is unspellable. `Value.num` carries a `WFNumeral`, so a numeral is a closed term
     * and a numeric value on the read side states like any other. No *term* is unspellable either:
     * a field's fill value prints as a fill slot. The empty list is pinned, because a first exclusion
     * arriving is the thing worth failing on.
     */
    it('states a read vector for every codec whose term the model can spell', () => {
        expect(
            sampleVectors.filter((one) => !emittable(one)).map((o) => o.name),
        ).toEqual([])
        const statable = sampleVectors.filter(
            (one) =>
                readVectorIsUnstatable(one) === undefined && emittable(one),
        )
        expect(statable.length).toBe(sampleVectors.length)
        expect(statable.length).toBe(45)
        // each asserts the model's `p`, through the comparator that crosses `Value.map`'s binder
        for (const one of statable) {
            const vector = leanReadVector(one)
            expect(vector).toContain('vcheck')
            expect(vector).toContain('.p')
            expect(vector).toContain('= .same := kernel_rfl%')
        }
    })

    it('emits them for the gate to elaborate', () => {
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(
                join(process.cwd(), 'formal', '.readvectors.lean'),
                leanReadVectorModule(sampleVectors.filter(emittable)),
            )
        }
        const module = leanReadVectorModule(sampleVectors.filter(emittable))
        expect(module).toContain('import Calculus.Bridge.Vectors')
        // a vector spells `libTable noCallers`, which only `Store` declares, and without the import
        // `Closed.meaning` sticks on a free variable and no vector elaborates
        expect(module).toContain('import Calculus.Dynamo.Lang.Store')
        // the header states what it could not state, which for this corpus is nothing
        expect(module).toContain('every corpus codec round trips')
    })
})

/**
 * **The recursive maps the `equation` protocol cannot state.** `vector` asks the elaborator's `whnf`
 * for the codec's answer, and a recursive term reads the stage its input's depth names. A map's
 * depth is a `Finset.sup` over its key set, which `whnf` does not reduce: `recursive_tree` timed out
 * at 4000000 heartbeats, twenty times the default. The `check` sample states both by `rfl`, and the
 * gate elaborates it, so the vectors are checked there and deferred here.
 */
const EQUATION_DEFERRED: readonly string[] = [
    'recursive_tree',
    'recursive_category',
]

describe('the committed sample', () => {
    /**
     * A sample that is not regenerated is a sample that lies — **and a regenerated one lies just
     * as well, because regeneration is not verification.** This compares the emitter's bytes
     * against files the emitter produced, so a *stale emitter agrees with its own stale
     * output*: it cannot see the emitter being wrong, and for a day it did not. `db444e3`
     * changed `Term.object` from three arguments to one, this test stayed green, and both sample
     * files typechecked against no `Calculus/` for ten commits (`e9f5b31`).
     *
     * What this test *can* see is the emitter changing without the sample being rewritten, which
     * is worth keeping. What says the samples are **true** is `scripts/gate.sh`, which elaborates
     * them — and the full refusal cross product — against `Calculus/`. Do not read a pass here as
     * the bridge working.
     */
    it('is what the emitter produces today', () => {
        // `process.cwd()` rather than `import.meta.url`: `tsconfig.json` targets a module setting
        // that has no `import.meta`, and vitest runs from the package root
        for (const [file, protocol] of [
            ['lean.sample.lean', 'equation'],
            ['lean.sample.check.lean', 'check'],
        ] as const) {
            const at = join(process.cwd(), 'formal', file)
            const emitted = leanVectorModule(
                // the test above pins that every codec here is emittable
                [
                    ...sampleVectors.filter(
                        (one) =>
                            emittable(one) &&
                            (protocol === 'check' ||
                                !EQUATION_DEFERRED.includes(one.name)),
                    ),
                    mutualSample,
                ],
                protocol,
                sampleRefusals,
                allRefusals().length,
                // the read subset is the `check` sample's alone: a read vector needs `vcheck`, and
                // the `equation` sample states each vector as an equation on `Closed.meaning` by design
                protocol === 'check' ? [...readSample, mutualSample] : [],
            )
            // `UPDATE_LEAN_SAMPLE=1 vitest run src/codec/lean/lean.spec.ts` rewrites them — and then they have
            // to go through Lean again, because nothing here can say the new theorems are true
            if (process.env.UPDATE_LEAN_SAMPLE) writeFileSync(at, emitted)
            expect(emitted).toBe(readFileSync(at, 'utf8'))
        }
    })
})

describe("the slice, against the model's `Closed.belowAt` at the host", () => {
    /** The clause at one key: an object that requires the key at the pin, with an open block. */
    const clauseAt = (key: string, pin: string): string =>
        `(⟨3, (fun i => match i with | ⟨0, _⟩ => (Scoped.Term.object (Scoped.Body.mk {"${key}"} (fun k => Scoped.ObjectSlot.req (1)) (some (2))) : Scoped.Term 3 0) | ⟨1, _⟩ => (${pin} : Scoped.Term 3 1) | ⟨2, _⟩ => (Scoped.Term.opaq : Scoped.Term 3 2) | `
    const decimalAt = (n: string): string =>
        `(Scoped.Term.held false (Scoped.Graph.Term.literal GroundKind.number (WFNumeral.of "${n}")) (Scoped.Graph.Term.literal GroundKind.string "${n}") (.decimalText, false) [])`
    const sliceable = (options: readonly unknown[]): Sliceable =>
        sliceableOf(union(options as never))
    /** The verdicts of the rows, one list for each clause, over a union of `width` options. */
    const verdicts = (rows: readonly WalkRow[], width = 2): boolean[][] =>
        Array.from({ length: rows.length / width }, (_, i) =>
            rows.slice(i * width, (i + 1) * width).map((row) => row.holds),
        )
    /** The clause of each row, as the module prints the clause. */
    const patterns = (rows: readonly WalkRow[]): string[] =>
        rows.map((row) =>
            leanClosedOfTerm(row.pattern, 'pattern', {
                closures: new Map(),
                adapters: new Map(),
            }),
        )
    const holding = (text: string) => expect.stringContaining(text)

    it('states the options that the host keeps under each clause', () => {
        const codec = sliceable([
            object({ kind: string('a'), x: string }),
            object({ kind: string('b'), x: boolean }),
        ])
        const rows = sliceWalks({
            name: 'kinds',
            codec,
            clauses: [
                { kind: erase(string('a')) },
                { kind: erase(string('c')) },
            ],
        })
        expect(patterns(rows)[0]).toContain(
            clauseAt('kind', 'Scoped.Term.literal GroundKind.string "a"'),
        )
        expect(verdicts(rows)).toEqual([
            [true, false],
            [false, false],
        ])
    })

    /**
     * **A clause that no member fits extracts nothing, at the host and at the model.** The host
     * keeps no member under a clause key that no member pins, and `Closed.belowAt` puts no
     * option below the clause there, so the row states an empty extraction.
     */
    it('states a clause that no member fits as an empty extraction at the host and the model', () => {
        const rows = sliceWalks({
            name: 'unfit',
            codec: sliceable([
                object({ t: string('a') }),
                object({ t: string('b') }),
            ]),
            clauses: [{ u: erase(string('a')) }],
        })
        expect(verdicts(rows)).toEqual([[false, false]])
    })

    /**
     * **The verdict is the host's, so a wrong host verdict writes a false row.** A codec whose
     * `extract` keeps every option states `true` where the clause describes no option, and the
     * kernel refuses the list in the gate.
     */
    it('states a mutant host verdict, which the kernel then refuses', () => {
        const codec = sliceable([
            object({ t: string('a') }),
            object({ t: string('b') }),
        ])
        const mutant: Sliceable = { ...codec, extract: () => codec }
        expect(
            verdicts(
                sliceWalks({
                    name: 'mutant',
                    codec: mutant,
                    clauses: [{ t: erase(string('a')) }],
                }),
            ),
        ).toEqual([[true, true]])
    })

    /**
     * **A slice that narrows an option itself has no row.** Where the clause pins a name that an
     * option declares `optional`, the host narrows the option: the name becomes required, because
     * the extracted values hold the name. The narrowed option is a term of its own, and the union
     * has no such term. The model keeps whole options, and `Closed.belowAt` reads required presence, so
     * under a clause on the optional name the model keeps no option and has no narrowed option to
     * keep. The host is right, as a codec: each value that it keeps holds the name. The row cannot
     * state the narrowing, so the emitter refuses the clause and gives the reason.
     */
    it('refuses a clause that narrows an option, where the pinned name is optional', () => {
        const optionalName = object({
            t: optional(string('a', 'b')),
            u: string,
        })
        const codec = sliceable([optionalName, object({ v: string })])
        const clause = { t: erase(string('a', 'b')) }
        const kept = codec.extract(object(clause))
        const [narrowed, ...others] = optionsOf(termOf(erase(kept)))
        // the host narrows: the extracted option declares `t` as required, and is no option of the union
        expect(others).toEqual([])
        if (narrowed?.kind !== 'object')
            throw new Error('the extraction is no object')
        expect(narrowed.body.fields.t?.mark).toBe('req')
        expect(narrowed).not.toBe(termOf(erase(optionalName)))
        expect(
            refusal(() =>
                sliceWalks({ name: 'narrows', codec, clauses: [clause] }),
            ).reason,
        ).toMatch(/narrows an option itself/)
    })

    /**
     * **A dissection states its assignment.** Each option adds the one-key clause at the tag that
     * the host assigns, and the row keeps the options with that tag: the option itself included.
     */
    it('states that each option of a dissection answers to the tag the host assigns', () => {
        const codec = sliceableOf(
            discriminatedUnion('kind', [
                object({ kind: string('a'), x: string }),
                object({ kind: string('b'), y: string }),
            ] as never),
        )
        const rows = sliceWalks({
            name: 'tags',
            codec,
            clauses: [],
            keys: ['kind'],
        })
        expect(patterns(rows)).toContainEqual(
            holding(
                clauseAt('kind', 'Scoped.Term.literal GroundKind.string "b"'),
            ),
        )
        expect(verdicts(rows)).toEqual([
            [true, false],
            [false, true],
        ])
    })

    /** The rows of a slice over the member `t` and a member at `z`. */
    const sliced = (t: unknown, clauses: readonly unknown[]) =>
        sliceWalks({
            name: 'rows',
            codec: sliceable([
                object({ t, k: string('h') } as never),
                object({ t: string('z'), k: string('p') }),
            ]),
            clauses: clauses.map((clause) => ({ t: erase(clause) })),
        })

    /**
     * **The adapter is part of the clause.** `decimal('1')` admits the text `'1'`, and
     * `dynamoNumber(1)` admits the numeral, so each clause keeps only the member at its own form.
     */
    it('keeps a member pinned through `decimal` under a `decimal` clause alone', () => {
        const at = dynamoNumber(orThrow(DynamoNumber.from('1')))
        const rows = sliced(decimal('1'), [decimal('1'), at])
        expect(patterns(rows)).toContainEqual(
            holding(clauseAt('t', decimalAt('1'))),
        )
        // no member pins 't' at the form of `dynamoNumber`, so the host keeps no member there
        expect(verdicts(rows)).toEqual([
            [true, false],
            [false, false],
        ])
    })

    /** **A caller adapter matches only itself**, so a plain clause at the stored literal keeps nothing. */
    it('keeps a member pinned through a caller adapter under the same adapter alone', () => {
        const adapter = held(string('a'), string, {
            encode: (v: string) => (v === 'x' ? 'a' : new CodecError('no')),
            decode: () => 'x',
        })
        const rows = sliced(adapter, [string('a'), adapter])
        expect(patterns(rows)).toContainEqual(
            holding(
                clauseAt(
                    't',
                    '(Scoped.Term.held false (Scoped.Graph.Term.literal GroundKind.string "a") (Scoped.Graph.Term.string) (.caller 0, false) [])',
                ),
            ),
        )
        expect(verdicts(rows)).toEqual([
            [false, false],
            [true, false],
        ])
    })

    /** **A refinement of a literal admits a subset of the literal**, so the literal bounds the member. */
    it('keeps a member pinned through a `refine` under the literal it refines', () => {
        const rows = sliced(refine(string('1'), isNumeral as never), [
            string('1'),
            string('z'),
        ])
        expect(verdicts(rows)).toEqual([
            [true, false],
            [false, true],
        ])
    })

    /** **The caller must write a fill**, so a fill is required where the clause reads presence. */
    it('keeps a member pinned with a fill, because the caller must write the name', () => {
        const filled = fill(string('a'), 'a')
        expect(verdicts(sliced(filled, [string('a')]))).toEqual([[true, false]])
    })

    /** **A clause keeps a member whose alternatives lie inside the clause's**, and not one that overlaps. */
    it('keeps a member pinned to a union of literals under a clause that contains the union', () => {
        const rows = sliced(string('a', 'b'), [
            string('a'),
            string('a', 'b', 'c'),
            string('b', 'z'),
        ])
        expect(patterns(rows)).toContainEqual(
            holding(
                clauseAt(
                    't',
                    'Scoped.Term.union [Scoped.Term.literal GroundKind.string "a", Scoped.Term.literal GroundKind.string "b", Scoped.Term.literal GroundKind.string "c"]',
                ),
            ),
        )
        expect(verdicts(rows)).toEqual([
            [false, false],
            [true, false],
            [false, true],
        ])
    })

    /** **A dissection tag behind `decimal` keys its member under the adapter of `decimal`.** */
    it('states the tag of a dissection behind `decimal` under the adapter of `decimal`', () => {
        const codec = sliceableOf(
            discriminatedUnion('kind', [
                object({ kind: decimal('1'), x: string }),
                object({ kind: decimal('2'), y: string }),
            ] as never),
        )
        const rows = sliceWalks({
            name: 'tags',
            codec,
            clauses: [],
            keys: ['kind'],
        })
        expect(patterns(rows)).toContainEqual(
            holding(clauseAt('kind', decimalAt('2'))),
        )
        expect(verdicts(rows)).toEqual([
            [true, false],
            [false, true],
        ])
    })

    /**
     * **The pin of a tag reads through a `ref`**, as the order reads the node of a term. A tag that is a
     * `ref` to `decimal` states the adapter of `decimal`, and not the stored literal alone.
     */
    it('states the tag of a dissection that is a `ref` to `decimal` under the adapter of `decimal`', () => {
        const names = scope({
            One: decimal('1'),
            Two: decimal('2'),
            A: object({ kind: ref('One'), x: string }),
            B: object({ kind: ref('Two'), y: string }),
        })
        const codec = sliceableOf(
            discriminatedUnion('kind', [names.A, names.B] as never),
        )
        const rows = sliceWalks({
            name: 'tags',
            codec,
            clauses: [],
            keys: ['kind'],
        })
        expect(patterns(rows)).toContainEqual(
            holding(clauseAt('kind', decimalAt('2'))),
        )
    })

    /**
     * **The float adapter of `number` is one adapter of the caller table**, so a `number` clause keeps
     * the member at `number`, and not the member at `dynamoNumber`, which stores the same numeral.
     */
    it('states a clause at the `number` form under a generator of the caller table', () => {
        const at = dynamoNumber(orThrow(DynamoNumber.from('1')))
        const rows = sliced(number(1), [number(1), at])
        expect(patterns(rows)[0]).toContain('(.caller 0, false)')
        expect(verdicts(rows)).toEqual([
            [true, false],
            [false, false],
        ])
    })

    const plain = (name: string, tags: readonly [string, string]) =>
        sliceWalks({
            name,
            codec: sliceable(tags.map((t) => object({ t: string(t) }))),
            clauses: [{ t: erase(string('a')) }],
        })
    const namesOf = (text: string): readonly string[] =>
        [...text.matchAll(/^ {2}\("([^"]+)", /gm)].map((m) => m[1] ?? '')

    /**
     * **A row states one proposition once.** Two unions that hold one option put one question to the
     * kernel under one clause, so the file holds one row for both.
     */
    it('states one row for two unions that share an option and a clause', () => {
        const [text = ''] = leanSliceModules(
            [...plain('one', ['a', 'z']), ...plain('two', ['a', 'y'])],
            1,
        )
        expect(namesOf(text)).toHaveLength(3)
    })

    /** **The split loses no row and states no row twice**, so the kernel reads each proposition once. */
    it('puts each row in one file of the split', () => {
        const tags = ['a', 'b', 'c', 'd', 'e', 'f'] as const
        const walks = tags.flatMap((t) => [
            ...plain(`one_${t}`, [t, 'z']),
            ...plain(`two_${t}`, [t, 'y']),
        ])
        const whole = leanSliceModules(walks, 1).flatMap(namesOf)
        const split = leanSliceModules(walks, 3).map(namesOf)
        expect(whole).toHaveLength(8)
        expect(split.flat().sort()).toEqual([...whole].sort())
        expect(
            split.filter((names) => names.length > 0).length,
        ).toBeGreaterThan(1)
    })

    /** **A predicate of the caller is a variable of the list**, and the option and the clause read one. */
    it('gives one predicate of the caller to the option and to the clause of a row', () => {
        const short = (v: string): v is string => v.length < 9
        const pin = held(string('a'), refine(string, short), {
            encode: () => 'a',
            decode: () => '1',
        } as never)
        const [text = ''] = leanSliceModules(sliced(pin, [pin]).slice(0, 1), 1)
        expect(text).toMatch(
            /\("rows_0_0", \(\(t0 \(π 0\)\), \(t1 \(π 0\)\), true\)\)/,
        )
    })
})

describe('the names of the corpus rows', () => {
    /**
     * **A failing row is named by its vector.** The diagnostic of each kernel file prints the name
     * of each row whose comparator answers `false`, so a name names one vector of the six corpus
     * files.
     */
    it('names each vector of the six corpus files once', () => {
        const files = [
            separationRows(separationPairs()),
            disjointRows(disjointPairs()),
            vectorRows(allAdmissions(), allRefusals(), fullGuards),
            resolutionRows(writeResolutions(), readResolutions(), itemReads()),
            readVerdictRows(readVerdicts()),
            legacyReadRows(legacyReads(), legacyConstructions()),
        ]
        const names = files.flatMap((file) =>
            file.rows(leanShapes(() => 'f')).map((one) => one.name),
        )
        expect(new Set(names).size).toBe(names.length)
    })
})

describe('a closed codec', () => {
    const refused = (codec: AnyCodec): string => {
        try {
            leanClosedOf(codec)
        } catch (thrown) {
            if (thrown instanceof LeanUnemittable) return thrown.message
            throw thrown
        }
        throw new Error('expected the printer to refuse, and it did not')
    }

    it('refuses an unguarded cycle, which has no scoped form', () => {
        expect(refused(selfThunk)).toContain('an unguarded cycle')
    })

    /**
     * **A cycle through a wall has no closed form.** The term of the refusal is the closed copy of
     * the scope, where 'L' binds to itself through the wall. The codec of that term refuses the
     * wall at its construction, so no closed codec of the cycle reaches the printer.
     */
    it('refuses a cycle through a wall, which has no closed form', () => {
        const same = { encode: (v: unknown) => v, decode: (v: unknown) => v }
        let term: Term | undefined
        try {
            scope({
                L: held(ref('L') as never, string as never, same as never),
            })
        } catch (thrown) {
            if (thrown instanceof RecursionRefused) term = thrown.term
        }
        if (term === undefined) throw new Error('expected the scope to refuse')
        const closed = term
        expect(() => codecOfTerm(closed)).toThrow(
            /`held` reads 'L', an entry on a cycle/,
        )
    })

    /**
     * Above every guard an entry names only an earlier entry of the scope, so the entry that the
     * other reads above every guard comes first.
     */
    it('puts an entry after each entry that it names above every guard', () => {
        const pair = scope({
            X: union([string, ref('Y')]),
            Y: array(ref('X')),
        })
        expect(leanClosedOf(erase(pair.X))).toBe(
            '(⟨2, (fun i => match i with | ⟨0, _⟩ => (Scoped.Term.array (1) : Scoped.Term 2 0) | ⟨1, _⟩ => (Scoped.Term.union [Scoped.Term.string, Scoped.Term.ref 0] : Scoped.Term 2 1) | ⟨_ + 2, h⟩ => absurd h (Nat.not_lt_of_le (Nat.le_add_left _ _))), 1⟩ : Closed)',
        )
    })
})

describe('the decision of a path under a clause', () => {
    // a refusal of the walk is a decision of the host and no throw, so the emitter writes a row for it
    it('is refused, and throws nothing, where the walk refuses at the call', () => {
        const codec = object({ l: array(string) }) as AnyCodec
        expect(hostAt(codec, ['l', -1])).toEqual({ kind: 'refused' })
    })
    // A pattern of any kind is a clause, and a string meets no object, so the narrow keeps no option
    it('a narrow by a pattern that is no object is a decision, and keeps the options that the pattern meets', () => {
        const codec = object({ a: string }) as AnyCodec
        expect(hostAt(codec, [{ narrow: string }])).toEqual({ kind: 'vacant' })
    })
    it('is vacant, and throws nothing, where no codec declares the name', () => {
        const codec = object({ a: string }) as AnyCodec
        expect(hostAt(codec, ['zz'])).toEqual({ kind: 'vacant' })
    })
    // A path that refuses on use gives a codec with the term `never`, and the walk reached no frontier
    it('a path that refuses on use keeps its kind in the vector, and is no bottom', () => {
        const codec = erase(
            union([
                object({ k: string('A'), a: string }),
                object({ k: string('B') }),
            ]),
        )
        expect(hostAt(codec, ['a']).kind).toBe('someVariants')
    })
    // The model reads a frontier whose frames each have the head `never` as no codec, and a narrow
    // that keeps no option leaves the `never` codec
    it('a narrow that keeps no option is no codec in the vector, as the model reads the bottom', () => {
        const codec = erase(
            discriminatedUnion('k', [
                object({ k: string('A'), x: string }),
                object({ k: string('B'), x: number }),
            ]),
        )
        expect(hostAt(codec, [{ narrow: object({ k: string('Z') }) }])).toEqual(
            {
                kind: 'vacant',
            },
        )
    })
    // a write at the place replaces the value, so the options that the clause keeps are one codec,
    // and the row states each kept option as a frame of that codec
    it('is resolved at the place of a narrow that keeps two options, and the row states each kept option', () => {
        const codec = erase(
            object({
                u: union([
                    object({ k: string('A'), a: number }),
                    object({ k: string('B'), b: string }),
                    object({ k: string('C'), a: number, b: string }),
                ]),
            }),
        )
        const steps: PathStep[] = ['u', { narrow: object({ a: number }) }]
        expect(hostAt(codec, steps).kind).toBe('resolved')
        const frame = String.raw`\(Alg\.Scoped\.Rooted\.frame \(Closed\.rooted \w+\)\)`
        expect(leanPath({ name: 'p', codec, paths: [steps] })).toMatch(
            new RegExp(String.raw`\(\[\], \.resolved ${frame} \[${frame}\]\)`),
        )
    })
    // `narrow` keeps an option that meets the pattern, and `extract` keeps an option that the pattern
    // holds whole, so the certificate of each guard reads the decision of its own selection
    it('checks the guard of an extract against the options that the pattern holds, not the options that it meets', () => {
        const codec = erase(
            object({
                u: union([
                    object({ k: string('A'), b: string }),
                    object({ k: string('B') }),
                ]),
            }),
        )
        const printed = leanPath({
            name: 'p',
            codec,
            paths: [['u', { narrow: object({ b: string('a') }) }]],
        })
        // the pattern meets the option `A` and holds no option whole
        expect(printed).toMatch(
            /PreRowsC \[\w+, \w+\] \(fun x => x\.belowAt \.host \w+\)\s*\[\(\[[^\]]*\], \(some \[\.bot\]\)\)\]/,
        )
        expect(printed).toMatch(/PreRowsC \[\w+, \w+\] \w+\.narrowKeepsC\s*\[/)
        // `exclude` keeps each option that the pattern does not hold whole, and `drop` keeps each
        // option that the pattern does not meet
        expect(printed).toMatch(
            /PreRowsC \[\w+, \w+\] \(fun x => !x\.belowAt \.host \w+\)\s*\[\(\[[^\]]*\], \(some \[\]\)\)\]/,
        )
        expect(printed).toMatch(
            /PreRowsC \[\w+, \w+\] \(fun x => !\w+\.narrowKeepsC x\)\s*\[\(\[[^\]]*\], \(some \[\(\.cond ⟨[^⟩]*GroundKind\.string "B"/,
        )
    })

    it('checks the guard of a selection that splits an option against the pattern, and the guard of a whole selection against the options alone', () => {
        const codec = erase(
            object({
                u: union([
                    object({ k: string('A'), a: optional(string('x')) }),
                    object({ k: string('B') }),
                ]),
            }),
        )
        const printed = leanPath({
            name: 'p',
            codec,
            paths: [['u', { narrow: object({ a: string('x') }) }]],
        })
        // `extract` keeps the options that the pattern meets, where the pattern holds
        expect(printed).toMatch(
            /SplitRowsC \[\w+, \w+\] (\w+)\.narrowKeepsC \1 false\s*\[\(\[[^\]]*\], \(some \[\(\.cond ⟨[^⟩]*\.name "a"\], \.in GroundKind\.string "x" \[\]⟩\), \(\.cond ⟨[^⟩]*GroundKind\.string "A"/,
        )
        // `exclude` keeps the options that the pattern does not hold whole, where the pattern does not hold
        expect(printed).toMatch(
            /SplitRowsC \[\w+, \w+\] \(fun x => !x\.belowAt \.host (\w+)\) \1 true\s*\[\(\[[^\]]*\], \(some \[\(\.not \(\.cond ⟨[^⟩]*\.name "a"\], \.in GroundKind\.string "x" \[\]⟩\)\)\]\)\)\]/,
        )
        // a drop splits no option
        expect(printed).toMatch(
            /PreRowsC \[\w+, \w+\] \(fun x => !\w+\.narrowKeepsC x\)/,
        )
        expect(printed).not.toMatch(/PreRowsC [^\n]*belowAt/)
        // the pattern holds the option `A` whole, so no option splits
        const whole = leanPath({
            name: 'q',
            codec,
            paths: [['u', { narrow: object({ k: string('A') }) }]],
        })
        expect(whole).toMatch(
            /PreRowsC \[\w+, \w+\] \(fun x => x\.belowAt \.host \w+\)/,
        )
        expect(whole).not.toMatch(/SplitRowsC/)
    })
})
