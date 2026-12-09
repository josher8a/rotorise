/**
 * Attributes a spec does not declare.
 *
 * Some entity types are genuinely open — `{ vendorId } & { [Key in string]?: string | number |
 * boolean }` — so their extra keys are the domain rather than a surprise, and a codec that dropped
 * them would be wrong about what the entity *is*. It is the one thing total coverage cannot say.
 */
import { describe, expect, it } from 'vitest'
import { tableEntry } from '../../../Rotorise'
import type { AnyCodec, Decoded } from '../../codec'
import {
    CodecError,
    codecOfTerm,
    fill,
    item as itemOf,
    list,
    number,
    object,
    opaque,
    optional,
    partial,
    ref,
    refine,
    scope,
    string,
    termOf,
    undefinable,
    union,
} from '../../codec'
import { failed, orThrow } from '../../result'
import { checkMembersStable, checkRoundTrip } from '../../testing'

type VendorMeta = {
    readonly vendorId: 'ACME' | 'GLOBEX'
} & { [key: string]: string | number | boolean | undefined }

/**
 * The provider's own keys, whatever they are — numbers included, so `lossy` is stated.
 *
 * Refined rather than passed straight through, and the `as never` this replaces was hiding why.
 * `opaque` decodes to `unknown`, and this entity says its extra values are scalars — so the codec
 * cannot claim to produce what the index signature promises. An {@link AttributeCodec} carries its
 * value type in `encode`'s parameter *and* `decode`'s result, which makes it invariant, so the
 * mismatch is real rather than a variance technicality. Where an entity is honestly open —
 * `{ [key: string]: unknown }` — `opaque('lossy')` fits with nothing around it.
 */
const scalar = refine(
    opaque('lossy'),
    (value): value is string | number | boolean | undefined =>
        value === undefined ||
        typeof value === 'string' ||
        typeof value === 'number' ||
        typeof value === 'boolean',
    {
        describe: 'a string, number or boolean',
        // `opaque` also generates lists, maps and sets, which this rejects; saying what one looks
        // like keeps the property run the size it claims to be
        arbitrary: (rng) =>
            [undefined, 'a', '', 0, 1, -1, 1.5, true, false][
                Math.floor(rng() * 9)
            ] as string | number | boolean | undefined,
    },
)

const Meta = itemOf(
    object({ vendorId: string('ACME', 'GLOBEX') }, [string, optional(scalar)]),
)

describe('an open type', () => {
    const meta: VendorMeta = {
        vendorId: 'ACME',
        holdId: 'lock-1',
        expiresIn: 30,
        renewable: true,
    }

    it('carries the keys the spec does not name', () => {
        const item = Meta.unsafeEncode(meta)
        expect(item.vendorId).toEqual({ S: 'ACME' })
        expect(item.holdId).toEqual({ S: 'lock-1' })
        expect(item.expiresIn).toEqual({ N: '30' })
        expect(item.renewable).toEqual({ BOOL: true })
    })

    it('round-trips them', () => {
        expect(Meta.unsafeDecode(Meta.unsafeEncode(meta))).toEqual(meta)
    })

    it('keeps them across a read-modify-write', () => {
        expect(() =>
            checkMembersStable(Meta, [Meta.unsafeEncode(meta)]),
        ).not.toThrow()
    })

    it('a patch writes a name that the open entry admits', () => {
        const Patch = itemOf(partial(Meta))
        const patch = Patch.encode({ holdId: 'lock-2', expiresIn: 60 })
        expect(patch).toEqual({
            holdId: { S: 'lock-2' },
            expiresIn: { N: '60' },
        })
        // the patch writes each name as the whole item writes it
        const whole = Meta.unsafeEncode({
            ...meta,
            holdId: 'lock-2',
            expiresIn: 60,
        })
        expect(patch).toEqual({
            holdId: whole.holdId,
            expiresIn: whole.expiresIn,
        })
        // and through the open entry's codec, which refuses what that codec refuses
        expect(Patch.encode({ holdId: [] as never })).toBeInstanceOf(CodecError)
    })

    it('decodes an attribute no version of the code has ever seen', () => {
        const fromTheFuture = {
            ...Meta.unsafeEncode(meta),
            addedLastWeek: { S: 'by another service' },
        }
        expect(Meta.unsafeDecode(fromTheFuture).addedLastWeek).toBe(
            'by another service',
        )
    })
})

describe('an open object entry', () => {
    it('refuses a required wildcard because it means at least one matching key', () => {
        expect(() =>
            // @ts-expect-error a wildcard cannot require an unnamed attribute
            object([string, scalar]),
        ).toThrow(
            /an open key entry must be optional, because a required wildcard means at least one matching key/,
        )
        expect(() =>
            // @ts-expect-error a fill value marks a required object slot
            object([string, fill(string, 'current')]),
        ).toThrow(
            /an open key entry must be optional, because a required wildcard means at least one matching key/,
        )
    })

    it('allows a required literal key set', () => {
        const Declared = itemOf(object([string('current'), string]))
        expect(Declared.unsafeDecode({ current: { S: 'v1' } })).toEqual({
            current: 'v1',
        })
    })

    // The type admits each declaration below, so the refusal at construction is the only gate. An
    // object holds one codec per name and one open block: a second declaration would replace the
    // first one, and the item would read and write with a codec that the caller did not see last
    it('refuses a name declared twice, because the later declaration would replace the earlier one', () => {
        expect(() => object({ a: string }, [string('a'), scalar])).toThrow(
            /'a' is declared more than once/,
        )
        expect(() =>
            object([string('a'), string], [string('a'), optional(string)]),
        ).toThrow(/'a' is declared more than once/)
    })

    it('refuses a second open entry, because the second wildcard would replace the first', () => {
        expect(() =>
            object([string, optional(string)], [string, optional(scalar)]),
        ).toThrow(/an object has at most one open key entry/)
    })

    it('refuses a refined entry key, because an object block is keyed by all strings or by named keys', () => {
        expect(() =>
            object([
                refine(string, (key: string): key is string => key !== ''),
                optional(string),
            ]),
        ).toThrow(
            /an object entry key must be `string` or a string literal key set/,
        )
    })

    /**
     * An entry key declares the names that it pins. A union with no option pins no name, and an
     * empty list of names is how the wildcard reads, so the entry once opened the object to every
     * key. The key is a typo, as an empty option list is at a union of options.
     */
    it('refuses a key set with no name, which would read as the wildcard', () => {
        // a hand-built term, because `union([])` is `never`
        const empty = codecOfTerm({ kind: 'union', options: [] }) as AnyCodec
        // @ts-expect-error the type refuses a key that is no string codec, and the run time refuses it too
        expect(() => object([empty, optional(string)])).toThrow(
            'an object entry key is a union with no option, which names no key',
        )
        expect(() => object([union([]), optional(string)])).toThrow(
            'an object entry key must be `string` or a string literal key set',
        )
    })
})

// An absent field writes no entry, so the map of an open object holds no `undefined` entry. The
// encoded type states the same fact, and the object is an attribute that nests in each former
describe('an open object with an absent field nests in another codec', () => {
    const withOptional = object({ a: optional(number) }, [
        string,
        optional(opaque('lossy')),
    ])
    const withUndefinable = object({ a: undefinable(number) }, [
        string,
        optional(opaque('lossy')),
    ])
    const keep = <V>(value: V): value is V => value !== null

    it('nests an optional field beside an open entry in each former, and writes no entry for the absent field', () => {
        expect(object({ x: withOptional }).unsafeEncode({ x: {} })).toEqual({
            M: { x: { M: {} } },
        })
        expect(union([withOptional, string]).unsafeEncode({})).toEqual({
            M: {},
        })
        expect(list(withOptional).unsafeEncode([{}])).toEqual({
            L: [{ M: {} }],
        })
        expect(refine(withOptional, keep).unsafeEncode({})).toEqual({ M: {} })
        expect(
            scope({ At: ref('X'), X: withOptional }).At.unsafeEncode({}),
        ).toEqual({ M: {} })
    })

    it('nests an undefinable field beside an open entry in each former, and writes no entry for the absent field', () => {
        const absent = { a: undefined }
        expect(
            object({ x: withUndefinable }).unsafeEncode({ x: absent }),
        ).toEqual({ M: { x: { M: {} } } })
        expect(union([withUndefinable, string]).unsafeEncode(absent)).toEqual({
            M: {},
        })
        expect(list(withUndefinable).unsafeEncode([absent])).toEqual({
            L: [{ M: {} }],
        })
        expect(refine(withUndefinable, keep).unsafeEncode(absent)).toEqual({
            M: {},
        })
        expect(
            scope({ At: ref('X'), X: withUndefinable }).At.unsafeEncode(absent),
        ).toEqual({ M: {} })
    })

    it('refuses an undefined entry at the type, because the run time never writes one', () => {
        type Written = ReturnType<typeof withOptional.unsafeEncode>
        const written: Written = withOptional.unsafeEncode({ a: 1, z: true })
        expect(written).toEqual({ M: { a: { N: '1' }, z: { BOOL: true } } })
        // @ts-expect-error an undeclared name holds no `undefined` entry
        const undeclared: Written = { M: { z: undefined } }
        // @ts-expect-error an absent field writes no entry, so its name holds no `undefined` entry
        const declared: Written = { M: { a: undefined } }
        expect([undeclared, declared]).toHaveLength(2)
    })
})

describe('a strict object', () => {
    const Closed = itemOf(object({ id: string }))

    it('refuses an undeclared attribute on the way in', () => {
        expect(() =>
            Closed.unsafeDecode({ id: { S: 'w1' }, retired: { S: 'x' } }),
        ).toThrow(CodecError)
    })

    it('refuses a read-modify-write that contains an undeclared attribute', () => {
        const stored = { id: { S: 'w1' }, retired: { S: 'x' } }
        expect(() => Closed.unsafeEncode(Closed.unsafeDecode(stored))).toThrow(
            CodecError,
        )
    })

    it('refuses an undeclared name on the way out, and returns the refusal that names the name', () => {
        const entry = { id: 'w1', retired: 'x' } as never
        const written = Closed.encode(entry)
        expect(written).toBeInstanceOf(CodecError)
        expect(String(written)).toContain(
            "'retired' is not an attribute this codec declares",
        )
        expect(() => Closed.unsafeEncode(entry)).toThrow(CodecError)
        expect(() => Closed.unsafeEncode(entry)).toThrow(
            "'retired' is not an attribute this codec declares",
        )
    })

    it('refuses an undeclared attribute in a patch', () => {
        expect(() =>
            itemOf(partial(Closed)).unsafeEncode({ retired: 'x' } as never),
        ).toThrow(CodecError)
    })

    it('refuses an undeclared name in a patch with the text of the whole write, because one body writes both', () => {
        const patch = itemOf(partial(Closed)).encode({ retired: 'x' } as never)
        const whole = Closed.encode({ id: 'w1', retired: 'x' } as never)
        expect(patch).toBeInstanceOf(CodecError)
        expect((patch as CodecError).message).toEqual(
            (whole as CodecError).message,
        )
    })

    it('is what the member law is told, rather than left to infer', () => {
        // the undeclared attribute refuses on the way in, so no re-encode can lose it
        expect(() =>
            checkMembersStable(Closed, [
                { id: { S: 'w1' }, retired: { S: 'x' } },
            ]),
        ).toThrow(CodecError)
    })
})

describe("'refuse', for a service that owns its table", () => {
    const Strict = itemOf(object({ id: string }))

    /**
     * **Pins wording no law has, deliberately.** The refusal is asserted as a `CodecError` beside
     * it; what the regex adds is the diagnostic, which is this test's subject. Here it is that `'refuse'`
     * says the schema and the data have *drifted*.
     */
    it('reports drift instead of ignoring it', () => {
        expect(() =>
            Strict.unsafeDecode({ id: { S: 'w1' }, addedLastWeek: { S: 'x' } }),
        ).toThrow(CodecError)
        expect(() =>
            Strict.unsafeDecode({ id: { S: 'w1' }, addedLastWeek: { S: 'x' } }),
        ).toThrow(/the schema and the data have drifted apart/)
    })

    it('is untroubled by an item that carries exactly what it declares', () => {
        expect(Strict.unsafeDecode({ id: { S: 'w1' } })).toEqual({ id: 'w1' })
        checkRoundTrip(Strict, { count: 50, seed: 1 })
    })
})

/**
 * **The policy, in the term.**
 *
 * `Term` is this library's own abstract syntax, and `src/codec/lean/lean.ts` reads it to reconstruct the
 * equivalent term in `formal/`. The body records the model's open block: absent for the closed
 * body, and the block's term where the body is open.
 *
 * `.item.rest` did carry the policy the whole time, so this was reachable from a *top-level* codec.
 * It is not reachable from a definition walk, which is the only surface a consumer has once it has
 * descended into a nested `object(...)`: `def.of` is typed `Record<string, AnyCodec>`, and `AnyCodec`
 * has no `item`. The last test here is that walk.
 */
describe('the rest policy a definition records', () => {
    it('records the strict policy', () => {
        const def = object({ id: string }).def
        expect(def.kind).toBe('object')
        expect(def.kind === 'object' && def.body.rest).toBe(undefined)
    })

    /**
     * The policy is recorded as the rest codec's **term**, and identity is what is asserted.
     *
     * A definition's children are terms, so the third policy is `scalar`'s term rather than
     * `scalar`. What the rule needs is unchanged and is what this checks: the two states are
     * two values, and the open one is enough to rebuild the codec a consumer must run. `codecOfTerm`
     * memoises on the frozen term, so rebuilding it runs what was declared.
     *
     * What the walk owes is the behaviour, which is what the second line asks.
     */
    it('records a rest codec as its term, not as a flag', () => {
        const def = object({ vendorId: string('ACME', 'GLOBEX') }, [
            string,
            optional(scalar),
        ]).def
        expect(def).toMatchObject({ kind: 'object' })
        expect(def.kind === 'object' && def.body.rest).toBe(scalar.def)
        expect(codecOfTerm(termOf(scalar)).encode('x' as never)).toEqual(
            scalar.encode('x'),
        )
    })

    /**
     * The refusal that only a cast can reach, and it had no test.
     *
     * `termOf` is the one place a child is taken from something a caller handed over, and since a
     * codec's definition became a term the checker refuses a field before the call is written. That
     * makes the branch look dead and it is not: a brand is not a proof and a cast defeats a brand.
     * Deleting the branch keeps the whole suite green and `tsc` alone objects, which is how this test
     * came to be written — the refusal is load bearing for the type and was unpinned for behaviour.
     */
    it('refuses a field where a term is taken, reached past a cast', () => {
        expect(() => termOf(optional(string) as unknown as AnyCodec)).toThrow(
            /marks a \*field\*/,
        )
        expect(() => termOf(fill(string, 'x') as unknown as AnyCodec)).toThrow(
            /this position takes a term/,
        )
    })

    it('agrees with the policy the item codec reports', () => {
        const closed = object({ id: string })
        expect(itemOf(closed).rest).toBe(undefined)
        expect(closed.def.kind === 'object' && closed.def.body.rest).toBe(
            undefined,
        )
        const open = object({ id: string }, [string, optional(string)])
        expect(open.def.kind === 'object' && open.def.body.rest).toBe(
            termOf(itemOf(open).rest),
        )
    })

    /**
     * The defect, as a consumer would have met it: two specs differing only in a *nested* policy.
     *
     * A definition walk hands out a term, and a term has no item reading, so the term alone must say
     * whether the nested body is closed.
     *
     * The walk is one step shorter than it was: a field holds the child's *term*, so descending
     * into a nested object is a field lookup rather than a field lookup and then a `.def` read.
     */
    it('survives a walk into a nested object, where `item` is not offered', () => {
        const restOfNested = (codec: AnyCodec): unknown => {
            const def = codec.def
            if (def?.kind !== 'object') throw new Error('not an object')
            const innerDef = def.body.fields.inner?.def
            if (innerDef?.kind !== 'object') throw new Error('not nested')
            return innerDef.body.rest
        }

        expect(restOfNested(object({ inner: object({ id: string }) }))).toBe(
            undefined,
        )
    })
})

/**
 * Reaching a rest policy from `tableEntry`.
 *
 * `tableEntry` used to take a spec and build the codec itself, with every option at its default —
 * so the policy an open type needs could not be reached from the entry point a repository uses. It
 * takes a built codec now, which carries its own options and needs no signature change here for
 * whatever `item` grows next.
 */
describe('a built codec passed to tableEntry', () => {
    /**
     * The closed part, named on its own so the key schema can be checked against it.
     *
     * An entity with a string index signature states no attribute name `keyof` can find, so a
     * schema checked against `Meta` is checked against nothing — `['nonsense']` would be as valid
     * as `['id']`. `MetaKeys` is the type `Meta` was built from, so naming it costs nothing.
     */
    type MetaKeys = { TAG: 'META'; id: string }
    type Meta = MetaKeys & { [key: string]: unknown }

    const Attributes = itemOf(
        object({ TAG: string('META'), id: string }, [
            string,
            optional(opaque('lossy')),
        ]),
    )
    it('round-trips the attributes the spec does not name', () => {
        // generation reaches the rest policy now, so this exercises the open part and not only the
        // closed one — which is what the definition recording `rest` bought
        checkRoundTrip(Attributes, { count: 200, seed: 20260828 })
    })

    const Entry = tableEntry<Meta, never, MetaKeys>()(
        { PK: ['id'], SK: ['TAG'] },
        { codec: Attributes },
    )

    it('checks a key component against the attributes the entity states', () => {
        const _typo = () =>
            tableEntry<Meta, never, MetaKeys>()(
                // @ts-expect-error there is no `nonsense` attribute to build a key from
                { PK: ['nonsense'] },
                { codec: Attributes },
            )
        void _typo
    })
    const meta = { TAG: 'META', id: 'b', extra: 'kept', n: 3 } as Meta

    it('carries the policy the spec form could not express', () => {
        const item = Entry.unsafeToItem(meta)
        expect(item.extra).toEqual({ S: 'kept' })
        expect(item.n).toEqual({ N: '3' })
    })

    it('still computes the keys', () => {
        const item = Entry.unsafeToItem(meta)
        expect(item.PK).toEqual({ S: 'ID#b' })
        expect(item.SK).toEqual({ S: 'TAG#META' })
    })

    it('keeps the computed keys out of the entity', () => {
        // a rest policy sweeps up what the spec does not declare, and the keys are not declared —
        // so they are removed before decoding rather than left to be swept in
        const back = Entry.unsafeFromItem(Entry.unsafeToItem(meta))
        expect(back).toEqual(meta)
        expect(back).not.toHaveProperty('PK')
        expect(back).not.toHaveProperty('SK')
    })

    it('takes a plain spec too, which is the short form', () => {
        type Closed = { id: string; name: string }
        const Short = tableEntry<Closed>()(
            { PK: ['id'] },
            {
                codec: itemOf(object({ id: string, name: string })),
            },
        )
        expect(Short.unsafeToItem({ id: 'a', name: 'n' })).toEqual({
            id: { S: 'a' },
            name: { S: 'n' },
            PK: { S: 'ID#a' },
        })
    })
})

describe('an object with a rest of another type decodes the values that the run time gives', () => {
    const rested = object({ a: string }, [string, optional(number)])

    it('admits an item that holds only its declared field', () => {
        const only: Decoded<typeof rested> = { a: 'x' }
        const back = orThrow(rested.decode(orThrow(rested.encode(only))))
        expect(back).toEqual(only)
    })

    it('admits an undeclared name at the rest type beside a declared field of another type', () => {
        const both: Decoded<typeof rested> = { a: 'x', b: 1 }
        const back = orThrow(rested.decode(orThrow(rested.encode(both))))
        expect(back).toEqual(both)
    })

    /**
     * **The index is wider than the run time.** TypeScript has no type for "each other key holds
     * `T`". The index admits the declared field type at an undeclared name, and the run time refuses
     * that value.
     */
    it('admits in the type a declared field type at an undeclared name, and the run time refuses the value', () => {
        const wide: Decoded<typeof rested> = { a: 'x', c: 'y' }
        expect(failed(rested.encode(wide))).toBe(true)
    })
})
