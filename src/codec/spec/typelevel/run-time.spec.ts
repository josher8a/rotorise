/**
 * The type states what the run time does. Each test names a fact that the run time decides, and the
 * type has to agree: a refusal of the run time is a refusal of the type, and a type that decodes is
 * the type that the run time returns.
 *
 * A `@ts-expect-error` that becomes unused is the failure of a refusal that the type lost. An
 * `expectTypeOf` is the failure of a type that differs.
 */
import { describe, expect, expectTypeOf, it } from 'vitest'
import { set, tableEntry } from '../../../Rotorise'
import type { Decoded } from '../../codec'
import {
    array,
    at,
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
    number,
    object,
    optional,
    ref,
    scope,
    spread,
    string,
    union,
} from '../../codec'
import { dynamoNumber } from '../../prisms'
import type { StandardSchemaV1 } from '../../standard'

/** A Standard Schema v1 written by hand: a foreign held side that admits a `Date`. */
const dateSchema: StandardSchemaV1<Date> = {
    '~standard': {
        version: 1,
        vendor: 'handwritten',
        validate: (value) =>
            value instanceof Date
                ? { value }
                : { issues: [{ message: 'not a Date' }] },
    },
}
const born = () =>
    held(string, dateSchema, {
        encode: (day: Date) => day.toISOString(),
        decode: (text: string) => new Date(text),
    })

describe('a set of a legacy element builds, in the type of a scope entry as in the run time', () => {
    it('takes `set` of an entry over a `legacy` that reads one carrier', () => {
        const { Rate } = scope({
            Rate: legacy({ current: string, older: string('old') }),
        })
        expect(() => set(Rate)).not.toThrow()
    })

    it('refuses `set` of an entry over a `legacy` whose older term reads another carrier, as a set over a union of two carriers', () => {
        const { Rate } = scope({
            Rate: legacy({ current: decimal, older: string }),
        })
        // @ts-expect-error the two terms of the legacy read two carriers, as the options of a union of two carriers do
        expect(() => set(Rate)).toThrow(CodecError)
    })
})

describe('nullable refuses a term whose null point no term decides, in the type as in the run time', () => {
    it('refuses a `legacy`', () => {
        const older = { decode: (value: unknown) => String(value) }
        // @ts-expect-error a function of the caller decides the point, and the type reads no function
        expect(() => nullable(legacy({ current: string, older }))).toThrow(
            CodecError,
        )
    })

    it('refuses a `held` over a foreign schema', () => {
        // @ts-expect-error the schema is the top at run time, so it may reach the point
        expect(() => nullable(born())).toThrow(CodecError)
    })

    it('admits a `held` whose held side and inner term both exclude null', () => {
        const trimmed = nullable(
            held(string, string, {
                encode: (text: string) => text.trim(),
                decode: (text: string) => text,
            }),
        )
        expectTypeOf(trimmed.unsafeDecode).returns.toEqualTypeOf<
            string | null
        >()
    })
})

describe('a held over a foreign schema decodes the output of the schema, wherever the type reads the term', () => {
    const Pet = object({ name: string, born: born() })

    it('decodes a `Date` at a path', () => {
        const atBorn = at(Pet, ['born'])
        expectTypeOf(atBorn.unsafeDecode).returns.toEqualTypeOf<Date>()
        expect(
            atBorn.unsafeDecode({ S: '2026-01-01T00:00:00.000Z' }),
        ).toBeInstanceOf(Date)
    })

    it('decodes a `Date` in an entry of a scope', () => {
        const entry = scope({ Pet }).Pet
        expectTypeOf<Decoded<typeof entry>['born']>().toEqualTypeOf<Date>()
    })
})

describe('a variant with a rest keeps the rest in the decoded type', () => {
    const Pets = discriminatedUnion('kind', [
        object({ kind: string('dog') }, [string, optional(string)]),
        object({ kind: string('cat'), lives: number }),
    ])

    it('admits an undeclared name that the run time writes', () => {
        const written = Pets.unsafeEncode({ kind: 'dog', nickname: 'Rex' })
        expect(written).toEqual({
            M: { kind: { S: 'dog' }, nickname: { S: 'Rex' } },
        })
        expectTypeOf<{ kind: 'dog'; nickname: string }>().toMatchTypeOf<
            Decoded<typeof Pets>
        >()
    })
})

describe('a decimal literal is the spelling that the store returns, in the type as in the run time', () => {
    it('refuses a spelling that the store would normalise', () => {
        // @ts-expect-error the store returns '1.5' for '1.50'
        expect(() => decimal('1.50')).toThrow(CodecError)
        // @ts-expect-error the store returns '7' for '007'
        expect(() => decimal('007')).toThrow(CodecError)
    })

    it('admits the stored spelling', () => {
        expectTypeOf(decimal('1.5').unsafeDecode).returns.toEqualTypeOf<'1.5'>()
    })
})

describe('the row that tableEntry writes is the row that the codec of the entry writes', () => {
    type Keys = { TAG: 'META'; id: string }
    type Meta = Keys & { [key: string]: string }
    const Attributes = item(
        object({ TAG: string('META'), id: string }, [string, optional(string)]),
    )
    const Entry = tableEntry<Meta, never, Keys>()(
        { PK: ['id'] },
        { codec: Attributes },
    )

    it('types an undeclared name as the rest and the declared fields, and not as any attribute', () => {
        const meta = { TAG: 'META', id: 'b', extra: 'kept' } as Meta
        const row = Entry.unsafeToItem(meta)
        const encoded = Attributes.unsafeEncode(meta)
        expectTypeOf(row.extra).toEqualTypeOf(encoded.extra)
    })
})

describe('a slice keeps the rest of each variant that it keeps', () => {
    const Pets = discriminatedUnion('kind', [
        object({ kind: string('dog') }, [string, optional(string)]),
        object({ kind: string('cat'), lives: number }),
    ])
    const Sized = discriminatedUnion(
        ['kind', 'size'],
        [
            object({ kind: string('dog'), size: string('big') }, [
                string,
                optional(string),
            ]),
            object({
                kind: string('dog'),
                size: string('small'),
                lives: number,
            }),
        ],
    )

    it('admits an undeclared name in the extract of a tagged union', () => {
        const dogs = extract(Pets, object({ kind: string('dog') }))
        expect(dogs.unsafeEncode({ kind: 'dog', nickname: 'Rex' })).toEqual({
            M: { kind: { S: 'dog' }, nickname: { S: 'Rex' } },
        })
        expectTypeOf<{ kind: 'dog'; nickname: string }>().toMatchTypeOf<
            Decoded<typeof dogs>
        >()
    })

    it('admits an undeclared name in the exclude of a tagged union', () => {
        const notCats = exclude(Pets, object({ kind: string('cat') }))
        expect(notCats.unsafeEncode({ kind: 'dog', nickname: 'Rex' })).toEqual({
            M: { kind: { S: 'dog' }, nickname: { S: 'Rex' } },
        })
        expectTypeOf<{ kind: 'dog'; nickname: string }>().toMatchTypeOf<
            Decoded<typeof notCats>
        >()
    })

    it('admits an undeclared name in the extract of a dissection', () => {
        const bigs = extract(Sized, object({ size: string('big') }))
        expect(
            bigs.unsafeEncode({ kind: 'dog', size: 'big', nickname: 'Rex' }),
        ).toEqual({
            M: {
                kind: { S: 'dog' },
                size: { S: 'big' },
                nickname: { S: 'Rex' },
            },
        })
        expectTypeOf<{
            kind: 'dog'
            size: 'big'
            nickname: string
        }>().toMatchTypeOf<Decoded<typeof bigs>>()
    })
})

describe('the meet of two lists keeps the row of length zero, in the type as in the run time', () => {
    // a tree of tags: a tag, or a nest of trees
    const { Tags } = scope({
        Nest: array(ref('Tags')),
        Tags: union([string('PUPPY'), ref('Nest')]),
    })
    // a count that a scope entry names
    const { Count } = scope({ Count: ref('Weight'), Weight: dynamoNumber })
    const Labels = union([Tags, decimal('1', '2.5')])
    const Counts = array(union([Count, nullValue]))

    it('holds the empty list where the elements of a scope entry and of an array meet at `never`', () => {
        const both = meet(Labels, Counts)
        const none: Decoded<typeof both> = []
        expect(both.unsafeEncode(none)).toEqual({ L: [] })
        expect(both.unsafeDecode({ L: [] })).toEqual([])
    })

    it('holds the empty list of two arrays whose elements meet at `never`', () => {
        const both = meet(array(string('PUPPY')), array(dynamoNumber))
        expectTypeOf<Decoded<typeof both>>().toEqualTypeOf<readonly never[]>()
        expect(both.unsafeDecode({ L: [] })).toEqual([])
    })
})

describe('a position that the list does not hold is refused on the position, as the run time refuses it', () => {
    const Plain = item(object({ xs: list(string, number) }))
    const Suffix = item(object({ xs: list(string, spread(number), boolean) }))
    const Holds = item(object({ xs: list(string, spread(number)) }))

    it('refuses the position past a list with no spread, and the run time throws there', () => {
        expect(() =>
            at(Plain, [
                'xs',
                // @ts-expect-error the list holds no position past its prefix
                2,
            ]),
        ).toThrow(CodecError)
    })

    it('refuses the position past the prefix of a list with a suffix, and the run time refuses there', () => {
        // a refused path has the type never, so the binding states what the run time returns
        const refused: { decode(value: unknown): unknown } = at(Suffix, [
            'xs',
            // @ts-expect-error the position depends on the length, and a path carries no length
            1,
        ])
        expect(refused.decode({ L: [] })).toBeInstanceOf(CodecError)
    })

    it('refuses a name below a position, where the codec at the name holds no value', () => {
        const Below = item(
            object({
                xs: list(object({ b: optional(never) }), spread(string)),
            }),
        )
        expect(() =>
            at(Below, [
                'xs',
                0,
                // @ts-expect-error the codec at the name holds no value
                'b',
            ]),
        ).toThrow(CodecError)
    })

    it('keeps a path that crosses a place that holds a codec in one option only, where a longer path leaves it', () => {
        const Pets = item(
            object({
                pet: union([
                    object({ kind: string('dog'), tag: optional(never) }),
                    object({ kind: string('cat'), tag: object({ x: string }) }),
                ]),
            }),
        )
        expect(at(Pets, ['pet', 'tag', 'x']).unsafeDecode({ S: 'a' })).toBe('a')
    })

    it('keeps the position that the prefix or the spread holds, and the wide position', () => {
        expect(at(Holds, ['xs', 0]).unsafeDecode({ S: 'a' })).toBe('a')
        expect(at(Holds, ['xs', 4]).unsafeDecode({ N: '1' })).toBe(1)
        const wide: number = 2
        expect(() => at(Plain, ['xs', wide])).toThrow(CodecError)
    })
})
