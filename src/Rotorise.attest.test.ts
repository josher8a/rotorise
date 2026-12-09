import { attest } from '@ark/attest'
import { describe, it } from 'vitest'
import { floor } from './attestPin'
import {
    array,
    discriminatedUnion,
    held,
    item as itemOf,
    never,
    nullable,
    object,
    opaque,
    string,
    union,
} from './codec/codec'
import type { StandardSchemaV1 } from './codec/standard'
import { tableEntry, tableItem } from './Rotorise'

/**
 * The pins of `attest.instantiations` measure the block of one `it` apart from the file: attest
 * type-checks the file with each `it` call removed, then adds the block at the top level of that
 * file, and reports the difference. A name that the block reads from the scope of `describe` is
 * unbound at the top level, so the block measures an error. The type and the entry that the blocks
 * read are declared at the top level for that reason.
 *
 * A pin fails where the count rises more than 10 percent above the pin: `setupVitest.ts` sets the
 * threshold of attest. attest passes each fall, so `floor` of `attestPin.ts` fails a count that
 * lies more than 10 percent under the pin, and a block that measures an error fails.
 */
type User = {
    id: string
    orgId: string
    role: 'admin' | 'user' | 'guest'
    metadata: {
        lastLogin: number
        tags: string[]
    }
}

const userSchema = tableEntry<User>()({
    PK: [
        { at: 'orgId', value: (id: string) => `ORG:${id}` },
        { at: 'id', value: (id: string) => `USER:${id}` },
    ],
    SK: ['role'],
    GSI1PK: [{ at: 'role', value: (role: string) => `ROLE:${role}` }],
})

type WideNames =
    `${'a' | 'b' | 'c' | 'd' | 'e'}${0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9}`
type WideVariant<Tag extends string> = {
    id: string
    tag: Tag
    kind: string
} & { [name in WideNames]: string }

type Kennel = {
    id: string
    kind: string
    f0: string
    f1: string
    f2: string
    f3: string
    f4: string
    f5: string
    f6: string
    f7: string
    f8: string
    f9: string
    f10: string
    f11: string
    f12: string
    f13: string
    f14: string
    f15: string
}
const kennelCodec = itemOf(
    object({
        id: string,
        kind: string,
        f0: string,
        f1: string,
        f2: string,
        f3: string,
        f4: string,
        f5: string,
        f6: string,
        f7: string,
        f8: string,
        f9: string,
        f10: string,
        f11: string,
        f12: string,
        f13: string,
        f14: string,
        f15: string,
    }),
)

const variantOf = <const Tag extends string>(tag: Tag) =>
    object({
        id: string,
        tag: string(tag),
        kind: string,
        f0: string,
        f1: string,
        f2: string,
        f3: string,
        f4: string,
        f5: string,
        f6: string,
        f7: string,
        f8: string,
        f9: string,
        f10: string,
        f11: string,
        f12: string,
        f13: string,
        f14: string,
        f15: string,
    })
const [variantA, variantB, variantC, variantD] = [
    variantOf('A'),
    variantOf('B'),
    variantOf('C'),
    variantOf('D'),
] as const

const wideEntry = tableEntry<
    WideVariant<'A'> | WideVariant<'B'> | WideVariant<'C'> | WideVariant<'D'>
>()({
    PK: ['id'],
    SK: {
        discriminator: 'tag',
        spec: { A: ['kind'], B: ['kind'], C: ['id'], D: ['id', 'kind'] },
    },
})

describe('Rotorise Performance Baseline', () => {
    it('measures instantiation count for tableEntry', () => {
        // the block declares its own entity: an entry outside the block over the same type pays
        // for a part of the count, and the pin reads the rest only
        type Member = {
            id: string
            orgId: string
            role: 'admin' | 'user' | 'guest'
            metadata: {
                lastLogin: number
                tags: string[]
            }
        }
        tableEntry<Member>()({
            PK: [
                { at: 'orgId', value: (id: string) => `ORG:${id}` },
                { at: 'id', value: (id: string) => `USER:${id}` },
            ],
            SK: ['role'],
            GSI1PK: [{ at: 'role', value: (role: string) => `ROLE:${role}` }],
        })
        // 2091 -> 1158: a component is a record that holds its tag, function and default, so the constraint of a name is one record in place of three function arms, and the key type reads the label, the value and the default from named properties. The measured count at the base was 2459.
        // 1158 -> 1203: the check of a dead arm in a match with the form `spec` runs for each call, and reads one gate for a schema with no such match. The owner ruled that the pin rises by this count.
        // 1203 -> 1314: the type of the schema refuses a property of a component record that the record does not have, as the run time does. The owner ruled that the pin rises by this count.
        // 1314 -> 1329: the untagged union codec is refused at the codec, where the key reads a held codec. Owner ruling 2026-11-23.
        // 1329 -> 1368: the gate of the exact check reads whether each component record holds a transform and a default.
        // 1368 -> 1392: the type refuses a part of a key spec that has the type any. Owner ruling 2026-12-07.
        // 1392 -> 1192: one test passes the schema before inference, in place of one test in each of the five checks.
        // 1192 -> 1030: the checks of the schema sit inside `NoInfer`, so inference does not read their branches.
        attest.instantiations([1030, 'instantiations'])
        floor(1030)
    })

    it('measures instantiation count for key generation', () => {
        userSchema.unsafeKey('PK', { orgId: '123', id: '456' })
        // 3751 -> 3823: the builder of the key type reads the case of each component (can be
        // absent, never absent, always absent). Each call pays the read, and a partial call also
        // derives the case from the value of the component
        // 3823 -> 3617: a component is a record that holds its tag, function and default, so the constraint of a name is one record in place of three function arms, and the key type reads the label, the value and the default from named properties. The measured count at the base was 3738.
        // refreshed 2026-11-23: the literal drifted under the 20 percent threshold
        attest.instantiations([3636, 'instantiations'])
        floor(3636)
    })

    it('measures the first key of a union entity of many names, because the attributes pick each name once', () => {
        // the first call computes the constraint of the attributes of a generic spec. A pick there
        // that distributes over the names builds one record for each name of each variant
        wideEntry.unsafeKey('PK', { id: '1' })
        attest.instantiations([4478, 'instantiations'])
        floor(4478)
    })

    it('measures an entry with the codec of a record of many fields, because the codec and the entity are compared as one object', () => {
        // the check of the codec compares the fields of the codec with the entity. A walk of one field at a
        // time builds a pick of each field, so the check runs the walk only to name a field that fails
        tableItem<Kennel>()(
            { PK: ['id'], SK: ['kind'] },
            { codec: kennelCodec },
        )
        // 6175 -> 4641: the check compares no signature of the encode side, so the checker builds no type that an encode returns
        // 4641 -> 3908: the check omits the pin of the written attributes, which the codec and the check build from one spec
        // 3908 -> 3256: the check reads the spec without NoInfer, so the decoded object of the codec is one instantiation
        // 3256 -> 3625: the block builds a `tableItem`. The block measured 3557 when the table item split from the
        // entry, and 3625 when the entry lost its codec. The three blocks of `tableEntry` fell by 54 in that pass
        attest.instantiations([3625, 'instantiations'])
        floor(3625)
    })

    it('measures the codec of a union of many fields, because the decoded type of each option reads no encode result', () => {
        // the decoded type of a codec matches the decode side and the parameters of the encode side. The result
        // of encode is the stored item, and a match against it builds the item of each option
        itemOf(
            discriminatedUnion('tag', [variantA, variantB, variantC, variantD]),
        )
        attest.instantiations([6787, 'instantiations'])
        floor(6787)
    })

    it('verifies type outputs with snapshots', () => {
        attest(
            userSchema.unsafeKey('PK', { orgId: '123', id: '456' }),
        ).type.toString.snap('`ORGID#${string}#ID#${string}`')
        attest(
            userSchema.unsafeKey('SK', { role: 'admin' }),
        ).type.toString.snap('"ROLE#admin"')
        attest(userSchema.key('SK', { role: 'admin' })).type.toString.snap(
            'Result<"ROLE#admin">',
        )
    })

    describe('Error Diagnostics', () => {
        it('reports error for invalid schema key', () => {
            const invalidSchema = tableEntry<User>()({
                // @ts-expect-error
                INVALID: 123,
            })
            attest(
                invalidSchema.infer.INVALID,
            ).type.toString.snap(`  | ErrorMessage<"Invalid schema definition">
  | undefined`)
        })

        it('reports error for invalid top-level key in .key()', () => {
            attest(() =>
                // @ts-expect-error
                userSchema.key('NON_EXISTENT', { id: '123' }),
            ).throws.snap('RotoriseError: Key NON_EXISTENT not found in schema')
        })

        it('reports error for invalid Spec type, in the type and at construction', () => {
            const build = () =>
                tableEntry<User>()({
                    // @ts-expect-error
                    BAD_SPEC: { invalid: 'logic' },
                })
            attest(build).throws.snap(
                "RotoriseError: 'BAD_SPEC': a key spec is a name, a path, a list of components, null, or a match",
            )
            const read = () => build().infer.BAD_SPEC
            attest(read).type.toString.snap(`() =>
  | ErrorMessage<"Invalid schema definition">
  | undefined`)
        })
    })
})

/**
 * **A union's type leaves compatibility to the declaration.**
 *
 * A union is the join of its options, and the type cannot see whether a pair is compatible: two
 * options that decode to one type can be two restrictions of one base, or a base and an adapter
 * that writes another attribute. So the type refuses no pair, and `union` refuses at the
 * declaration a pair that it cannot show compatible.
 */
describe('the union a caller declares at compile time', () => {
    it('types overlapping, nested and repeated options, because compatibility is decided at the declaration', () => {
        attest(union([string, string('A')]).def.kind).equals('union')
        attest(union([opaque, string]).def.kind).equals('union')
        attest(union([string, never]).def.kind).equals('union')
        attest(
            union([object({ a: string }), object({ a: string })]).def.kind,
        ).equals('union')
    })
})

describe('a path that the type does not see', () => {
    it('names the gap of the type, and not a member that the codec writes', () => {
        attest(() =>
            tableItem<{ id: string; meta: { note: string } | null }>()(
                // @ts-expect-error the type does not see below nullable
                { PK: ['id'], GSI1SK: { at: ['meta', 'note'] } },
                {
                    codec: itemOf(
                        object({
                            id: string,
                            meta: nullable(object({ note: string })),
                        }),
                    ),
                },
            ),
        ).type.errors.snap(
            "Type '{ at: [\"meta\", \"note\"]; }' is not assignable to type '{ readonly at: readonly [\"meta\", \"note\"]; } & ErrorMessage<\"[tableEntry] 'GSI1SK' is built from 'meta.note', and the type gives no member for that path. Address the attribute itself, or a path that the type enters. The codec has no field there, or the type does not see below nullable, a ref, a union with a leaf opti...'.Property '[errorMessage]' is missing in type '{ at: [\"meta\", \"note\"]; }' but required in type 'ErrorMessage<\"[tableEntry] 'GSI1SK' is built from 'meta.note', and the type gives no member for that path. Address the attribute itself, or a path that the type enters. The codec has no field there, or the type does not see below nullable, a ref, a union with a leaf option, or the open rest of the item\">'.",
        )
    })

    it('names the instruction first for a component that the codec cannot address, because the compiler cuts the print of a long type', () => {
        attest(() =>
            tableItem<{ id: string; meta: { note: string } | string }>()(
                {
                    PK: ['id'],
                    // @ts-expect-error the type does not see below a union with a leaf option
                    GSI1SK: [{ at: ['meta', 'note'] }],
                },
                {
                    codec: itemOf(
                        object({
                            id: string,
                            meta: union([object({ note: string }), string]),
                        }),
                    ),
                },
            ),
        ).type.errors.snap(
            'Type \'{ at: ["meta", "note"]; }\' is not assignable to type \'{ readonly at: readonly ["meta", "note"]; } & { readonly at: readonly ["meta", "note"]; } & ErrorMessage<"[tableEntry] \'meta.note\' is a component, and the codec cannot address that path. Address the attribute itself, or a path that the type enters. The codec has no field there, or the type does not see below nullabl...\'.Property \'[errorMessage]\' is missing in type \'{ at: ["meta", "note"]; }\' but required in type \'ErrorMessage<"[tableEntry] \'meta.note\' is a component, and the codec cannot address that path. Address the attribute itself, or a path that the type enters. The codec has no field there, or the type does not see below nullable, a ref, a union with a leaf option, or the open rest of the item">\'.',
        )
    })

    it('names the name that the entity lacks for a path that no option holds, because the read of a path is empty there', () => {
        attest(() =>
            tableEntry<{ id: string; to: { ownerId: string } }>()({
                PK: ['id'],
                // @ts-expect-error `to.zz` is no path of the entity
                GSI1SK: [{ at: ['to', 'zz'] }],
            }),
        ).type.errors.snap(
            'Type \'{ at: ["to", "zz"]; }\' is not assignable to type \'{ readonly at: readonly ["to", "zz"]; } & ErrorMessage<"\'to.zz\' is no name or path of the entity">\'.Property \'[errorMessage]\' is missing in type \'{ at: ["to", "zz"]; }\' but required in type \'ErrorMessage<"\'to.zz\' is no name or path of the entity">\'.',
        )
    })

    it('names the member rule for an object at a path of an entry with no codec, because no codec has a gap', () => {
        attest(() =>
            tableEntry<{ id: string; meta: { note: { text: string } } }>()({
                PK: ['id'],
                // @ts-expect-error an object is none of S, N and B
                GSI1SK: { at: ['meta', 'note'] },
            }),
        ).type.errors.snap(
            "Type '{ at: [\"meta\", \"note\"]; }' is not assignable to type '{ readonly at: readonly [\"meta\", \"note\"]; } & ErrorMessage<\"[tableEntry] 'GSI1SK' is built from 'meta.note', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B\">'.Property '[errorMessage]' is missing in type '{ at: [\"meta\", \"note\"]; }' but required in type 'ErrorMessage<\"[tableEntry] 'GSI1SK' is built from 'meta.note', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B\">'.",
        )
    })

    it('names the member rule for a list at a plain name, because a key attribute of DynamoDB is S, N or B', () => {
        attest(() =>
            tableItem<{ id: string; tags: string[] }>()(
                {
                    PK: ['id'],
                    // @ts-expect-error a list is none of S, N and B
                    GSI1SK: 'tags',
                },
                { codec: itemOf(object({ id: string, tags: array(string) })) },
            ),
        ).type.errors.snap(
            "Type '\"tags\"' is not assignable to type '\"tags\" & ErrorMessage<\"[tableEntry] 'GSI1SK' is built from 'tags', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B\">'.Type 'string' is not assignable to type 'ErrorMessage<\"[tableEntry] 'GSI1SK' is built from 'tags', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B\">'.",
        )
    })
})

describe('a component whose value can be null', () => {
    it('names the record with a function that reads the null, because a default stands for an absent value only', () => {
        attest(() =>
            tableEntry<{ id: string; chip: { serial: string | null } }>()({
                PK: ['id'],
                // @ts-expect-error a component with no function does not print a null
                SK: [{ at: ['chip', 'serial'] }],
            }),
        ).type.errors.snap(
            'Type \'{ at: ["chip", "serial"]; }\' is not assignable to type \'{ readonly at: readonly ["chip", "serial"]; } & ErrorMessage<"\'chip.serial\' can be null: write a record with a function that reads the null">\'.Property \'[errorMessage]\' is missing in type \'{ at: ["chip", "serial"]; }\' but required in type \'ErrorMessage<"\'chip.serial\' can be null: write a record with a function that reads the null">\'.',
        )
    })
})

describe('an entity that is a union', () => {
    type Housed = { petId: string; species: 'CAT'; adopted: boolean }
    type Kennelled = { petId: string; species: 'DOG'; adopted: boolean }
    const flag: StandardSchemaV1<boolean> = {
        '~standard': {
            version: 1,
            vendor: 'probe',
            validate: (v) =>
                typeof v === 'boolean'
                    ? { value: v }
                    : { issues: [{ message: 'no' }] },
        },
    }
    const Adopted = held(string('Y', 'N'), flag, {
        encode: (b: boolean) => (b ? 'Y' : 'N'),
        decode: (s: string) => s === 'Y',
    })

    it('refuses a record of codecs at the option codec, because a record states the attributes of one variant', () => {
        attest(() =>
            tableItem<Housed | Kennelled>()(
                { PK: ['petId'], SK: 'adopted' },
                {
                    // @ts-expect-error a record of codecs names the attributes of one variant
                    codec: {
                        petId: string,
                        species: string('CAT', 'DOG'),
                        adopted: Adopted,
                    },
                },
            ),
        ).type.errors.snap(
            'Type \'{ petId: StringCodec; species: AttributeCodec<"CAT" | "DOG", Attribute<"S">> & TermMark<["union", [LitT<"string", "CAT">, LitT<"string", "DOG">]]>; adopted: AttributeCodec<...> & ... 1 more ... & Free<...>; }\' is not assignable to type \'ErrorMessage<"[tableEntry] an entity that is a union takes a codec `union` built with a discriminator, because a record of codecs states the attributes of one variant"> & { ...; }\'.Property \'[errorMessage]\' is missing in type \'{ petId: StringCodec; species: AttributeCodec<"CAT" | "DOG", Attribute<"S">> & TermMark<["union", [LitT<"string", "CAT">, LitT<"string", "DOG">]]>; adopted: AttributeCodec<...> & ... 1 more ... & Free<...>; }\' but required in type \'ErrorMessage<"[tableEntry] an entity that is a union takes a codec `union` built with a discriminator, because a record of codecs states the attributes of one variant">\'.',
        )
    })

    it('names the field that decodes to a type that the entity does not admit, because the codec states the field', () => {
        attest(() =>
            tableItem<{ id: string; age: number }>()(
                { PK: ['id'] },
                // @ts-expect-error age decodes to a string
                { codec: itemOf(object({ id: string, age: string })) },
            ),
        ).type.errors("'age' decodes to a type that the entity does not admit")
    })

    it('refuses a record of attributes where the entity is no union, because a record carries no reader of paths', () => {
        attest(() =>
            tableItem<{ id: string }>()(
                { PK: ['id'] },
                // @ts-expect-error a record of attributes is no codec
                { codec: { id: string } },
            ),
        ).type.errors.snap(
            "Type '{ id: StringCodec; }' is not assignable to type '({ readonly id: StringCodec; } & ErrorMessage<\"[tableEntry] a record of attributes is no codec. Pass a codec that `item` builds, as item(object({ ... }))\">) | (Omit<...> & ... 1 more ... & Closed)'.Type '{ id: StringCodec; }' is not assignable to type '{ readonly id: StringCodec; } & ErrorMessage<\"[tableEntry] a record of attributes is no codec. Pass a codec that `item` builds, as item(object({ ... }))\">'.Property '[errorMessage]' is missing in type '{ id: StringCodec; }' but required in type 'ErrorMessage<\"[tableEntry] a record of attributes is no codec. Pass a codec that `item` builds, as item(object({ ... }))\">'.",
        )
    })

    it('refuses a key of a boolean attribute where the entry has no codec, because native stores no member for a boolean', () => {
        attest(() =>
            tableEntry<Housed | Kennelled>()({
                PK: ['petId'],
                // @ts-expect-error a boolean is none of S, N and B
                SK: 'adopted',
            }),
        ).type.errors.snap(
            "Type '\"adopted\"' is not assignable to type '\"adopted\" & ErrorMessage<\"[tableEntry] 'SK' is built from 'adopted', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B\">'.Type 'string' is not assignable to type 'ErrorMessage<\"[tableEntry] 'SK' is built from 'adopted', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B\">'.",
        )
    })
})

describe('a key element that two rules refuse', () => {
    it('names each rule in the head, and never reduces the two messages to `never`, because a head of `never` names no reason', () => {
        attest(() =>
            tableItem<{ id: string; meta: { note: string } | null }>()(
                {
                    PK: ['id'],
                    // @ts-expect-error the path can be absent, and the codec cannot address the path
                    SK: [{ at: ['meta', 'note'] }],
                },
                {
                    codec: itemOf(
                        object({
                            id: string,
                            meta: nullable(object({ note: string })),
                        }),
                    ),
                },
            ),
        ).type.errors.snap(
            'Type \'{ at: ["meta", "note"]; }\' is not assignable to type \'{ readonly at: readonly ["meta", "note"]; } & ErrorMessage<"\'meta.note\' can be absent: write a record with a default"> & ErrorMessage<"[tableEntry] \'meta.note\' is a component, and the codec cannot address that path. Address the attribute itself, or a path that the type enters. The codec has no field there, or the ty...\'.Property \'[errorMessage]\' is missing in type \'{ at: ["meta", "note"]; }\' but required in type \'ErrorMessage<"\'meta.note\' can be absent: write a record with a default">\'.',
        )
    })

    it('names the rule of the name only, for a name with a `.` that is a string attribute, because a string is stored as `S`', () => {
        attest(() =>
            tableEntry<{ petId: string; 'owner.name': string }>()({
                PK: ['petId'],
                // @ts-expect-error a `.` in a key name is a path separator
                GSI1PK: { at: ['owner', 'name'] },
            }),
        ).type.errors.snap(
            'Type \'{ at: ["owner", "name"]; }\' is not assignable to type \'{ readonly at: readonly ["owner", "name"]; } & ErrorMessage<"\'owner.name\' is no name or path of the entity">\'.Property \'[errorMessage]\' is missing in type \'{ at: ["owner", "name"]; }\' but required in type \'ErrorMessage<"\'owner.name\' is no name or path of the entity">\'.',
        )
    })
})

describe('the type refuses a part of a key spec that has the type any', () => {
    // `JSON.parse` returns `any`, as a spec built from untyped data does
    const untyped = () => JSON.parse('["n"]')

    it('refuses a whole key spec of type any', () => {
        attest(() =>
            // @ts-expect-error the type cannot check a part of type any
            tableEntry<{ a: 'x' | 'y'; id: string; n: string }>()({
                PK: ['id'],
                SK: untyped(),
            }),
        ).type.errors.snap(
            "Argument of type '{ PK: [\"id\"]; SK: any; }' is not assignable to parameter of type '{ readonly PK: [\"id\"]; readonly SK: any; } & ErrorMessage<\"the type cannot check a part of a key spec that has the type any: 'SK'. Give the part a literal type\">'.Property '[errorMessage]' is missing in type '{ PK: [\"id\"]; SK: any; }' but required in type 'ErrorMessage<\"the type cannot check a part of a key spec that has the type any: 'SK'. Give the part a literal type\">'.",
        )
    })

    it('refuses an element of type any', () => {
        attest(() =>
            // @ts-expect-error the type cannot check a part of type any
            tableEntry<{ a: 'x' | 'y'; id: string; n: string }>()({
                PK: ['id'],
                SK: ['n', untyped()[0]],
            }),
        ).type.errors.snap(
            'Argument of type \'{ PK: ["id"]; SK: ["n", any]; }\' is not assignable to parameter of type \'{ readonly PK: ["id"]; readonly SK: ["n", any]; } & ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK[1]\'. Give the part a literal type">\'.Property \'[errorMessage]\' is missing in type \'{ PK: ["id"]; SK: ["n", any]; }\' but required in type \'ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK[1]\'. Give the part a literal type">\'.',
        )
    })

    it('refuses an arm of type any', () => {
        attest(() =>
            // @ts-expect-error the type cannot check a part of type any
            tableEntry<{ a: 'x' | 'y'; id: string; n: string }>()({
                PK: ['id'],
                SK: { discriminator: 'a', spec: { y: ['n'], x: untyped() } },
            }),
        ).type.errors.snap(
            'Argument of type \'{ PK: ["id"]; SK: { discriminator: "a"; spec: { y: ["n"]; x: any; }; }; }\' is not assignable to parameter of type \'{ readonly PK: ["id"]; readonly SK: { readonly discriminator: "a"; readonly spec: { readonly y: ["n"]; readonly x: any; }; }; } & ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK.spec.x\'. Give the part a literal type">\'.Property \'[errorMessage]\' is missing in type \'{ PK: ["id"]; SK: { discriminator: "a"; spec: { y: ["n"]; x: any; }; }; }\' but required in type \'ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK.spec.x\'. Give the part a literal type">\'.',
        )
    })

    it('refuses a discriminator of type any', () => {
        attest(() =>
            // @ts-expect-error the type cannot check a part of type any
            tableEntry<{ a: 'x' | 'y'; id: string; n: string }>()({
                PK: ['id'],
                SK: {
                    discriminator: untyped()[0],
                    spec: { y: ['n'], x: ['n'] },
                },
            }),
        ).type.errors.snap(
            'Argument of type \'{ PK: ["id"]; SK: { discriminator: any; spec: { y: ["n"]; x: ["n"]; }; }; }\' is not assignable to parameter of type \'{ readonly PK: ["id"]; readonly SK: { readonly discriminator: any; readonly spec: { readonly y: ["n"]; readonly x: ["n"]; }; }; } & ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK.discriminator\'. Give the part a literal type">\'.Property \'[errorMessage]\' is missing in type \'{ PK: ["id"]; SK: { discriminator: any; spec: { y: ["n"]; x: ["n"]; }; }; }\' but required in type \'ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK.discriminator\'. Give the part a literal type">\'.',
        )
    })

    it('refuses a branch of type any', () => {
        attest(() =>
            // @ts-expect-error the type cannot check a part of type any
            tableEntry<{ a: 'x' | 'y'; id: string; n: string }>()({
                PK: ['id'],
                SK: {
                    discriminator: 'a',
                    cases: [
                        [['x'], untyped()],
                        [['y'], ['n']],
                    ],
                },
            }),
        ).type.errors.snap(
            'Argument of type \'{ PK: ["id"]; SK: { discriminator: "a"; cases: [[["x"], any], [["y"], ["n"]]]; }; }\' is not assignable to parameter of type \'{ readonly PK: ["id"]; readonly SK: { readonly discriminator: "a"; readonly cases: [[["x"], any], [["y"], ["n"]]]; }; } & ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK.cases[0]\'. Give the part a literal type">\'.Property \'[errorMessage]\' is missing in type \'{ PK: ["id"]; SK: { discriminator: "a"; cases: [[["x"], any], [["y"], ["n"]]]; }; }\' but required in type \'ErrorMessage<"the type cannot check a part of a key spec that has the type any: \'SK.cases[0]\'. Give the part a literal type">\'.',
        )
    })
})

describe('a match arm that the discriminator never holds', () => {
    type Boarder = {
        petId: string
        status: 'IN' | 'OUT'
        kennel: string
        owner: { id: string }
    }

    it('names the literal in the head of the error, for a schema with no path, because the head is the line that a user reads', () => {
        attest(() =>
            tableEntry<Boarder>()({
                PK: ['petId'],
                SK: {
                    discriminator: 'status',
                    // @ts-expect-error `status` never holds 'HELD'
                    spec: { IN: ['kennel'], OUT: ['petId'], HELD: null },
                },
            }),
        ).type.errors.snap(
            "Type '{ IN: [\"kennel\"]; OUT: [\"petId\"]; HELD: null; }' is not assignable to type '{ readonly IN: [\"kennel\"]; readonly OUT: [\"petId\"]; readonly HELD: null; } & {} & {} & ErrorMessage<\"'status' never holds 'HELD'\">'.Property '[errorMessage]' is missing in type '{ IN: [\"kennel\"]; OUT: [\"petId\"]; HELD: null; }' but required in type 'ErrorMessage<\"'status' never holds 'HELD'\">'.",
        )
    })

    it('names the literal in the head of the error, for a schema with a path, because the head is the line that a user reads', () => {
        attest(() =>
            tableEntry<Boarder>()({
                PK: ['petId'],
                SK: {
                    discriminator: 'status',
                    // @ts-expect-error `status` never holds 'HELD'
                    spec: {
                        IN: [{ at: ['owner', 'id'] }],
                        OUT: ['petId'],
                        HELD: null,
                    },
                },
            }),
        ).type.errors.snap(
            'Type \'{ IN: [{ at: ["owner", "id"]; }]; OUT: ["petId"]; HELD: null; }\' is not assignable to type \'{ readonly IN: [{ readonly at: readonly ["owner", "id"]; }]; readonly OUT: ["petId"]; readonly HELD: null; } & { IN: [{ readonly at: readonly ["owner", "id"]; }]; OUT: ["petId"]; } & {} & ErrorMessage<"\'status\' never holds \'HELD\'">\'.Property \'[errorMessage]\' is missing in type \'{ IN: [{ at: ["owner", "id"]; }]; OUT: ["petId"]; HELD: null; }\' but required in type \'ErrorMessage<"\'status\' never holds \'HELD\'">\'.',
        )
    })
})
