/**
 * **The key updates of the pool, against the model of a key update.**
 *
 * `keyUpdates` of `src/Rotorise.ts` runs on the keys of a PetStore schema and on a change. A row
 * holds the keys as trees, the components that `keyComponents` read at the item that the update
 * reads, the values that the codec decides, the change, and what `keyUpdates` gave: a refusal of
 * one of three kinds, or a patch where each written key is the attribute at a member with a text, and
 * a removed key has no value. The member of a key comes from the declaration of the schema, and the
 * member of a written attribute comes from what the host wrote, so the comparator holds the host to
 * the member that `encode` writes. The gate checks each row in the kernel against `update` and
 * `Tree.foot`.
 *
 * The host spec of each key comes from the tree of the row, so the host and the row cannot read two
 * specs. The rows draw a change into a `null` arm, a change out of it, a nested match, a change
 * that lacks the discriminator, and a refusal of each kind.
 *
 * A slice row runs `keyUpdates` of a slice of a tagged codec, and the gate checks the row against
 * `updateSlice`. The slice rows draw an update that the variants agree on, a disagreement, a refusal
 * that every variant gives, and a write of the tag inside and outside the slice.
 */
import { writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { describe, expect, it } from 'vitest'
import {
    CodecError,
    keyComponents,
    tableEntry,
    tableItem,
} from '../../Rotorise'
import { discriminatedUnion, item, number, object, string } from '../codec'
import {
    leanUpdateModule,
    type SchemaKey,
    type SliceUpdateRow,
    type UpdateKey,
    type UpdateOutcome,
    type UpdateRow,
    type UpdateTree,
} from './lean'

type Pairs = readonly (readonly [string, string])[]
/** A path of two names or more, as the library reads it. A bare string is one name, a `.` included. */
type PathTuple = readonly [string, string, ...string[]]
type Name = string | PathTuple
const pathOfName = (name: Name): readonly string[] =>
    typeof name === 'string' ? [name] : name
/** The value of a change at a name: a string, a number, `null` where the change removes the attribute, or an object. */
type Value = string | number | null | { readonly [key: string]: Value }
/** A change: a value at each written path. The model reads a name of a change as a path, as `PathName` states. */
type Changes = readonly (readonly [Name, Value])[]

/**
 * The entries of a change, as the model reads them: a string at its path, and a removal. An object
 * replaces the attribute, so it is `null` at its path, and each name of the object is an entry
 * below it.
 */
const flatten = (
    name: readonly string[],
    value: Value,
): (readonly [readonly string[], string | null])[] =>
    value === null || typeof value === 'string'
        ? [[name, value]]
        : typeof value === 'number'
          ? [[name, String(value)]]
          : [
                [name, null],
                ...Object.entries(value).flatMap(([key, below]) =>
                    flatten([...name, key], below),
                ),
            ]

/**
 * The change as the object that `keyUpdates` reads: a removal is an own property `undefined`, and a
 * dotted name of the model is the path of the nested object. A change is a tree, so the host states
 * no change where a written path is a prefix of another written path.
 */
const changeObject = (changed: Changes): Record<string, unknown> => {
    const root: Record<string, unknown> = {}
    for (const [name, value] of changed) {
        const path = [...pathOfName(name)]
        const last = path.pop() ?? ''
        let at = root
        for (const step of path) {
            const below = at[step] ?? (at[step] = {})
            if (typeof below !== 'object' || below === null)
                throw new Error(`the change writes below '${step}' and at it`)
            at = below as Record<string, unknown>
        }
        if (Object.hasOwn(at, last))
            throw new Error(
                `the change writes '${pathOfName(name).join('/')}' two times or above itself`,
            )
        at[last] = value ?? undefined
    }
    return root
}

/** A leaf of plain components. */
const parts = (...names: Name[]): UpdateTree => ({
    kind: 'arm',
    arm: { kind: 'components', names: names.map(pathOfName) },
})
const nothing: UpdateTree = { kind: 'arm', arm: { kind: 'null' } }
const attr = (name: Name): UpdateTree => ({
    kind: 'arm',
    arm: { kind: 'attr', name: pathOfName(name) },
})
const match = (
    discriminator: Name,
    ...arms: (readonly [string, UpdateTree])[]
): UpdateTree => ({
    kind: 'match',
    discriminator: pathOfName(discriminator),
    arms,
})

/** The name in the form that the library reads: one name is a string, and a path is a tuple. */
const nameOf = (path: readonly string[]): unknown =>
    path.length === 1 ? path[0] : path

/** The spec that the host reads for a tree. */
const specOf = (tree: UpdateTree): unknown => {
    if (tree.kind === 'match') {
        return {
            discriminator: nameOf(tree.discriminator),
            spec: Object.fromEntries(
                tree.arms.map(([literal, arm]) => [literal, specOf(arm)]),
            ),
        }
    }
    switch (tree.arm.kind) {
        case 'components':
            return tree.arm.names.map((name) =>
                name.length === 1 ? name[0] : { at: name },
            )
        case 'null':
            return null
        case 'attr':
            return tree.arm.name.length === 1
                ? tree.arm.name[0]
                : { at: tree.arm.name }
        case 'missing':
            throw new Error('the host has no spec for the arm that it lacks')
    }
}

type KeyDefinition = {
    readonly name: string
    readonly tree: UpdateTree
    readonly ofTable?: boolean
    /** The member of the key is a number: the key reads one number attribute. */
    readonly numeric?: boolean
}

type Schema = {
    readonly name: string
    readonly keys: readonly KeyDefinition[]
    readonly decided: Pairs
    /** The entry has no codec, so a name with a `.` is a path into an object. */
    readonly plain?: boolean
}

type Host = {
    readonly keyUpdates: (changed: object) =>
        | {
              set: Record<string, { S: string } | { N: string }>
              remove: readonly string[]
          }
        | CodecError
}

/** The first name of each attribute that a key of the schema reads, and each decided name. */
const namesOf = (schema: Schema): Set<string> => {
    const names = new Set<string>(schema.decided.map(([name]) => name))
    const visit = (tree: UpdateTree): void => {
        if (tree.kind === 'match') {
            names.add(tree.discriminator[0] ?? '')
            for (const [, arm] of tree.arms) visit(arm)
        } else if (tree.arm.kind === 'components') {
            for (const name of tree.arm.names) names.add(name[0] ?? '')
        } else if (tree.arm.kind === 'attr') {
            names.add(tree.arm.name[0] ?? '')
        }
    }
    for (const key of schema.keys) visit(key.tree)
    return names
}

/** The table entry of `src/` for the keys of a schema, with the constants that the codec decides. */
const entryOf = (schema: Schema): Host => {
    // a schema with a codec is a table item, and the key layer of the two tables is one
    const make = (schema.plain ? tableEntry : tableItem)<
        Record<string, unknown>
    >() as unknown as (keys: unknown, options: unknown) => Host
    const names = namesOf(schema)
    const decided = new Map(schema.decided)
    const numbers = new Set(
        schema.keys.flatMap((key) =>
            key.numeric &&
            key.tree.kind === 'arm' &&
            key.tree.arm.kind === 'attr'
                ? [key.tree.arm.name[0] ?? '']
                : [],
        ),
    )
    const codec = Object.fromEntries(
        [...names].map((name) => {
            const constant = decided.get(name)
            return [
                name,
                numbers.has(name)
                    ? number
                    : constant === undefined
                      ? string
                      : string(constant),
            ]
        }),
    )
    const keys = Object.fromEntries(
        schema.keys.map((key) => [key.name, specOf(key.tree)]),
    )
    // the first key of the table is the partition key, and the second is the sort key
    const [partition, sort] = schema.keys
        .filter((key) => key.ofTable)
        .map((key) => key.name)
    return make(keys, {
        ...(schema.plain ? {} : { codec: item(object(codec)) }),
        ...(partition === undefined ? {} : { key: { partition, sort } }),
    })
}

/**
 * The member and the text that the host wrote at a key. An attribute that is not exactly one of
 * `{ S }` and `{ N }` fails with the name of the key, and so does a key of the SET part with no
 * attribute. No default hides a member that the model does not state.
 */
const writtenAt = (
    name: string,
    attribute: { S: string } | { N: string } | undefined,
): readonly [boolean, string] => {
    const members = attribute === undefined ? [] : Object.keys(attribute)
    if (attribute !== undefined && members.length === 1) {
        if ('S' in attribute) return [false, attribute.S]
        if ('N' in attribute) return [true, attribute.N]
    }
    throw new Error(
        `${name} is written as [${members.join(', ')}], not as S or N`,
    )
}

/** What `keyUpdates` gave, with the keys of the patch in the order of the schema. */
const hostOutcome = (
    host: Host,
    schema: Schema,
    changed: Changes,
): UpdateOutcome => {
    const patch = host.keyUpdates(changeObject(changed))
    // a refusal is a value, and the kind of the value is the kind of the refusal
    if (patch instanceof CodecError) {
        const { kind } = patch
        return {
            kind: kind === 'decided' || kind === 'rewrite' ? kind : 'unbuilt',
        }
    }
    const { set, remove } = patch
    const entries: (readonly [string, readonly [boolean, string] | null])[] = []
    for (const { name } of schema.keys) {
        const inSet = Object.hasOwn(set, name)
        const inRemove = remove.includes(name)
        expect(inSet && inRemove, `${name} is in both parts`).toBe(false)
        if (inSet) entries.push([name, writtenAt(name, set[name])])
        if (inRemove) entries.push([name, null])
    }
    return { kind: 'patch', entries }
}

/** The components that `keyComponents` read at the item that the update reads. */
const footprintOf = (
    key: KeyDefinition,
    decided: Pairs,
    changed: Changes,
): readonly (readonly string[])[] =>
    keyComponents(specOf(key.tree), {
        ...Object.fromEntries(decided),
        ...changeObject(changed),
    })

const rowOf = (
    name: string,
    schema: Schema,
    changed: Changes,
    separator = '#',
): UpdateRow => {
    const keys: UpdateKey[] = schema.keys.map((key) => ({
        name: key.name,
        numeric: key.numeric ?? false,
        tree: key.tree,
        ofTable: key.ofTable ?? false,
        footprint: footprintOf(key, schema.decided, changed),
    }))
    return {
        name,
        keys,
        decided: schema.decided.map(
            ([name, value]) => [[name], value] as const,
        ),
        changed: changed.flatMap(([key, value]) =>
            flatten(pathOfName(key), value),
        ),
        separator,
        outcome: hostOutcome(entryOf(schema), schema, changed),
    }
}

/** A pet is adopted, or is available at a shelter, and an available pet is a cat or a dog. */
const pets: Schema = {
    name: 'pets',
    decided: [],
    keys: [
        { name: 'PK', tree: parts('petId'), ofTable: true },
        {
            name: 'GSI1PK',
            tree: match(
                'status',
                ['ADOPTED', nothing],
                ['AVAILABLE', parts('shelter')],
            ),
        },
        {
            name: 'GSI2PK',
            tree: match(
                'status',
                ['ADOPTED', parts('owner')],
                [
                    'AVAILABLE',
                    match(
                        'species',
                        ['CAT', parts('shelter')],
                        ['DOG', nothing],
                    ),
                ],
            ),
        },
        { name: 'GSI4PK', tree: attr('nickname') },
    ],
}

/** A pet and its owner: a key reads a path into the object of the owner, and the entry has no codec. */
const owners: Schema = {
    name: 'owners',
    decided: [],
    plain: true,
    keys: [
        { name: 'PK', tree: parts('petId'), ofTable: true },
        { name: 'GSI1PK', tree: parts(['owner', 'name']) },
    ],
}

/** A pet whose attribute is named `owner.name`: the name holds a `.`, and the key reads no path. */
const dotted: Schema = {
    name: 'dotted',
    decided: [],
    plain: true,
    keys: [
        { name: 'PK', tree: parts('petId'), ofTable: true },
        { name: 'GSI1PK', tree: parts('owner.name') },
    ],
}

/** A key that reads the whole attribute of the owner. */
const wholes: Schema = {
    name: 'wholes',
    decided: [],
    plain: true,
    keys: [
        { name: 'PK', tree: parts('petId'), ofTable: true },
        { name: 'GSI1PK', tree: parts('owner') },
    ],
}

/** A shipment of a pet: the codec decides the tag. */
const shipments: Schema = {
    name: 'shipments',
    decided: [['TAG', 'PET']],
    keys: [
        { name: 'SK', tree: parts('TAG', 'shipmentId'), ofTable: true },
        { name: 'GSI1PK', tree: parts('TAG', 'status') },
        { name: 'GSI2PK', tree: parts('provider') },
    ],
}

/** A pet with an age: the sort key of the age is one number attribute, so its member is a number. */
const aged: Schema = {
    name: 'aged',
    decided: [],
    keys: [
        { name: 'PK', tree: parts('petId'), ofTable: true },
        { name: 'GSI1PK', tree: parts('shelter') },
        { name: 'GSI1SK', tree: attr('age'), numeric: true },
    ],
}

const cases: readonly [string, Schema, Changes][] = [
    [
        'into_a_null_arm',
        pets,
        [
            ['status', 'ADOPTED'],
            ['owner', 'ann'],
        ],
    ],
    [
        'out_of_a_null_arm',
        pets,
        [
            ['status', 'AVAILABLE'],
            ['species', 'CAT'],
            ['shelter', 's1'],
        ],
    ],
    [
        'into_a_nested_null_arm',
        pets,
        [
            ['status', 'AVAILABLE'],
            ['species', 'DOG'],
            ['shelter', 's1'],
        ],
    ],
    ['lacks_the_discriminator', pets, [['shelter', 's1']]],
    [
        'lacks_the_inner_discriminator',
        pets,
        [
            ['status', 'AVAILABLE'],
            ['shelter', 's1'],
        ],
    ],
    [
        'names_no_arm',
        pets,
        [
            ['status', 'LOST'],
            ['species', 'CAT'],
            ['shelter', 's1'],
        ],
    ],
    ['moves_the_item', pets, [['petId', 'p2']]],
    ['writes_an_attribute_key', pets, [['nickname', 'rex']]],
    ['writes_no_key_attribute', pets, []],
    ['rebuilds_a_decided_component', shipments, [['status', 'SETTLED']]],
    [
        'writes_the_decided_value',
        shipments,
        [
            ['status', 'SETTLED'],
            ['TAG', 'PET'],
        ],
    ],
    [
        'writes_another_decided_value',
        shipments,
        [
            ['status', 'SETTLED'],
            ['TAG', 'FISH'],
        ],
    ],
    ['rebuilds_one_key', shipments, [['provider', 'p1']]],
    ['holds_the_separator', shipments, [['status', 'A#B']]],
    ['writes_an_empty_component', shipments, [['status', '']]],
    ['writes_a_path_of_two_names', owners, [[['owner', 'name'], 'ann']]],
    ['writes_a_name_with_a_dot', dotted, [['owner.name', 'ann']]],
    ['moves_the_item_by_a_component', shipments, [['shipmentId', 's2']]],
    ['removes_an_attribute_key', pets, [['nickname', null]]],
    ['removes_a_component_of_a_leaf', shipments, [['provider', null]]],
    ['removes_a_discriminator', pets, [['status', null]]],
    [
        'removes_a_component_of_a_match_arm',
        pets,
        [
            ['status', 'AVAILABLE'],
            ['shelter', null],
            ['species', 'CAT'],
        ],
    ],
    ['removes_a_decided_name', shipments, [['TAG', null]]],
    ['writes_a_parent_of_a_component', owners, [['owner', { name: 'ann' }]]],
    ['writes_an_empty_parent', owners, [['owner', {}]]],
    ['removes_a_parent', owners, [['owner', null]]],
    ['writes_a_child_of_a_component', wholes, [[['owner', 'name'], 'ann']]],
    ['writes_a_child_of_a_path', owners, [[['owner', 'name', 'first'], 'ann']]],
    ['writes_a_number', aged, [['age', 3]]],
    ['writes_a_fraction', aged, [['age', 1.5]]],
    ['removes_a_number', aged, [['age', null]]],
    ['writes_a_key_beside_a_number', aged, [['shelter', 's1']]],
]

const rows: readonly UpdateRow[] = cases.map(([name, schema, changed]) =>
    rowOf(`${schema.name}_${name}`, schema, changed),
)

/** A schema of a tagged codec: the tag, the literal of each variant, and the keys. */
type Tagged = Schema & {
    readonly tag: string
    readonly literals: readonly [string, ...string[]]
}

/**
 * The slice of the literals of the table item of `src/` for a tagged schema. Each variant holds
 * the tag at its literal, the decided values, and a string at each other name.
 */
const sliceOf = (schema: Tagged, literals: readonly string[]): Host => {
    const decided = new Map(schema.decided)
    const variant = (literal: string) =>
        object(
            Object.fromEntries(
                [...namesOf(schema)].map((name) => {
                    const constant =
                        name === schema.tag ? literal : decided.get(name)
                    return [
                        name,
                        constant === undefined ? string : string(constant),
                    ]
                }),
            ),
        )
    const [first, ...rest] = schema.literals
    const codec = item(
        discriminatedUnion(schema.tag, [
            variant(first),
            ...rest.map(variant),
        ] as never),
    )
    const [partition, sort] = schema.keys
        .filter((key) => key.ofTable)
        .map((key) => key.name)
    const table = tableItem<Record<string, unknown>>()(
        Object.fromEntries(
            schema.keys.map((key) => [key.name, specOf(key.tree)]),
        ) as never,
        {
            codec,
            ...(partition === undefined ? {} : { key: { partition, sort } }),
        } as never,
    ) as unknown as {
        readonly slice: (pattern: unknown) => Host
    }
    return table.slice(
        object({ [schema.tag]: string(...(literals as [string])) }),
    )
}

const sliceRowOf = (
    name: string,
    schema: Tagged,
    literals: readonly string[],
    changed: Changes,
): SliceUpdateRow => {
    const host = sliceOf(schema, literals)
    const patch = host.keyUpdates(changeObject(changed))
    return {
        name,
        keys: schema.keys.map(
            (key): SchemaKey => ({
                name: key.name,
                numeric: key.numeric ?? false,
                tree: key.tree,
                ofTable: key.ofTable ?? false,
            }),
        ),
        decided: schema.decided.map(
            ([name, value]) => [[name], value] as const,
        ),
        tag: [schema.tag],
        literals,
        changed: changed.flatMap(([key, value]) =>
            flatten(pathOfName(key), value),
        ),
        separator: '#',
        // the kind `slice` is the disagreement of two variants, and the model gives no verdict there
        outcome:
            patch instanceof CodecError && patch.kind === 'slice'
                ? null
                : hostOutcome({ keyUpdates: () => patch }, schema, changed),
    }
}

/**
 * A pet of a kind: a dog has an owner, and a cat or a fish has lives. Every variant decides the
 * constant `TAG`. A dog has no shelter key, and the status of a pet selects the key of its place.
 */
const kinds: Tagged = {
    name: 'kinds',
    tag: 'kind',
    literals: ['DOG', 'CAT', 'FISH'],
    decided: [['TAG', 'PET']],
    keys: [
        { name: 'PK', tree: parts('petId'), ofTable: true },
        {
            name: 'GSI1PK',
            tree: match(
                'kind',
                ['DOG', parts('ownerId')],
                ['CAT', parts('lives')],
                ['FISH', parts('lives')],
            ),
        },
        { name: 'GSI2PK', tree: parts('TAG', 'shelter') },
        {
            name: 'GSI3PK',
            tree: match(
                'status',
                ['ADOPTED', parts('ownerId')],
                ['AVAILABLE', parts('shelter')],
            ),
        },
        {
            name: 'GSI4PK',
            tree: match(
                'kind',
                ['DOG', nothing],
                ['CAT', parts('shelter')],
                ['FISH', parts('shelter')],
            ),
        },
    ],
}

const sliceCases: readonly [string, readonly string[], Changes][] = [
    ['agrees', ['CAT', 'FISH'], [['lives', '3']]],
    ['disagrees_at_an_arm', ['DOG', 'CAT'], [['lives', '3']]],
    [
        'disagrees_at_a_null_arm',
        ['DOG', 'CAT'],
        [
            ['status', 'AVAILABLE'],
            ['shelter', 's1'],
        ],
    ],
    ['refuses_alike', ['CAT', 'FISH'], [['shelter', 's1']]],
    ['refuses_a_removal_alike', ['CAT', 'FISH'], [['lives', null]]],
    ['writes_the_tag_outside', ['CAT', 'FISH'], [['kind', 'DOG']]],
    ['writes_the_tag_inside', ['CAT', 'FISH'], [['kind', 'CAT']]],
    ['removes_the_tag', ['CAT', 'FISH'], [['kind', null]]],
    ['writes_another_decided_value', ['CAT', 'FISH'], [['TAG', 'FISH']]],
    [
        'holds_one_variant',
        ['DOG'],
        [
            ['status', 'ADOPTED'],
            ['ownerId', 'ann'],
        ],
    ],
    ['agrees_on_every_variant', ['DOG', 'CAT', 'FISH'], [['petId', 'p2']]],
]

const slices: readonly SliceUpdateRow[] = sliceCases.map(
    ([name, literals, changed]) =>
        sliceRowOf(`${kinds.name}_${name}`, kinds, literals, changed),
)

const sliceRow = (name: string): SliceUpdateRow => {
    const found = slices.find((candidate) => candidate.name === name)
    if (found === undefined) throw new Error(`no slice row ${name}`)
    return found
}

const row = (name: string): UpdateRow => {
    const found = rows.find((candidate) => candidate.name === name)
    if (found === undefined) throw new Error(`no row ${name}`)
    return found
}

describe('the key updates of the pool', () => {
    it('removes the key of a null arm, and sets the key of the other arm', () => {
        expect(row('pets_into_a_null_arm').outcome).toEqual({
            kind: 'patch',
            entries: [
                ['GSI1PK', null],
                ['GSI2PK', [false, 'OWNER#ann']],
            ],
        })
    })

    it('sets the key out of a null arm', () => {
        expect(row('pets_out_of_a_null_arm').outcome).toEqual({
            kind: 'patch',
            entries: [
                ['GSI1PK', [false, 'SHELTER#s1']],
                ['GSI2PK', [false, 'SHELTER#s1']],
            ],
        })
    })

    it('removes the key of a null arm of a nested match', () => {
        expect(row('pets_into_a_nested_null_arm').outcome).toEqual({
            kind: 'patch',
            entries: [
                ['GSI1PK', [false, 'SHELTER#s1']],
                ['GSI2PK', null],
            ],
        })
    })

    it('refuses where the change lacks a discriminator that a touched key reads', () => {
        expect(row('pets_lacks_the_discriminator').outcome).toEqual({
            kind: 'rewrite',
        })
        expect(row('pets_lacks_the_inner_discriminator').outcome).toEqual({
            kind: 'rewrite',
        })
    })

    it('removes the key of an attribute that the change removes', () => {
        expect(row('pets_removes_an_attribute_key').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI4PK', null]],
        })
    })

    it('refuses to build the key of a component that the change removes', () => {
        expect(row('shipments_removes_a_component_of_a_leaf').outcome).toEqual({
            kind: 'unbuilt',
        })
        expect(row('pets_removes_a_component_of_a_match_arm').outcome).toEqual({
            kind: 'unbuilt',
        })
    })

    it('refuses as a rewrite where the change removes a discriminator, because the key then reads every arm', () => {
        expect(row('pets_removes_a_discriminator').outcome).toEqual({
            kind: 'rewrite',
        })
    })

    it('rebuilds the key of a component below a written object, and reads its value from the object', () => {
        expect(row('owners_writes_a_parent_of_a_component').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1PK', [false, 'NAME#ann']]],
        })
    })

    it('gives no component for the empty text, and refuses the key as for an absent value', () => {
        expect(row('shipments_writes_an_empty_component').outcome).toEqual({
            kind: 'unbuilt',
        })
    })

    it('prints the last name of a path, and reads a written path as that path', () => {
        expect(row('owners_writes_a_path_of_two_names').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1PK', [false, 'NAME#ann']]],
        })
        expect(row('owners_writes_a_parent_of_a_component').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1PK', [false, 'NAME#ann']]],
        })
    })

    it('prints a name with a dot as one name, and builds its key from the attribute of that name', () => {
        expect(row('dotted_writes_a_name_with_a_dot').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1PK', [false, 'OWNER.NAME#ann']]],
        })
    })

    it('refuses to build the key of a component that a written parent leaves out, or removes', () => {
        expect(row('owners_writes_an_empty_parent').outcome).toEqual({
            kind: 'unbuilt',
        })
        expect(row('owners_removes_a_parent').outcome).toEqual({
            kind: 'unbuilt',
        })
    })

    it('refuses to build the key of a component above a written path', () => {
        expect(row('wholes_writes_a_child_of_a_component').outcome).toEqual({
            kind: 'unbuilt',
        })
        expect(row('owners_writes_a_child_of_a_path').outcome).toEqual({
            kind: 'unbuilt',
        })
    })

    it('refuses the removal of a name that the codec decides', () => {
        expect(row('shipments_removes_a_decided_name').outcome).toEqual({
            kind: 'decided',
        })
    })

    it('writes the member of a number key as N, the member that encode writes', () => {
        expect(row('aged_writes_a_number').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1SK', [true, '3']]],
        })
        expect(row('aged_writes_a_fraction').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1SK', [true, '1.5']]],
        })
    })

    it('removes the key of a number that the change removes, and leaves the number key alone beside it', () => {
        expect(row('aged_removes_a_number').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1SK', null]],
        })
        expect(row('aged_writes_a_key_beside_a_number').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1PK', [false, 'SHELTER#s1']]],
        })
    })

    it('draws a refusal of each kind', () => {
        const kinds = new Set(rows.map((candidate) => candidate.outcome.kind))
        expect(kinds).toEqual(
            new Set(['decided', 'rewrite', 'unbuilt', 'patch']),
        )
    })

    it('reads every arm of a match where the item lacks the discriminator', () => {
        const lacking = row('pets_lacks_the_discriminator').keys.find(
            (key) => key.name === 'GSI2PK',
        )
        expect([...(lacking?.footprint ?? [])].sort()).toEqual([
            ['owner'],
            ['shelter'],
            ['species'],
            ['status'],
        ])
    })

    it('gives the update of a slice where its variants agree, and no verdict where two disagree', () => {
        expect(sliceRow('kinds_agrees').outcome).toEqual({
            kind: 'patch',
            entries: [['GSI1PK', [false, 'LIVES#3']]],
        })
        expect(sliceRow('kinds_disagrees_at_an_arm').outcome).toBeNull()
        expect(sliceRow('kinds_disagrees_at_a_null_arm').outcome).toBeNull()
        expect(sliceRow('kinds_holds_one_variant').outcome).toEqual({
            kind: 'patch',
            entries: [
                ['GSI1PK', [false, 'OWNERID#ann']],
                ['GSI3PK', [false, 'OWNERID#ann']],
            ],
        })
    })

    it('gives the refusal of a slice where every variant refuses alike', () => {
        expect(sliceRow('kinds_refuses_alike').outcome).toEqual({
            kind: 'rewrite',
        })
        expect(sliceRow('kinds_refuses_a_removal_alike').outcome).toEqual({
            kind: 'unbuilt',
        })
        expect(sliceRow('kinds_writes_another_decided_value').outcome).toEqual({
            kind: 'decided',
        })
    })

    it('refuses a write of the tag outside the slice as decided, and a write inside as a disagreement', () => {
        expect(sliceRow('kinds_writes_the_tag_outside').outcome).toEqual({
            kind: 'decided',
        })
        expect(sliceRow('kinds_removes_the_tag').outcome).toEqual({
            kind: 'decided',
        })
        expect(sliceRow('kinds_writes_the_tag_inside').outcome).toBeNull()
    })

    it('emits the update rows for the gate', () => {
        const text = leanUpdateModule(rows, slices)
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(join(process.cwd(), 'formal', '.updates.lean'), text)
        }
        expect(text).toContain(
            'theorem updateRows_check : failingUpdates updateRows = []',
        )
        expect(text).toContain(
            'theorem sliceRows_check : failingSlices sliceRows = []',
        )
        // a disagreement is no verdict of `updateSlice`, and a verdict of the slice is a verdict of the model
        const verdict = (name: string) =>
            new RegExp(`"${name}",[\\s\\S]*?host := (\\S+)`).exec(text)?.[1]
        expect(verdict('kinds_disagrees_at_an_arm')).toBe('none')
        expect(verdict('kinds_refuses_alike')).toBe('some')
        expect(text.trimEnd().endsWith('#assert_axioms_module')).toBe(true)
    })
})
