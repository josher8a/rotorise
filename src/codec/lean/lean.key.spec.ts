/**
 * **The key rows of the pool, against the model of a derived key.**
 *
 * The key builder of `src/Rotorise.ts` runs on each key spec of the pool, each item of the spec,
 * and each option. A row holds what the builder read and what the builder gave, and the gate checks
 * each row in the kernel against `DerivedKey.build` and `DerivedKey.join`. The pool holds the shapes
 * that the builder reads: a plain component, a transform that gives a tag and a value, a tagless
 * transform, a transform with a default, a discriminated spec, a `null` arm, and an arm that names
 * one attribute, and a match that nests inside an arm. An item can lack the discriminator or hold a literal that names no arm. A value
 * that holds the separator is a row where the segment list is not usable as a key.
 *
 * The parts of a row come from {@link partsOf}, a second reading of the spec. The test joins the
 * parts as the model does, and compares the result with the key of the builder, so a wrong reading
 * fails here before the gate.
 */
import { writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { describe, expect, it } from 'vitest'
import { tableEntry, tableItem } from '../../Rotorise'
import type { AttributeMap, AttributeValue } from '../attribute'
import {
    CodecError,
    decimal,
    item as itemCodecOf,
    number,
    object,
    optional,
    string,
} from '../codec'
import {
    type AttrText,
    type ConditionOutcome,
    type ConditionRow,
    type ItemKey,
    type ItemOutcome,
    type ItemRow,
    type KeyArm,
    type KeyOutcome,
    type KeyPart,
    type KeyRow,
    type KeyTree,
    leanKeyModule,
    plainLabel,
} from './lean'

type Transform = (value: unknown) => unknown
/** A path of two names or more, as the library reads it. A bare string is one name, a `.` included. */
type PathTuple = readonly [string, string, ...string[]]
type Names = string | PathTuple
type Component =
    | string
    | {
          readonly at: Names
          readonly tag?: string | false
          readonly value?: Transform
          readonly default?: unknown
      }
type Discriminated =
    | {
          readonly discriminator: Names
          readonly spec: Readonly<Record<string, Arm>>
      }
    | {
          readonly discriminator: Names
          readonly cases: readonly (readonly [readonly string[], Arm])[]
      }
/** An arm that reads one attribute is a name, or a record with the path of the attribute. */
type Arm =
    | readonly Component[]
    | string
    | { readonly at: PathTuple }
    | null
    | Discriminated
type Spec = readonly Component[] | Discriminated
type Item = Readonly<Record<string, unknown>>
type Config = {
    readonly depth?: number
    readonly allowPartial?: boolean
    readonly enforceBoundary?: boolean
}

/** A component that prints the result of a function, with a constant tag or with none. */
const shaped =
    (tag: string | false, value: Transform) =>
    (at: Names, fallback?: unknown): Component => ({
        at,
        tag,
        value,
        ...(fallback === undefined ? {} : { default: fallback }),
    })
const tagless = shaped(false, (x) => x)
const tagged = shaped('T', (x) => x)
const untagged = shaped(false, (x) => x)
const nulled = shaped(false, () => null)
const bracket = (at: Names, fallback?: unknown): Component => ({
    at,
    value: (x) => `<${String(x)}>`,
    ...(fallback === undefined ? {} : { default: fallback }),
})
const doubled = shaped('N', (x) => Number(x) * 2)

/** The names of a path: a string is one name. */
const pathOfNames = (at: Names): readonly string[] =>
    typeof at === 'string' ? [at] : at

/** The table entry of `src/` for a schema with one key. */
const entryOf = (spec: Spec, separator: string) => {
    const make = tableEntry<Record<string, unknown>>() as unknown as (
        schema: unknown,
        options: { readonly separator: string },
    ) => {
        readonly key: (name: string, item: object, config?: object) => unknown
        readonly toEntry: (item: object) => Record<string, unknown> | CodecError
        readonly fromEntry: (entry: object) => unknown
    }
    return make({ K: spec }, { separator })
}

/** The builder of `src/`, reached through the table entry. */
const builderOf = (spec: Spec, separator: string) =>
    entryOf(spec, separator).key

/** What the builder gave: a key, no key, or the refusal of a key as a value. */
const hostOutcome = (
    run: ReturnType<typeof builderOf>,
    item: Item,
    config: Config,
): KeyOutcome => {
    const key = run('K', item, config)
    if (key instanceof CodecError)
        return { kind: key.kind === 'separator' ? 'separator' : 'refused' }
    if (key === undefined || key === null) return { kind: 'nothing' }
    if (typeof key !== 'string') throw new Error('the builder gave a non-key')
    return { kind: 'key', key }
}

/** The string that `Array.prototype.join` writes for a value. */
const segment = (value: unknown): string =>
    value === undefined || value === null ? '' : String(value)

const segmentsOf = (part: KeyPart & object): string[] =>
    part.kind === 'named'
        ? [part.name, part.value]
        : part.tag === undefined
          ? [part.value]
          : [part.tag, part.value]

/** The value at a path of names, through own properties of objects, or `undefined`. */
const readAt = (item: unknown, path: readonly string[]): unknown => {
    let current: unknown = item
    for (const name of path) {
        if (
            typeof current !== 'object' ||
            current === null ||
            !Object.hasOwn(current, name)
        )
            return undefined
        current = (current as Record<string, unknown>)[name]
    }
    return current
}

/** A copy of an item with a value at a path, or without the name at the path where the value is `DROP`. */
const DROP = Symbol('drop')
const writeAt = (item: Item, path: readonly string[], value: unknown): Item => {
    const [head = '', ...rest] = path
    const { [head]: below, ...others } = item
    if (rest.length === 0)
        return value === DROP ? others : { ...others, [head]: value }
    const inner = typeof below === 'object' && below !== null ? below : {}
    return { ...others, [head]: writeAt(inner as Item, rest, value) }
}

/**
 * The tag of each component of a spec: the constant of a record, the name where the record has no
 * tag, and `undefined` where the tag is `false`. The tag is data of the schema, so it does not
 * depend on the item.
 */
const tagsOf = (components: readonly Component[]): (string | undefined)[] =>
    components.map((component) => {
        const record =
            typeof component === 'string' ? { at: component } : component
        const tag = 'tag' in record ? record.tag : undefined
        return tag === false
            ? undefined
            : (tag ?? plainLabel(pathOfNames(record.at)))
    })

/**
 * The parts of a spec for an item, as a second reading of the spec: the components cut to the
 * depth, each one read. A default stands for an undefined value only. A component is absent where
 * its value is undefined, and, with no transform, where its value is null or empty. The model
 * reads the parts in this order: `printed` stops at the first absent part, and `Good` tests the
 * segments of the parts that it keeps.
 */
const partsOf = (
    components: readonly Component[],
    item: Item,
    depth: number | undefined,
): KeyPart[] => {
    const parts: KeyPart[] = []
    for (const component of depth === undefined
        ? components
        : components.slice(0, depth)) {
        const record =
            typeof component === 'string' ? { at: component } : component
        const name = pathOfNames(record.at)
        const tag = 'tag' in record ? record.tag : undefined
        const transform = 'value' in record ? record.value : undefined
        const fallback = 'default' in record ? record.default : undefined
        const printed = plainLabel(name)
        const read = readAt(item, name)
        const value = read === undefined ? fallback : read
        const shapedPart = (text: unknown): KeyPart =>
            tag === undefined
                ? { kind: 'named', name: printed, value: segment(text) }
                : {
                      kind: 'shaped',
                      tag: tag === false ? undefined : tag,
                      value: segment(text),
                  }
        let part: KeyPart
        if (transform !== undefined && value !== undefined) {
            part = shapedPart(transform(value))
        } else if (
            transform === undefined &&
            value !== undefined &&
            value !== null &&
            value !== ''
        ) {
            part = shapedPart(value)
        } else {
            parts.push(undefined)
            continue
        }
        parts.push(part)
    }
    return parts
}

const samePath = (a: readonly string[], b: readonly string[]): boolean =>
    a.length === b.length && a.every((name, at) => name === b[at])

/** The arm that the item of a row reaches, as `KeyMatch.select` states it. */
const selectArm = (tree: KeyTree, item: KeyRow['item']): KeyArm => {
    if (tree.kind === 'arm') return tree.arm
    const value = item.find(([name]) => samePath(name, tree.discriminator))?.[1]
    const arm =
        tree.kind === 'cases'
            ? tree.cases.find(([literals]) =>
                  literals.some((literal) => literal === value),
              )?.[1]
            : tree.arms.find(([literal]) => literal === value)?.[1]
    return value === undefined || arm === undefined
        ? { kind: 'missing' }
        : selectArm(arm, item)
}

/**
 * The parts of a plain leaf for the item of a row, as the model states them: a part is absent where
 * the item holds no value at the name or holds the empty text, and otherwise it prints the label
 * and the text. The oracle of the rows states this rule for a plain leaf, as `partsOf` states it
 * for the parts that the emitter evaluates.
 */
const plainParts = (
    parts: readonly (readonly [name: readonly string[], label: string])[],
    item: KeyRow['item'],
): KeyPart[] =>
    parts.map(([name, label]) => {
        const value = item.find(([at]) => samePath(at, name))?.[1]
        return value === undefined || value === ''
            ? undefined
            : { kind: 'named', name: label, value }
    })

/** The leaf that the item of a row reaches, with its parts evaluated, or `undefined`. */
const leafOf = (row: KeyRow) => {
    const arm = selectArm(row.tree, row.item)
    return arm.kind === 'leaf'
        ? arm
        : arm.kind === 'plain'
          ? {
                full: arm.full,
                tags: arm.tags,
                parts: plainParts(arm.parts, row.item),
            }
          : undefined
}

/** The segments that the model states for a row, as `DerivedKey.build` states them, or `undefined` where it refuses. */
const modelSegments = (row: KeyRow): string[] | undefined => {
    const arm = leafOf(row)
    if (arm === undefined) return undefined
    const printed: (KeyPart & object)[] = []
    const absent = arm.parts.indexOf(undefined)
    for (const part of arm.parts) {
        if (part === undefined) {
            if (!row.allowPartial) return undefined
            // a hole: a part prints after an absent part, so the partial key would drop it
            if (arm.parts.slice(absent).some((later) => later !== undefined))
                return undefined
            break
        }
        printed.push(part)
    }
    const segments = printed.flatMap(segmentsOf)
    if (printed.length < arm.full) {
        const next = arm.tags[printed.length]
        // a key of no component has no text, and a closed key of no component with no tag prints nothing
        if (printed.length === 0 && (!row.enforce || next === undefined))
            return undefined
        if (row.enforce) {
            if (next !== undefined) segments.push(next)
            segments.push('')
        }
    }
    // a full key whose print is the empty text is a refusal, as `DerivedKey.build` states it
    if (
        printed.length >= arm.full &&
        segments.length === 1 &&
        segments[0] === ''
    )
        return undefined
    return segments
}

/** The key that the model states for a row: the join of the segments, or the printed attribute. */
const modelKey = (row: KeyRow): string | undefined => {
    const arm = selectArm(row.tree, row.item)
    return arm.kind === 'attr'
        ? row.item.find(([name]) => samePath(name, arm.name))?.[1]
        : modelSegments(row)?.join(row.separator)
}

const isLawful = (row: KeyRow): boolean => {
    const segments = modelSegments(row)
    return (
        segments !== undefined &&
        segments.length > 0 &&
        segments.every((one) => !one.includes(row.separator))
    )
}

const base: Item = {
    a: '1',
    b: '2',
    c: '3',
    n: 7,
    kind: 'x',
    meta: { a: '1', b: '2', n: 7, kind: 'x' },
}

type Case = {
    readonly name: string
    readonly spec: Spec
    readonly separator?: string
}

/** The key specs of the pool. */
const cases: readonly Case[] = [
    { name: 'plain', spec: ['a', 'b'] },
    { name: 'three', spec: ['a', 'b', 'c'] },
    { name: 'single', spec: ['a'] },
    { name: 'tagless', spec: [tagless('a'), 'b'] },
    { name: 'tagged', spec: [tagged('a'), 'b'] },
    { name: 'untagged', spec: [untagged('a'), 'b'] },
    { name: 'text', spec: [bracket('a'), 'b'] },
    { name: 'number', spec: [doubled('n'), 'a'] },
    { name: 'nulled', spec: [nulled('a'), 'b'] },
    { name: 'default', spec: [tagged('c', 'dflt'), 'a'] },
    { name: 'defaultText', spec: [bracket('c', 'dflt'), 'a'] },
    { name: 'numeral', spec: ['n', 'a'] },
    {
        name: 'discriminated',
        spec: {
            discriminator: 'kind',
            spec: { x: ['a', 'b'], y: [tagless('a')], z: null },
        },
    },
    {
        name: 'attribute',
        spec: {
            discriminator: 'kind',
            spec: { x: 'a', y: ['a', 'b'], z: null },
        },
    },
    {
        name: 'attributeOnly',
        spec: { discriminator: 'kind', spec: { x: 'b', y: 'c' } },
    },
    {
        name: 'nested',
        spec: {
            discriminator: 'tag',
            spec: {
                OBJECT: ['a'],
                ANIMAL: {
                    discriminator: 'specie',
                    spec: {
                        CAT: null,
                        HORSE: [tagged('a')],
                        DOG: {
                            discriminator: 'breed',
                            spec: { LAB: ['a', 'b'], PUG: 'c' },
                        },
                    },
                },
            },
        },
    },
    {
        name: 'nestedFlat',
        spec: {
            discriminator: 'kind',
            spec: {
                x: {
                    discriminator: 'sub',
                    spec: { p: ['a'], q: 'b', r: null },
                },
                y: ['a', 'b'],
                z: null,
            },
        },
    },
    { name: 'path', spec: [{ at: ['meta', 'a'] }, 'b'] },
    { name: 'pathTag', spec: [{ at: ['meta', 'a'], tag: 'PRICE' }, 'b'] },
    { name: 'tagOnly', spec: [{ at: 'a', tag: 'PRICE' }, 'b'] },
    {
        name: 'pathTransform',
        spec: [doubled(['meta', 'n']), { at: ['meta', 'b'] }],
    },
    { name: 'pathDefault', spec: [tagged(['meta', 'c'], 'dflt'), 'a'] },
    {
        name: 'pathDiscriminator',
        spec: {
            discriminator: ['meta', 'kind'],
            spec: {
                x: [{ at: ['meta', 'a'] }],
                y: { at: ['meta', 'b'] },
                z: null,
            },
        },
    },
    {
        name: 'nestedPath',
        spec: {
            discriminator: 'kind',
            spec: {
                x: {
                    discriminator: ['meta', 'kind'],
                    spec: {
                        p: [{ at: ['meta', 'a'], tag: 'T' }],
                        q: { at: ['meta', 'b'] },
                        r: null,
                    },
                },
                y: ['a', { at: ['meta', 'b'] }],
                z: null,
            },
        },
    },
    {
        name: 'grouped',
        spec: {
            discriminator: 'kind',
            cases: [
                [
                    ['x', 'y'],
                    ['a', 'b'],
                ],
                [['z'], null],
            ],
        },
    },
    {
        name: 'groupedAttribute',
        spec: {
            discriminator: 'kind',
            cases: [
                [['x', 'y'], 'a'],
                [['z'], [tagged('a'), 'b']],
            ],
        },
    },
    {
        name: 'groupedNested',
        spec: {
            discriminator: 'tag',
            cases: [
                [['OBJECT'], ['a']],
                [
                    ['ANIMAL'],
                    {
                        discriminator: 'specie',
                        cases: [
                            [['CAT', 'HORSE'], null],
                            [
                                ['DOG'],
                                {
                                    discriminator: 'breed',
                                    cases: [
                                        [
                                            ['LAB', 'PUG'],
                                            ['a', 'b'],
                                        ],
                                    ],
                                },
                            ],
                        ],
                    },
                ],
            ],
        },
    },
    {
        name: 'groupedPath',
        spec: {
            discriminator: ['meta', 'kind'],
            cases: [
                [['x', 'y'], [{ at: ['meta', 'a'] }]],
                [['z'], { at: ['meta', 'b'] }],
            ],
        },
    },
    { name: 'dashPlain', spec: ['a', 'b'], separator: '-' },
    { name: 'dashTagless', spec: [tagless('a'), 'b'], separator: '-' },
]

/** An arm that reads the attribute at a path. */
const isPathArm = (
    arm: Arm | Component[] | string,
): arm is { readonly at: PathTuple } =>
    typeof arm === 'object' &&
    arm !== null &&
    !Array.isArray(arm) &&
    'at' in arm

const isDiscriminated = (arm: Arm): arm is Discriminated =>
    typeof arm === 'object' &&
    arm !== null &&
    !Array.isArray(arm) &&
    'discriminator' in arm

/** The arm of each literal of a match, for a match that groups literals and for one that does not. */
const entriesOf = (arm: Discriminated): (readonly [string, Arm])[] =>
    'cases' in arm
        ? arm.cases.flatMap(([literals, inner]) =>
              literals.map((literal) => [literal, inner] as const),
          )
        : Object.entries(arm.spec)

/**
 * The names of the components of a list arm that all read a plain name or a path, or `undefined`
 * where one component has a tag, a transform or a default. The model reads such an arm at the item.
 */
const plainNamesOf = (
    arm: readonly Component[],
): (readonly string[])[] | undefined => {
    const names: (readonly string[])[] = []
    for (const component of arm) {
        const record =
            typeof component === 'string' ? { at: component } : component
        if ('tag' in record || 'value' in record || 'default' in record)
            return undefined
        names.push(pathOfNames(record.at))
    }
    return names
}

const plainLabelOf = (component: Component): string =>
    plainLabel(
        pathOfNames(typeof component === 'string' ? component : component.at),
    )

/** The tree of an arm for an item: each arm is evaluated, and the item selects one. */
const treeOf = (arm: Arm, item: Item, depth: number | undefined): KeyTree =>
    isDiscriminated(arm)
        ? 'cases' in arm
            ? {
                  kind: 'cases',
                  discriminator: pathOfNames(arm.discriminator),
                  cases: arm.cases.map(
                      ([literals, inner]) =>
                          [literals, treeOf(inner, item, depth)] as const,
                  ),
              }
            : {
                  kind: 'match',
                  discriminator: pathOfNames(arm.discriminator),
                  arms: Object.entries(arm.spec).map(
                      ([literal, inner]) =>
                          [literal, treeOf(inner, item, depth)] as const,
                  ),
              }
        : {
              kind: 'arm',
              arm:
                  arm === null
                      ? { kind: 'null' }
                      : typeof arm === 'string'
                        ? { kind: 'attr', name: [arm] }
                        : isPathArm(arm)
                          ? { kind: 'attr', name: arm.at }
                          : plainNamesOf(arm) !== undefined
                            ? {
                                  kind: 'plain',
                                  full: arm.length,
                                  tags: arm.map(plainLabelOf),
                                  parts: (plainNamesOf(arm) ?? [])
                                      .slice(0, depth)
                                      .map((name) => [name, plainLabel(name)]),
                              }
                            : {
                                  kind: 'leaf',
                                  full: arm.length,
                                  tags: tagsOf(arm),
                                  parts: partsOf(arm, item, depth),
                              },
          }

/** The identity of a path in a table: the text of its list of names. */
const keyOfPath = (path: readonly string[]): string => JSON.stringify(path)

/** The paths without a repeat. */
const distinct = (
    paths: readonly (readonly string[])[],
): (readonly string[])[] => [
    ...new Map(paths.map((path) => [keyOfPath(path), path])).values(),
]

/** The attributes that a tree reads: each discriminator, and each attribute that an arm names. */
const readNames = (arm: Arm): (readonly string[])[] =>
    isDiscriminated(arm)
        ? [
              pathOfNames(arm.discriminator),
              ...entriesOf(arm).flatMap(([, inner]) => readNames(inner)),
          ]
        : typeof arm === 'string'
          ? [[arm]]
          : isPathArm(arm)
            ? [arm.at]
            : []

/** The printed attributes of the item that the tree reads: the discriminators, the attributes of an arm of one attribute, and each component of a plain leaf. */
const itemOf = (spec: Spec, item: Item): KeyRow['item'] =>
    distinct([
        ...readNames(spec),
        ...componentsOf(spec).flatMap((arm) => plainNamesOf(arm) ?? []),
    ]).flatMap((name) => {
        const value = readAt(item, name)
        return value === undefined || value === null
            ? []
            : [[name, String(value)] as const]
    })

/** The components of each list arm of a spec, at each depth. */
const componentsOf = (arm: Arm): readonly (readonly Component[])[] =>
    isDiscriminated(arm)
        ? entriesOf(arm).flatMap(([, inner]) => componentsOf(inner))
        : Array.isArray(arm)
          ? [arm as readonly Component[]]
          : []

/** The attributes that a spec reads, other than its discriminators: components and named attributes. */
const namesOf = (spec: Spec): (readonly string[])[] =>
    distinct([
        ...componentsOf(spec)
            .flat()
            .map((c) => pathOfNames(typeof c === 'string' ? c : c.at)),
        ...readNames(spec).filter(
            (name) =>
                !discriminatorsOf(spec).some(
                    (d) => keyOfPath(d) === keyOfPath(name),
                ),
        ),
    ])

const discriminatorsOf = (arm: Arm): (readonly string[])[] =>
    isDiscriminated(arm)
        ? [
              pathOfNames(arm.discriminator),
              ...entriesOf(arm).flatMap(([, inner]) => discriminatorsOf(inner)),
          ]
        : []

/** The literal that each discriminator holds, by the identity of its path. */
type Assignment = Readonly<Record<string, string>>

/** The assignments of discriminators that reach each arm that is not a match. */
const pathsOf = (arm: Arm): Assignment[] =>
    isDiscriminated(arm)
        ? entriesOf(arm).flatMap(([literal, inner]) =>
              pathsOf(inner).map((path) => ({
                  [keyOfPath(pathOfNames(arm.discriminator))]: literal,
                  ...path,
              })),
          )
        : [{}]

/** Each match of a spec, with the assignments that reach it. */
const stopsOf = (
    arm: Arm,
    prefix: Assignment = {},
): { prefix: Assignment; discriminator: readonly string[] }[] =>
    isDiscriminated(arm)
        ? [
              { prefix, discriminator: pathOfNames(arm.discriminator) },
              ...entriesOf(arm).flatMap(([literal, inner]) =>
                  stopsOf(inner, {
                      ...prefix,
                      [keyOfPath(pathOfNames(arm.discriminator))]: literal,
                  }),
              ),
          ]
        : []

/** The literals that name a property of `Object.prototype`, which name no arm. */
const prototypeNames = [
    'constructor',
    'toString',
    '__proto__',
    'hasOwnProperty',
]

/**
 * The items of a case: for each path of literals the full item, and each used attribute absent,
 * empty, null and with the separator. At each match: an absent discriminator, an empty one, a null
 * one, a literal that names no arm, and each literal that names a property of the prototype.
 */
const itemsOf = (one: Case): Item[] => {
    const sep = one.separator ?? '#'
    const reach = (prefix: Assignment): Item =>
        Object.entries(prefix).reduce(
            (item, [path, literal]) =>
                writeAt(item, JSON.parse(path) as string[], literal),
            base,
        )
    const onPaths = pathsOf(one.spec).flatMap((path) => {
        const start = reach(path)
        const items: Item[] = [start]
        const names = namesOf(one.spec)
        // a separator in a part that precedes an absent part: the model refuses the absent part first
        for (const [at, first] of names.entries())
            for (const second of names.slice(at + 1))
                items.push(
                    writeAt(writeAt(start, first, `x${sep}y`), second, DROP),
                )
        for (const name of names) {
            items.push(
                writeAt(start, name, DROP),
                writeAt(start, name, ''),
                writeAt(start, name, null),
                writeAt(start, name, `x${sep}y`),
            )
            if (name.length > 1)
                items.push(writeAt(start, name.slice(0, 1), DROP))
        }
        return items
    })
    const atMatches = stopsOf(one.spec).flatMap(({ prefix, discriminator }) => {
        const start = reach(prefix)
        return [
            writeAt(start, discriminator, DROP),
            ...['w', '', null, ...prototypeNames].map((value) =>
                writeAt(start, discriminator, value),
            ),
        ]
    })
    return [...onPaths, ...atMatches]
}

const depths: readonly (number | undefined)[] = [undefined, 0, 1, 2]
const flags: readonly (boolean | undefined)[] = [undefined, true]

/** The rows of the pool, one for each case, item and option, without a repeat. */
const keyRows = (): KeyRow[] => {
    const rows: KeyRow[] = []
    const seen = new Set<string>()
    for (const one of cases) {
        const separator = one.separator ?? '#'
        const run = builderOf(one.spec, separator)
        for (const item of itemsOf(one)) {
            for (const depth of depths)
                for (const allowPartial of flags)
                    for (const enforceBoundary of flags) {
                        const config: Config = {
                            ...(depth === undefined ? {} : { depth }),
                            ...(allowPartial === undefined
                                ? {}
                                : { allowPartial }),
                            ...(enforceBoundary === undefined
                                ? {}
                                : { enforceBoundary }),
                        }
                        const outcome = hostOutcome(run, item, config)
                        const draft = {
                            name: '',
                            tree: treeOf(one.spec, item, depth),
                            item: itemOf(one.spec, item),
                            allowPartial: allowPartial === true,
                            enforce: enforceBoundary === true,
                            separator,
                            outcome,
                            lawful: false,
                        }
                        const lawful = outcome.kind === 'key' && isLawful(draft)
                        const named = `${one.name}_${rows.length}`
                        const row = { ...draft, name: named, lawful }
                        const content = JSON.stringify({ ...row, name: '' })
                        if (seen.has(content)) continue
                        seen.add(content)
                        rows.push(row)
                    }
        }
    }
    return rows
}

describe('the derived key rows, against the model of a key', () => {
    const rows = keyRows()

    it('reads each outcome of the builder as the model states it', () => {
        for (const row of rows) {
            const arm = selectArm(row.tree, row.item)
            const segments = modelSegments(row)
            const holds = segments?.some((one) => one.includes(row.separator))
            switch (row.outcome.kind) {
                case 'nothing':
                    expect(
                        arm.kind === 'null' ||
                            (arm.kind === 'attr' &&
                                modelKey(row) === undefined),
                        row.name,
                    ).toBe(true)
                    break
                case 'refused':
                    expect(
                        arm.kind === 'missing' ||
                            (leafOf(row) !== undefined &&
                                segments === undefined) ||
                            // a full key of one attribute is not empty
                            (arm.kind === 'attr' && modelKey(row) === ''),
                        row.name,
                    ).toBe(true)
                    break
                case 'separator':
                    expect(holds, row.name).toBe(true)
                    break
                case 'key':
                    expect(holds ?? false, row.name).toBe(false)
                    expect(row.outcome.key, row.name).toBe(modelKey(row))
                    break
            }
        }
    })

    it('selects no arm for an absent discriminator and for a literal that names no arm, as the host throws', () => {
        const missing = rows.filter(
            (row) => selectArm(row.tree, row.item).kind === 'missing',
        )
        expect(missing.length).toBeGreaterThan(0)
        for (const row of missing)
            expect(row.outcome, row.name).toEqual({ kind: 'refused' })
    })

    it('gives the printed attribute as the key at an arm that names an attribute', () => {
        const attr = rows.filter(
            (row) => selectArm(row.tree, row.item).kind === 'attr',
        )
        expect(attr.some((row) => row.outcome.kind === 'key')).toBe(true)
        expect(attr.some((row) => row.outcome.kind === 'nothing')).toBe(true)
    })

    // The builder reads an arm as an own property, so a literal that names a property of the
    // prototype names no arm: the model selects `missing` and the builder throws, as for any other
    // unknown literal.
    it('refuses a literal that names a property of the prototype, at each level, as the model selects no arm', () => {
        for (const name of prototypeNames) {
            const drawn = rows.filter((row) =>
                row.item.some(([, value]) => value === name),
            )
            expect(drawn.length, name).toBeGreaterThan(0)
            for (const row of drawn)
                expect(row.outcome, `${name} in ${row.name}`).toEqual({
                    kind: 'refused',
                })
        }
    })

    it('draws a nested match, and an item that the inner match selects', () => {
        const nested = rows.filter(
            (row) =>
                row.tree.kind === 'match' &&
                row.tree.arms.some(([, arm]) => arm.kind === 'match'),
        )
        expect(nested.length).toBeGreaterThan(0)
        expect(nested.some((row) => row.outcome.kind === 'key')).toBe(true)
        expect(nested.some((row) => row.outcome.kind === 'nothing')).toBe(true)
        expect(nested.some((row) => row.outcome.kind === 'refused')).toBe(true)
    })

    it('emits a nested tree as a nested match', () => {
        const leaf: KeyTree = {
            kind: 'arm',
            arm: {
                kind: 'leaf',
                full: 1,
                tags: ['B'],
                parts: [{ kind: 'named', name: 'B', value: 'pug' }],
            },
        }
        const nested: KeyTree = {
            kind: 'match',
            discriminator: ['TAG'],
            arms: [
                [
                    'ANIMAL',
                    {
                        kind: 'match',
                        discriminator: ['SPECIE'],
                        arms: [['DOG', leaf]],
                    },
                ],
            ],
        }
        const text = leanKeyModule([
            {
                name: 'nested',
                tree: nested,
                item: [
                    [['TAG'], 'ANIMAL'],
                    [['SPECIE'], 'DOG'],
                ],
                allowPartial: false,
                enforce: false,
                separator: '#',
                outcome: { kind: 'key', key: 'B#pug' },
                lawful: true,
            },
        ])
        expect(text.match(/\.match_/g)?.length).toBe(2)
        // the leaf carries the tag of each component, because the model prints a closed key through the next tag
        expect(text).toContain('.const 1 [(some "B")]')
    })

    it('emits a plain leaf as the name and the label of each part, and reads the part at the item', () => {
        const tree: KeyTree = {
            kind: 'arm',
            arm: {
                kind: 'plain',
                full: 2,
                tags: ['A', 'B'],
                parts: [[['meta', 'a'], 'A']],
            },
        }
        const text = leanKeyModule([
            {
                name: 'plain',
                tree,
                item: [[['meta', 'a'], '1']],
                allowPartial: true,
                enforce: false,
                separator: '#',
                outcome: { kind: 'key', key: 'A#1' },
                lawful: true,
            },
        ])
        expect(text).toContain(
            '.leaf ⟨2, [Part.named ["meta", "a"] "A"], [(some "A"), (some "B")]⟩',
        )
        expect(text).not.toContain('.const 2')
    })

    it('gives the model the name of a plain component in the item, and keeps a component with a tag, a transform or a default as a constant', () => {
        const kinds = new Map<string, Set<string>>()
        for (const row of rows) {
            const arm = selectArm(row.tree, row.item)
            const kind = kinds.get(row.name.replace(/_\d+$/, '')) ?? new Set()
            kind.add(arm.kind)
            kinds.set(row.name.replace(/_\d+$/, ''), kind)
        }
        expect(kinds.get('plain')).toEqual(new Set(['plain']))
        expect(kinds.get('path')).toEqual(new Set(['plain']))
        expect(kinds.get('tagged')).toEqual(new Set(['leaf']))
        expect(kinds.get('pathTransform')).toEqual(new Set(['leaf']))
        expect(kinds.get('default')).toEqual(new Set(['leaf']))
        const row = rows.find((one) => one.name.startsWith('path_'))
        expect(row?.item.some(([name]) => samePath(name, ['meta', 'a']))).toBe(
            true,
        )
    })

    it('reads back each item that the entry wrote, for each spec of the pool', () => {
        let wrote = 0
        for (const one of cases) {
            const entry = entryOf(one.spec, one.separator ?? '#')
            for (const item of itemsOf(one)) {
                const written = entry.toEntry(item)
                if (written instanceof CodecError) continue
                wrote++
                const { K: _key, ...rest } = written
                expect(entry.fromEntry(written), one.name).toEqual(rest)
            }
        }
        expect(wrote).toBeGreaterThan(0)
    })

    it('ends a closed key with the tag of the next component and the separator, where a depth stops before the last component', () => {
        const stop = rows.find(
            (row) =>
                row.name.startsWith('plain_') &&
                row.tree.kind === 'arm' &&
                leafOf(row)?.full === 2 &&
                row.enforce &&
                !row.allowPartial &&
                leafOf(row)?.parts.length === 1 &&
                leafOf(row)?.parts[0]?.kind === 'named' &&
                leafOf(row)?.parts.every(
                    (p) => p?.kind !== 'named' || p.value === '1',
                ),
        )
        expect(stop?.outcome).toEqual({ kind: 'key', key: 'A#1#B#' })
        expect(stop?.lawful).toBe(true)
    })

    it('refuses a hole, and a partial key of no component, and prints the first tag for a closed key of no component', () => {
        const holes = rows.filter((row) => {
            const parts = leafOf(row)?.parts ?? []
            const absent = parts.indexOf(undefined)
            return (
                row.allowPartial &&
                absent >= 0 &&
                parts.slice(absent).some((part) => part !== undefined)
            )
        })
        expect(holes.length).toBeGreaterThan(0)
        for (const row of holes)
            expect(row.outcome.kind, row.name).toBe('refused')
        const open = rows.filter(
            (row) =>
                !row.enforce &&
                leafOf(row) !== undefined &&
                (leafOf(row)?.parts.every((part) => part === undefined) ??
                    false) &&
                (leafOf(row)?.full ?? 0) > 0 &&
                row.outcome.kind !== 'separator',
        )
        expect(open.length).toBeGreaterThan(0)
        for (const row of open)
            expect(row.outcome.kind, row.name).toBe('refused')
        const closedAtZero = rows.filter(
            (row) =>
                row.enforce &&
                (leafOf(row)?.parts.length === 0 ||
                    leafOf(row)?.parts.every((part) => part === undefined)) &&
                row.outcome.kind === 'key',
        )
        expect(closedAtZero.length).toBeGreaterThan(0)
        for (const row of closedAtZero)
            expect(row.outcome, row.name).toEqual({
                kind: 'key',
                key: `${leafOf(row)?.tags[0]}${row.separator}`,
            })
    })

    it('has no trailing separator on a full key with the option on', () => {
        const full = rows.find(
            (row) =>
                row.name.startsWith('plain_') &&
                row.enforce &&
                row.tree.kind === 'arm' &&
                leafOf(row)?.parts.length === 2 &&
                leafOf(row)?.parts.every((p) => p !== undefined) &&
                leafOf(row)?.parts[0]?.kind === 'named' &&
                (leafOf(row)?.parts[0] as { value?: string }).value === '1' &&
                leafOf(row)?.parts[1]?.kind === 'named' &&
                (leafOf(row)?.parts[1] as { value?: string }).value === '2',
        )
        expect(full?.outcome).toEqual({ kind: 'key', key: 'A#1#B#2' })
    })

    it('draws a refusal, a refusal of the separator, a null arm and an empty key', () => {
        for (const kind of ['refused', 'separator', 'nothing'] as const)
            expect(rows.some((row) => row.outcome.kind === kind)).toBe(true)
        expect(
            rows.some((row) => row.outcome.kind === 'key' && !row.lawful),
        ).toBe(true)
    })

    it('draws each option and each shape of a part', () => {
        expect(new Set(rows.map((row) => row.allowPartial))).toEqual(
            new Set([true, false]),
        )
        expect(new Set(rows.map((row) => row.enforce))).toEqual(
            new Set([true, false]),
        )
        const shapes = new Set(
            rows.flatMap((row) =>
                (leafOf(row)?.parts ?? []).map((part) =>
                    part === undefined
                        ? 'absent'
                        : part.kind === 'named'
                          ? 'named'
                          : part.tag === undefined
                            ? 'tagless'
                            : 'tagged',
                ),
            ),
        )
        expect(shapes).toEqual(
            new Set(['absent', 'named', 'tagless', 'tagged']),
        )
    })

    it('emits the key rows for the gate', () => {
        const text = leanKeyModule(rows, conditionRows(), itemRows())
        if (process.env.EMIT_LEAN_REFUSALS) {
            writeFileSync(join(process.cwd(), 'formal', '.keys.lean'), text)
        }
        const lists = text.match(/^def keyRows\d+ : List KeyRow/gm) ?? []
        const checks =
            text.match(
                /^theorem keyRows(\d+)_check : failingKeys keyRows\1 = \[\]/gm,
            ) ?? []
        expect(lists.length).toBeGreaterThan(1)
        expect(checks.length).toBe(lists.length)
        expect(text).toContain(
            'theorem conditionRows_check : failingConditions conditionRows = []',
        )
        expect(text).toContain(
            'theorem itemRows_check : failingItems libraryView itemRows = []',
        )
        expect(text.trimEnd().endsWith('#assert_axioms_module')).toBe(true)
    })
})

/**
 * **The sort condition rows, against the model of a condition.**
 *
 * A query gives some parts of a sort key, and `keyCondition` of `src/` turns them into no condition,
 * a refusal, the equality on the whole key, or the prefix of the leading parts. A prefix stops at the
 * first absent part and drops each later part, so a part that prints after an absent part would widen
 * the selection, and the builder refuses it. The pool is each presence of the parts of a sort key of
 * two and of three plain components, with an absent part as a missing attribute or as an empty
 * string, which the builder reads as absent. The gate checks each row in the kernel against
 * `DerivedKey.condition`.
 */
const conditionEntryOf = (names: readonly unknown[], separator: string) => {
    const make = tableEntry<Record<string, unknown>>() as unknown as (
        schema: unknown,
        options: unknown,
    ) => {
        readonly keyCondition: (attributes: object) =>
            | {
                  readonly sort?: {
                      readonly equals?: { readonly S: string }
                      readonly beginsWith?: { readonly S: string }
                  }
              }
            | CodecError
    }
    return make(
        { PK: ['pk'], K: names },
        { separator, key: { partition: 'PK', sort: 'K' } },
    )
}

const conditionValues: Readonly<Record<string, string>> = {
    a: 'x1',
    b: 'y2',
    c: 'z3',
}

/** What the builder gave for a query: no condition, a refusal, the equality or the prefix. */
const conditionOutcome = (
    run: ReturnType<typeof conditionEntryOf>,
    attributes: object,
): ConditionOutcome => {
    const condition = run.keyCondition(attributes)
    if (condition instanceof CodecError) return { kind: 'refused' }
    const { sort } = condition
    if (sort === undefined) return { kind: 'nothing' }
    if (sort.equals !== undefined) return { kind: 'equals', key: sort.equals.S }
    if (sort.beginsWith !== undefined)
        return { kind: 'prefix', key: sort.beginsWith.S }
    throw new Error('the condition holds no key')
}

/** The rows of the pool: each presence of the parts, with an absent part missing or empty. */
const conditionRows = (): ConditionRow[] => {
    const rows: ConditionRow[] = []
    const seen = new Set<string>()
    const separator = '#'
    // the first component of the last schema states no tag: it prints the value alone
    const untagged = [{ at: 'a', tag: false, value: (x: string) => x }, 'b']
    for (const [schema, names] of [
        [
            ['a', 'b'],
            ['a', 'b'],
        ],
        [
            ['a', 'b', 'c'],
            ['a', 'b', 'c'],
        ],
        [untagged, ['a', 'b']],
    ] as const) {
        const run = conditionEntryOf(schema, separator)
        for (let mask = 0; mask < 2 ** names.length; mask++) {
            for (const absentAs of ['missing', 'empty'] as const) {
                const present = names.map((_, i) => (mask >> i) % 2 === 1)
                if (absentAs === 'empty' && present.every(Boolean)) continue
                // a transform prints an empty value, so only a missing attribute is absent
                if (absentAs === 'empty' && schema === untagged) continue
                const attributes: Record<string, unknown> = { pk: 'p1' }
                names.forEach((name, i) => {
                    if (present[i]) attributes[name] = conditionValues[name]
                    else if (absentAs === 'empty') attributes[name] = ''
                })
                const row: ConditionRow = {
                    name: `condition_${rows.length}`,
                    full: names.length,
                    tags: names.map((name, i) =>
                        schema === untagged && i === 0
                            ? undefined
                            : name.toUpperCase(),
                    ),
                    parts: names.map((name, i) =>
                        !present[i]
                            ? undefined
                            : schema === untagged && i === 0
                              ? {
                                    kind: 'shaped' as const,
                                    tag: undefined,
                                    value: conditionValues[name] ?? '',
                                }
                              : {
                                    kind: 'named' as const,
                                    name: name.toUpperCase(),
                                    value: conditionValues[name] ?? '',
                                },
                    ),
                    separator,
                    outcome: conditionOutcome(run, attributes),
                }
                const content = JSON.stringify({ ...row, name: '' })
                if (seen.has(content)) continue
                seen.add(content)
                rows.push(row)
            }
        }
    }
    return rows
}

describe('the sort condition rows, against the model of a condition', () => {
    const rows = conditionRows()

    it('refuses a part that prints after an absent part, gives the prefix of the first tag where no part is given, and the prefix of the leading parts and the next tag otherwise', () => {
        for (const row of rows) {
            const present = row.parts.map((part) => part !== undefined)
            const leading = present.indexOf(false)
            const gap = leading >= 0 && present.slice(leading).some(Boolean)
            const texts = row.parts.flatMap((part) =>
                part === undefined
                    ? []
                    : part.kind === 'named'
                      ? [part.name, part.value]
                      : part.tag === undefined
                        ? [part.value]
                        : [part.tag, part.value],
            )
            const next = row.tags[present.indexOf(false)]
            if (!present.some(Boolean))
                // the position of no component, closed: the first tag and the separator, or no
                // condition where the first component states no tag
                expect(row.outcome, row.name).toEqual(
                    row.tags[0] === undefined
                        ? { kind: 'nothing' }
                        : {
                              kind: 'prefix',
                              key: `${row.tags[0]}${row.separator}`,
                          },
                )
            else if (gap)
                expect(row.outcome, row.name).toEqual({ kind: 'refused' })
            else if (present.every(Boolean))
                expect(row.outcome, row.name).toEqual({
                    kind: 'equals',
                    key: texts.join(row.separator),
                })
            else
                expect(row.outcome, row.name).toEqual({
                    kind: 'prefix',
                    // the prefix ends with the tag of the next component where it has one, and the separator
                    key: `${texts.join(row.separator)}${row.separator}${next === undefined ? '' : `${next}${row.separator}`}`,
                })
        }
    })

    it('holds a row of each outcome, a gap, no gap, and no part', () => {
        for (const kind of ['nothing', 'refused', 'equals', 'prefix'] as const)
            expect(
                rows.some((row) => row.outcome.kind === kind),
                kind,
            ).toBe(true)
        expect(
            rows.some(
                (row) =>
                    row.outcome.kind === 'refused' &&
                    row.parts[0] !== undefined,
            ),
        ).toBe(true)
        expect(
            rows.some(
                (row) =>
                    row.outcome.kind === 'refused' &&
                    row.parts[0] === undefined,
            ),
        ).toBe(true)
    })
})

/**
 * **The item rows, against the model of the row of an item.**
 *
 * `encode` of a table item of `src/` writes the row of the codec with the key of each key name. The keys of the pool
 * are a composite key of text, a key of one attribute of a string, of a number, of a decimal and of a
 * number below an object, and a key of one optional attribute. Each item is a draw that the keys
 * build, and a draw that a key refuses. The gate checks each row in the kernel against
 * `DerivedItem.carrierOf`: the member of each key name, and the text at that member. A key at a number
 * is a numeral, at every depth.
 */
type ItemSpec = {
    readonly name: string
    readonly codec: Record<string, unknown>
    readonly keys: readonly {
        readonly name: string
        readonly numeric: boolean
        readonly spec:
            | string
            | { readonly at: PathTuple }
            | readonly Component[]
    }[]
}

const itemSpecs: readonly ItemSpec[] = [
    {
        name: 'all',
        codec: itemCodecOf(
            object({
                petId: string,
                nick: string,
                age: number,
                weight: decimal,
                owner: object({ age: number }),
            }),
        ),
        keys: [
            { name: 'PK', numeric: false, spec: ['petId'] },
            { name: 'GSI1SK', numeric: true, spec: 'age' },
            { name: 'GSI2SK', numeric: true, spec: 'weight' },
            { name: 'GSI3SK', numeric: true, spec: { at: ['owner', 'age'] } },
            { name: 'GSI4SK', numeric: false, spec: 'nick' },
            { name: 'GSI5SK', numeric: false, spec: ['petId', 'nick'] },
            {
                name: 'GSI6SK',
                numeric: false,
                spec: ['petId', { at: ['owner', 'age'] }],
            },
        ],
    },
    {
        name: 'composite',
        codec: itemCodecOf(object({ petId: string, nick: optional(string) })),
        keys: [
            { name: 'PK', numeric: false, spec: ['petId'] },
            { name: 'GSI1SK', numeric: false, spec: ['petId', 'nick'] },
        ],
    },
    {
        name: 'owners',
        codec: itemCodecOf(
            object({
                petId: string,
                'owner.name': string,
                owner: object({ name: string }),
            }),
        ),
        keys: [
            { name: 'PK', numeric: false, spec: ['petId'] },
            {
                name: 'GSI1SK',
                numeric: false,
                spec: ['petId', { at: ['owner', 'name'] }],
            },
            { name: 'GSI2SK', numeric: false, spec: { at: ['owner', 'name'] } },
            // the attribute `owner.name`: a name that holds a `.` is one name, and no path of two names
            { name: 'GSI3SK', numeric: false, spec: 'owner.name' },
            { name: 'GSI4SK', numeric: false, spec: ['petId', 'owner.name'] },
        ],
    },
    {
        name: 'sparse',
        codec: itemCodecOf(
            object({ petId: string, nick: optional(string), age: number }),
        ),
        keys: [
            { name: 'PK', numeric: false, spec: ['petId'] },
            { name: 'GSI1SK', numeric: false, spec: 'nick' },
            { name: 'GSI2SK', numeric: true, spec: 'age' },
        ],
    },
]

const itemDraws: readonly Record<string, unknown>[] = [
    { petId: 'p1', nick: 'rex', age: 3, weight: '12.5', owner: { age: 7 } },
    { petId: 'p1', nick: 'rex', age: 1.5, weight: '0.5', owner: { age: 0 } },
    { petId: 'p1', nick: 'rex', age: -2, weight: '3', owner: { age: 2 ** 60 } },
    { petId: 'p#1', nick: 'rex', age: 3, weight: '12.5', owner: { age: 7 } },
    { petId: 'p1', nick: '', age: 3, weight: '12.5', owner: { age: 7 } },
    { petId: 'p1', age: 3 },
    { petId: 'p1', nick: 'rex', age: 3 },
    { petId: 'p1' },
    { petId: 'p1', nick: 'rex' },
    { petId: 'p1', nick: '', age: 3 },
    { petId: 'p1', nick: '' },
    { petId: 'p1', 'owner.name': 'FLAT', owner: { name: 'NAME' } },
]

/** The value of an item as the model reads it: a string, a numeral, or a map of attributes. */
const attrTextOf = (
    map: AttributeMap | Record<string, AttributeValue>,
): AttrText => ({
    kind: 'm',
    entries: Object.entries(map).map(([name, attribute]) => {
        if (attribute.S !== undefined)
            return [name, { kind: 's', value: attribute.S }] as const
        if (attribute.N !== undefined)
            return [name, { kind: 'n', value: attribute.N }] as const
        if (attribute.M !== undefined)
            return [name, attrTextOf(attribute.M)] as const
        throw new Error(
            `the item holds a member at ${name} that the rows do not state`,
        )
    }),
})

/** The printed text at each name of a value, with a dot between the names below a map. */
const printedAt = (value: AttrText, prefix = ''): [string, string][] =>
    value.kind === 'm'
        ? value.entries.flatMap(([name, below]) =>
              printedAt(
                  below,
                  `${prefix}${name}${below.kind === 'm' ? '.' : ''}`,
              ),
          )
        : [[prefix, value.value]]

/** The attribute that `encode` wrote at a key name: a member and a text, or none. */
const writtenAt = (
    row: AttributeMap,
    name: string,
): readonly [boolean, string] | null => {
    const attribute = row[name]
    if (attribute === undefined) return null
    if (attribute.S !== undefined) return [false, attribute.S]
    if (attribute.N !== undefined) return [true, attribute.N]
    throw new Error(
        `the row writes a member of ${name} that the rows do not state`,
    )
}

/**
 * The rows that a refusal of a key in `encode` gives: the separator, the empty value, a lacking component, the
 * empty value of `sparse`, and the empty component of the composite key of `composite`.
 */
const REFUSED_ITEM_ROWS = 5

const itemRows = (): ItemRow[] => {
    const rows: ItemRow[] = []
    const seen = new Set<string>()
    const separator = '#'
    for (const one of itemSpecs) {
        const make = tableItem<Record<string, unknown>>() as unknown as (
            schema: unknown,
            options: unknown,
        ) => {
            readonly encode: (item: object) => unknown
            readonly codec: {
                readonly encode: (item: object) => unknown
            }
        }
        const entry = make(
            Object.fromEntries(one.keys.map((key) => [key.name, key.spec])),
            { codec: one.codec, separator },
        )
        for (const draw of itemDraws) {
            const encoded = entry.codec.encode(draw)
            if (encoded instanceof Error) continue
            const keys: ItemKey[] = one.keys.map((key) => ({
                name: key.name,
                numeric: key.numeric,
                tree: {
                    kind: 'arm',
                    arm:
                        typeof key.spec === 'string'
                            ? { kind: 'attr', name: [key.spec] }
                            : isPathArm(key.spec)
                              ? { kind: 'attr', name: key.spec.at }
                              : {
                                    kind: 'plain',
                                    full: (key.spec as readonly Component[])
                                        .length,
                                    tags: (
                                        key.spec as readonly Component[]
                                    ).map(plainLabelOf),
                                    parts: (
                                        key.spec as readonly Component[]
                                    ).map((component) => {
                                        const names = pathOfNames(
                                            typeof component === 'string'
                                                ? component
                                                : component.at,
                                        )
                                        return [
                                            names,
                                            plainLabel(names),
                                        ] as const
                                    }),
                                },
                },
            }))
            // a refusal of a key has a kind of a key. The model has no row for a write that the codec
            // refuses, and the pool draws none, so a refusal of another kind is a defect of the draw
            const result = entry.encode(draw)
            if (
                result instanceof CodecError &&
                !['key', 'separator', 'decided', 'rewrite'].includes(
                    result.kind,
                )
            )
                throw new Error('the pool drew an item that the codec refuses')
            const outcome: ItemOutcome =
                result instanceof CodecError
                    ? { kind: 'refused' }
                    : {
                          kind: 'written',
                          attributes: one.keys.map(
                              (key) =>
                                  [
                                      key.name,
                                      writtenAt(
                                          result as AttributeMap,
                                          key.name,
                                      ),
                                  ] as const,
                          ),
                      }
            const row: ItemRow = {
                name: `${one.name}_${rows.length}`,
                keys,
                value: attrTextOf(encoded as AttributeMap),
                separator,
                outcome,
            }
            const content = JSON.stringify({ ...row, name: '' })
            if (seen.has(content)) continue
            seen.add(content)
            rows.push(row)
        }
    }
    return rows
}

describe('the item rows, against the model of the row of an item', () => {
    const rows = itemRows()
    const attributesOf = (row: ItemRow) =>
        row.outcome.kind === 'written'
            ? Object.fromEntries(row.outcome.attributes)
            : undefined

    it('writes a key of a number as a number, at the top level and below an object', () => {
        const written = rows
            .filter((row) => row.name.startsWith('all_'))
            .flatMap((row) => {
                const attributes = attributesOf(row)
                return attributes === undefined ? [] : [attributes]
            })
        expect(written.length).toBeGreaterThan(0)
        for (const attributes of written) {
            expect(attributes.GSI1SK?.[0]).toBe(true)
            expect(attributes.GSI2SK?.[0]).toBe(true)
            expect(attributes.GSI3SK?.[0]).toBe(true)
            expect(attributes.PK?.[0]).toBe(false)
            expect(attributes.GSI4SK?.[0]).toBe(false)
        }
    })

    it('writes the numeral of the value at a key of a number', () => {
        const first = rows.find((row) => row.name === 'all_0')
        expect(attributesOf(first as ItemRow)).toMatchObject({
            GSI1SK: [true, '3'],
            GSI2SK: [true, '12.5'],
            GSI3SK: [true, '7'],
            PK: [false, 'PETID#p1'],
            GSI4SK: [false, 'rex'],
        })
    })

    it('refuses an item whose key holds the separator, is empty, or lacks a component', () => {
        const refusedWith = (test: (row: ItemRow) => boolean) =>
            rows.some((row) => row.outcome.kind === 'refused' && test(row))
        const holds = (row: ItemRow, name: string, value: string) =>
            printedAt(row.value).some(([n, v]) => n === name && v === value)
        // a component that holds the separator
        expect(refusedWith((row) => holds(row, 'petId', 'p#1'))).toBe(true)
        // a key of one attribute with the empty value
        expect(refusedWith((row) => holds(row, 'nick', ''))).toBe(true)
        // a component of a composite key that the item lacks
        expect(
            refusedWith(
                (row) =>
                    row.name.startsWith('composite_') &&
                    !printedAt(row.value).some(([name]) => name === 'nick'),
            ),
        ).toBe(true)
        expect(rows.some((row) => row.outcome.kind === 'written')).toBe(true)
    })

    it('refuses a key of one attribute whose value is empty, apart from the other keys of the spec', () => {
        const row = rows.find(
            (one) =>
                one.name.startsWith('sparse_') &&
                printedAt(one.value).some(([n, v]) => n === 'nick' && v === ''),
        )
        expect(row?.outcome.kind).toBe('refused')
    })

    it('refuses a composite key whose plain component is the empty text, as it refuses a component that the pet lacks', () => {
        const row = rows.find(
            (one) =>
                one.name.startsWith('composite_') &&
                printedAt(one.value).some(([n, v]) => n === 'nick' && v === ''),
        )
        expect(row?.outcome.kind).toBe('refused')
    })

    it('reads a path as a path, and a name with a dot as the attribute of that name', () => {
        const row = rows.find((one) => one.name.startsWith('owners_'))
        expect(attributesOf(row as ItemRow)).toMatchObject({
            PK: [false, 'PETID#p1'],
            GSI1SK: [false, 'PETID#p1#NAME#NAME'],
            GSI2SK: [false, 'NAME'],
            GSI3SK: [false, 'FLAT'],
            GSI4SK: [false, 'PETID#p1#OWNER.NAME#FLAT'],
        })
    })

    it('counts the rows that a key refuses, because the model compares an error of a key as a refusal', () => {
        expect(
            rows.filter((row) => row.outcome.kind === 'refused').length,
        ).toBe(REFUSED_ITEM_ROWS)
    })

    it('gives no key where an optional attribute is absent', () => {
        const sparse = rows.filter(
            (row) =>
                row.name.startsWith('sparse_') &&
                attributesOf(row)?.GSI1SK === null,
        )
        expect(sparse.length).toBeGreaterThan(0)
    })
})
