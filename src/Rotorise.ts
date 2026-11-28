import type {
    Attribute,
    AttributeMap,
    AttributeName,
    AttributeValue,
    Carrying,
    StoredItem,
} from './codec/attribute'
import { carrying, DynamoNumber, memberOf } from './codec/attribute'
import type { Closed, EncodedBy } from './codec/build'
import type {
    AnyCodec,
    AttributeOf,
    ConstantOf,
    EncodedVariants,
    IsUnion,
    ItemCodec,
    Marks,
    ObjectOf,
    ObjectSlot,
    PathOf,
    Result,
    TaggedCodec,
} from './codec/codec'
import {
    andThen,
    CodecError,
    encodeAny,
    failed,
    orThrow,
    pathBuilder,
} from './codec/codec'
import type { KnownKeys } from './codec/derivedItem'
import { parsePath, parsePathResult } from './codec/documentPath'
import type { Reached, Segment } from './codec/frontier'
import { keyValueOf } from './codec/nativeWrite'
import { constantOf } from './codec/objects'
import { setOwn } from './codec/result'
import type { itemMark, Untagged } from './codec/scope'
import type { ChildAt, CodecAt, PathReads } from './codec/scopePath'
import type { KeyText } from './codec/sums'
import type { Field, Term } from './codec/term'
import {
    isCallerPin,
    member,
    readSlot,
    sameTerm,
    storedPin,
} from './codec/term'
import { own } from './codec/value'
import type {
    DistributiveOmit,
    DistributivePick,
    ErrorMessage,
    MergeIntersectionObject,
    NonEmptyArray,
    Replace,
    SliceFromStart,
    show,
    ValueOf,
} from './utils'

// When a spec item has a transform function, use the transform's parameter type
// instead of the entity's property type. This allows callers to pass only the
// fields the transform actually needs (e.g. Pick<Obj, 'id'> instead of Obj).
type TransformOverride<
    Spec extends InputSpecShape,
    K,
    Fallback,
    Matched = Extract<
        Spec[number],
        { readonly at: K; readonly value: (...args: never[]) => unknown }
    >,
> = [Matched] extends [never]
    ? Fallback
    : // Contravariant inference: when the same key appears multiple times with
      // different transforms (e.g. Pick<Obj,'id'> and Pick<Obj,'name'>),
      // this intersects the parameter types rather than unioning them.
      (
            Matched extends { readonly value: (x: infer P) => unknown }
                ? (x: P) => void
                : never
        ) extends (x: infer I) => void
      ? I
      : Fallback

/** The names of a spec that are a path: a name with a `.`, where the entity holds a value at the path. */
type PathHeads<Entity, Heads> = Heads extends string
    ? Heads extends NonPath<Entity>
        ? never
        : [ValueAt<Entity, Heads>] extends [never]
          ? never
          : Heads
    : never

/** The deep pick of paths: each path as the objects above one value, joined into one type. */
type DeepPick<
    Entity,
    Spec extends InputSpecShape,
    Paths,
    Optional extends boolean,
> = (
    Paths extends string
        ? (
              x: ProjectPath<
                  Entity,
                  Paths,
                  TransformOverride<Spec, Paths, ValueAt<Entity, Paths>>,
                  Optional
              >,
          ) => void
        : never
) extends (x: infer Joined) => void
    ? Joined
    : never

/**
 * The components of a spec that a call must give: the components inside the depth that hold no
 * default. A depth that is `never` states no depth, so the list is whole. A component with a third
 * slot holds a default, and the builder prints the default for an absent value.
 */
type RequiredComponents<
    InputSpec extends InputSpecShape,
    skip extends number,
    Inside = [skip] extends [never]
        ? InputSpec[number]
        : SliceFromStart<InputSpec, number extends skip ? 1 : skip>[number],
> = Exclude<Inside, { readonly default: unknown }>

type PlainKeyParams<
    Entity,
    InputSpec extends InputSpecShape,
    skip extends number = 1,
> = Entity extends unknown
    ? show<
          {
              [K in extractHeadOrPass<RequiredComponents<InputSpec, skip>> &
                  keyof Entity]: TransformOverride<InputSpec, K, Entity[K]>
          } & {
              [K in extractHeadOrPass<InputSpec[number]> & keyof Entity]?:
                  | TransformOverride<InputSpec, K, Entity[K]>
                  | undefined
          }
      >
    : never

type PathKeyParams<
    Entity,
    InputSpec extends InputSpecShape,
    skip extends number = 1,
    Required_ = extractHeadOrPass<RequiredComponents<InputSpec, skip>>,
    All = extractHeadOrPass<InputSpec[number]>,
> = Entity extends unknown
    ? show<
          {
              [K in Required_ & NonPath<Entity>]: TransformOverride<
                  InputSpec,
                  K,
                  Entity[K]
              >
          } & {
              [K in All & NonPath<Entity>]?:
                  | TransformOverride<InputSpec, K, Entity[K]>
                  | undefined
          } & ([PathHeads<Entity, All>] extends [never]
                  ? unknown
                  : DeepPick<
                        Entity,
                        InputSpec,
                        PathHeads<Entity, Required_>,
                        false
                    > &
                        DeepPick<
                            Entity,
                            InputSpec,
                            PathHeads<Entity, All>,
                            true
                        >)
      >
    : never

type CompositeKeyParamsImpl<
    Entity,
    InputSpec extends InputSpecShape,
    skip extends number = 1,
> = HoldsPath<InputSpec> extends true
    ? PathKeyParams<Entity, InputSpec, skip>
    : PlainKeyParams<Entity, InputSpec, skip>

type CompositeKeyBuilderImpl<
    Entity,
    Spec,
    Separator extends string = '#',
    Deep extends number = number,
    isPartial extends boolean = false,
    Boundary extends boolean = false,
> = Entity extends unknown
    ? HoldsPath<Spec> extends true
        ? CompositeKeyStringBuilderPath<
              Entity,
              [Deep] extends [never]
                  ? Spec
                  : number extends Deep
                    ? Spec
                    : SliceFromStart<Spec, Deep>,
              Separator,
              boolean extends isPartial ? false : isPartial,
              null,
              never,
              Boundary,
              Boundary extends true ? StopsBeforeLast<Spec, Deep> : false
          >
        : CompositeKeyStringBuilder<
              Entity,
              [Deep] extends [never]
                  ? Spec
                  : number extends Deep
                    ? Spec
                    : SliceFromStart<Spec, Deep>,
              Separator,
              boolean extends isPartial ? false : isPartial,
              null,
              never,
              Boundary,
              Boundary extends true ? StopsBeforeLast<Spec, Deep> : false
          >
    : never

/**
 * Whether the depth keeps fewer components than the spec holds.
 *
 * The type half of the count in the run-time builder: the boundary follows a print that stops
 * before the last component. A print that holds no component has no boundary: it is the empty word.
 * A depth of `number` is the default of the builder and keeps the whole
 * spec. A call refuses a slot that is no one literal, and a depth that is no non-negative integer,
 * see {@link ConfigRefusal}.
 */
type StopsBeforeLast<Spec, Deep extends number> = [Deep] extends [never]
    ? false
    : number extends Deep
      ? false
      : SliceFromStart<Spec, Deep> extends infer Kept extends readonly unknown[]
        ? Spec extends readonly unknown[]
            ? Kept['length'] extends Spec['length']
                ? false
                : [Spec[Kept['length'] & keyof Spec]]
            : false
        : false

/** The properties of a component record that the run time refuses: each one that `componentPropertyNames` does not hold. */
type StrayOf<C> = C extends
    | string
    | number
    | null
    | undefined
    | readonly unknown[]
    ? never
    : C extends { readonly at: unknown }
      ? Exclude<keyof C, (typeof componentPropertyNames)[number]>
      : never

/** Each stray property of each component record of a key spec, through the arms of a match, to a depth of 4. */
type StrayIn<S, Depth extends unknown[] = []> = Depth['length'] extends 4
    ? never
    : S extends readonly unknown[]
      ? StrayOf<S[number]>
      : S extends { discriminator: unknown; spec: infer Arms }
        ? StrayIn<Arms[keyof Arms], [...Depth, 0]>
        : S extends {
                discriminator: unknown
                cases: infer C extends readonly unknown[]
            }
          ? C[number] extends infer Case
              ? Case extends readonly [unknown, infer Branch]
                  ? StrayIn<Branch, [...Depth, 0]>
                  : never
              : never
          : never

/** A list spec marks the record that holds the stray property. A match marks the key spec. */
type MarkStray<S> = S extends readonly unknown[]
    ? {
          [I in keyof S]: [StrayOf<S[I]>] extends [never]
              ? S[I]
              : S[I] & {
                    [P in StrayOf<S[I]> &
                        string]: ErrorMessage<`a component record holds at, tag, value and default, and no '${P}'`>
                }
      }
    : ErrorMessage<`a component record holds at, tag, value and default, and no '${StrayIn<S> & string}'`>

/**
 * Refuses a property of a component record that the record does not have, where the schema is
 * built. The run time refuses the same in `checkComponents`, because such a property is a typo of
 * one of the four.
 */
type ValidateRecords<Schema> = string extends keyof Schema
    ? unknown
    : [StrayIn<Schema[keyof Schema]>] extends [never]
      ? unknown
      : {
            [K in keyof Schema]: [StrayIn<Schema[K]>] extends [never]
                ? Schema[K]
                : MarkStray<Schema[K]>
        }

type joinable = string | number | bigint | boolean | null | undefined

/** What a transform result prints: `Array.join` prints `null` and `undefined` as the empty string. */
type Print<Value> = Value extends null | undefined ? '' : Value

/** The value of a component, and what its default stands for. */
type DefaultOfComponent<C> = C extends { readonly default: infer D } ? [D] : []

/**
 * The label of a component: the tag of the record, the name where the record has no tag, and no label
 * where the tag is `false`.
 */
type LabelOf<C, Name> = C extends { readonly tag: infer T }
    ? T extends string
        ? T
        : never
    : Name

/** What a component prints for a value: the result of the function, or the value of the attribute. */
type PrintOf<C, Value, Partial extends boolean> = C extends {
    readonly value: (...key: never[]) => infer R
}
    ? Print<R & joinable>
    : Printed<Value & joinable, Partial>

/**
 * The values of a component that the builder prints. A partial key ends at a component whose value
 * is `undefined`, `null` or `''`, so the continuation reads the value without these members. A full
 * key throws at `''` too, so its type drops the empty text: no success value is a text that the run
 * time refuses. The schema refuses a plain component whose value can be `undefined` or `null`, so a
 * full key has no such member to drop. A full key passes `never` for `Partial`, so the test is
 * `true extends Partial` and no distribution over `never`.
 */
type Printed<Value, Partial extends boolean> = true extends Partial
    ? Exclude<Value, undefined | null | ''>
    : Exclude<Value, ''>

/**
 * **Whether a component of a partial key is absent**, as the run time reads the value. The partial
 * builder stops at the first absent component (`printed_partial` of `DerivedKey`), so each component
 * is one of three cases:
 * - `'always'`: the prefix so far is the result, and the builder stops;
 * - `'can'`: the prefix so far joins the union, and the builder continues with the present members;
 * - `'never'`: the builder continues, and the prefix joins nothing.
 * A plain component is absent where its value is `undefined`, `null` or `''`. A component with a
 * transform is absent where its value is `undefined` only, because the transform reads the others.
 * A name that the attributes lack has the value `undefined`, which `never` stands for here.
 */
type Absence<Value, Shaped extends boolean> = [Value] extends [never]
    ? 'always'
    : [
            Exclude<
                Value,
                undefined | (Shaped extends true ? never : null | '')
            >,
        ] extends [never]
      ? 'always'
      : (
              undefined extends Value
                  ? true
                  : Shaped extends true
                    ? false
                    : null extends Value
                      ? true
                      : '' extends Value
                        ? true
                        : false
          ) extends true
        ? 'can'
        : 'never'

/**
 * The value that a component reads, where a default stands for `undefined` only. A default is the
 * `default` of the record. A name that the attributes lack has the value `undefined`, which
 * `never` stands for here.
 */
type Defaulted<Value, Rest> = Rest extends [infer Default, ...unknown[]]
    ? [Value] extends [never]
        ? Default
        : Exclude<Value, undefined> | Default
    : Value

/**
 * The text of the print so far, where the print ends. A print that stops before the last component
 * takes the separator as its boundary. A stop at an absent component passes `Boundary`, and the end
 * of the spec passes `Stops`. A key of no component has no text, and the run time refuses it, so the
 * type of that print is `never` and no success value is the empty text.
 */
type StopText<
    Acc extends string | null,
    Separator extends string,
    Closed extends false | readonly [unknown],
> = Closed extends readonly [infer Next]
    ? Acc extends null
        ? `${NextLabel<Next>}${Separator}`
        : [NextLabel<Next>] extends [never]
          ? `${Acc}${Separator}`
          : `${Acc}${Separator}${NextLabel<Next>}${Separator}`
    : Acc extends null | ''
      ? never
      : Acc

/**
 * The label that the next component of a closed key prints: its tag, or its name where it has no
 * tag. A component with `tag: false` has no label, and `never` stands for it.
 */
type NextLabel<C> = C extends { readonly at: infer K extends string | number }
    ? LabelOf<C, NameOf<`${K}`>>
    : C extends string | number
      ? NameOf<`${C}`>
      : never

type ExtractPair<Entity, Spec, Partial extends boolean = false> = Spec extends {
    readonly at: infer Key extends string | number
}
    ? [
          LabelOf<Spec, Uppercase<`${Key}`>>,
          PrintOf<
              Spec,
              Defaulted<
                  Key extends keyof Entity ? Entity[Key] : never,
                  DefaultOfComponent<Spec>
              >,
              Partial
          >,
          true extends Partial
              ? Absence<
                    Defaulted<
                        Key extends keyof Entity ? Entity[Key] : never,
                        DefaultOfComponent<Spec>
                    >,
                    Spec extends { readonly value: unknown } ? true : false
                >
              : 'never',
      ]
    : Spec extends keyof Entity & (string | number)
      ? [
            Uppercase<`${Spec}`>,
            Printed<Entity[Spec] & joinable, Partial>,
            true extends Partial ? Absence<Entity[Spec], false> : 'never',
        ]
      : Spec extends string | number
        ? true extends Partial
            ? [Uppercase<`${Spec}`>, never, 'always']
            : never
        : never

type CompositeKeyStringBuilder<
    Entity,
    Spec,
    Separator extends string,
    KeepIntermediate extends boolean,
    Acc extends string | null = null,
    AllAcc extends string = never,
    Boundary extends boolean = false,
    Stops extends false | readonly [unknown] = false,
> = Spec extends [infer Head, ...infer Tail]
    ? ExtractPair<Entity, Head, KeepIntermediate> extends [
          infer Key extends joinable,
          infer Value extends joinable,
          infer Case,
      ]
        ? Case extends 'always'
            ?
                  | AllAcc
                  | StopText<
                        Acc,
                        Separator,
                        Boundary extends true ? [Head] : false
                    >
            : CompositeKeyStringBuilder<
                  Entity,
                  Tail,
                  Separator,
                  KeepIntermediate,
                  Acc extends null
                      ? [Key] extends [never]
                          ? `${Value}`
                          : `${Key}${Separator}${Value}`
                      : [Key] extends [never]
                        ? `${Acc}${Separator}${Value}`
                        : `${Acc}${Separator}${Key}${Separator}${Value}`,
                  Case extends 'can'
                      ?
                            | AllAcc
                            | StopText<
                                  Acc,
                                  Separator,
                                  Boundary extends true ? [Head] : false
                              >
                      : AllAcc,
                  Boundary,
                  Stops
              >
        : never
    : AllAcc | StopText<Acc, Separator, Stops>

/**
 * The pair of a component that reads a path: a path prints its last name, and an attribute prints its
 * name. A tag in the record prints in place of the name.
 */
type ExtractPathPair<
    Entity,
    Spec,
    Partial extends boolean = false,
> = Spec extends { readonly at: infer Key extends string }
    ? [
          LabelOf<Spec, NameOf<Key>>,
          PrintOf<
              Spec,
              Defaulted<ValueOfKey<Entity, Key>, DefaultOfComponent<Spec>>,
              Partial
          >,
          true extends Partial
              ? Absence<
                    Defaulted<
                        ValueOfKey<Entity, Key>,
                        DefaultOfComponent<Spec>
                    >,
                    Spec extends { readonly value: unknown } ? true : false
                >
              : 'never',
      ]
    : Spec extends string
      ? [
            NameOf<Spec>,
            Printed<ValueOfKey<Entity, Spec> & joinable, Partial>,
            true extends Partial
                ? Absence<ValueOfKey<Entity, Spec>, false>
                : 'never',
        ]
      : never

/** Whether a spec holds a component that reads a path. */
type HoldsPath<Spec> = [
    Extract<
        extractHeadOrPass<
            Spec extends readonly unknown[] ? Spec[number] : never
        >,
        `${string}.${string}`
    >,
] extends [never]
    ? false
    : true

type CompositeKeyStringBuilderPath<
    Entity,
    Spec,
    Separator extends string,
    KeepIntermediate extends boolean,
    Acc extends string | null = null,
    AllAcc extends string = never,
    Boundary extends boolean = false,
    Stops extends false | readonly [unknown] = false,
> = Spec extends [infer Head, ...infer Tail]
    ? ExtractPathPair<Entity, Head, KeepIntermediate> extends [
          infer Key extends joinable,
          infer Value extends joinable,
          infer Case,
      ]
        ? Case extends 'always'
            ?
                  | AllAcc
                  | StopText<
                        Acc,
                        Separator,
                        Boundary extends true ? [Head] : false
                    >
            : CompositeKeyStringBuilderPath<
                  Entity,
                  Tail,
                  Separator,
                  KeepIntermediate,
                  Acc extends null
                      ? [Key] extends [never]
                          ? `${Value}`
                          : `${Key}${Separator}${Value}`
                      : [Key] extends [never]
                        ? `${Acc}${Separator}${Value}`
                        : `${Acc}${Separator}${Key}${Separator}${Value}`,
                  Case extends 'can'
                      ?
                            | AllAcc
                            | StopText<
                                  Acc,
                                  Separator,
                                  Boundary extends true ? [Head] : false
                              >
                      : AllAcc,
                  Boundary,
                  Stops
              >
        : never
    : AllAcc | StopText<Acc, Separator, Stops>

type DiscriminatedSchemaShape = {
    discriminator: PropertyKey
    spec: {
        [k in PropertyKey]: unknown
    }
}

type InputSpecShape = (
    | {
          readonly at: PropertyKey
          readonly tag?: string | false
          readonly value?: (key: never) => unknown
          readonly default?: unknown
      }
    | PropertyKey
)[]

type ComputeTableKeyType<
    Entity,
    Spec,
    Separator extends string,
    CodecSpec = undefined,
> = Spec extends InputSpecShape
    ? CompositeKeyBuilderImpl<
          TextView<Entity, CodecSpec>,
          Spec,
          Separator,
          number,
          false
      >
    : Spec extends NonPath<Entity>
      ? Replace<SingleText<Entity, Spec, CodecSpec>, null, undefined>
      : Spec extends AnyPath
        ? PathText<Entity, Spec, CodecSpec>
        : Spec extends null
          ? undefined
          : Spec extends DiscriminatedSchemaShape
            ? ComputeTableKeyType<
                  Entity,
                  ValueOf<
                      Spec['spec'],
                      ValueOfKey<Entity, Spec['discriminator']>
                  >,
                  Separator,
                  CodecSpec
              >
            : never

/**
 * The value that `toEntry` holds for a key, over the text that the key prints and the member that
 * the key takes. The AWS SDK marshaller writes the member of the value, so the value is the carrier
 * of the member: a string for `S`, a `number` or a `bigint` for `N` (the run time decides by the
 * value, and an SDK read gives the same union), and a `Uint8Array` for `B`. A key that is absent
 * stays absent, and a key with no member keeps the text.
 */
type HeldKey<Text, Members> = [Members] extends [never]
    ? Text
    : Text extends undefined | ErrorMessage<string>
      ? Text
      : Members extends 'S'
        ? Text extends string
            ? Text
            : string
        : Members extends 'N'
          ? number | bigint
          : Uint8Array

type TableEntryImpl<
    Entity,
    Schema,
    Separator extends string = '#',
    CodecSpec = undefined,
> = Entity extends unknown
    ? show<
          {
              readonly [Key in keyof Schema]: Schema[Key] extends DiscriminatedSchemaShape
                  ? ComputeTableKeyType<
                        Entity,
                        ValueOf<
                            Schema[Key]['spec'],
                            ValueOfKey<Entity, Schema[Key]['discriminator']>
                        >,
                        Separator,
                        CodecSpec
                    >
                  : Schema[Key] extends
                          | keyof Entity
                          | InputSpecShape
                          | AnyPath
                          | null
                    ? ComputeTableKeyType<
                          Entity,
                          Schema[Key],
                          Separator,
                          CodecSpec
                      >
                    : ErrorMessage<'Invalid schema definition'>
          } & Entity
      >
    : never

/**
 * The entry that `toEntry` returns: {@link TableEntryImpl} with each key held as the carrier that
 * `native` writes as the member that `toItem` writes for the same key. {@link StoredMembers} is
 * that member, so the two routes read one fact.
 */
type HeldEntry<
    Entity,
    Schema,
    Separator extends string,
    CodecSpec,
    CodecRest,
> = Entity extends unknown
    ? TableEntryImpl<Entity, Schema, Separator, CodecSpec> extends infer Entry
        ? show<
              {
                  readonly [Key in keyof Schema as KeyWhere<
                      Schema,
                      Entry,
                      Key,
                      false
                  >]: Schema[Key] extends InputSpecShape
                      ? Entry[Key & keyof Entry]
                      : HeldKey<
                            Entry[Key & keyof Entry],
                            StoredMembers<
                                Entity,
                                Schema,
                                CodecSpec,
                                CodecRest,
                                Key
                            >
                        >
              } & {
                  readonly [Key in keyof Schema as KeyWhere<
                      Schema,
                      Entry,
                      Key,
                      true
                  >]?: Exclude<
                      HeldKey<
                          Entry[Key & keyof Entry],
                          StoredMembers<
                              Entity,
                              Schema,
                              CodecSpec,
                              CodecRest,
                              Key
                          >
                      >,
                      undefined
                  >
              } & Entity
          >
        : never
    : never

declare const lacksName: unique symbol
/** Marks an option of an object type that holds no value at the name. */
type LacksName = typeof lacksName

/**
 * The read of a path with a mark where an option of an object type lacks the name. A name that no
 * option holds reads `never` at the end, so the mark never reaches a caller. An option that is no
 * object holds no name, and the codec owns the refusal of a path below such an option.
 */
type ReadAt<E, P extends string> = E extends unknown
    ? P extends `${infer Head}.${infer Tail}`
        ? Head extends keyof E
            ?
                  | ReadAt<NonNullable<E[Head]>, Tail>
                  | (null extends E[Head]
                        ? undefined
                        : undefined extends E[Head]
                          ? undefined
                          : never)
            : E extends object
              ? LacksName
              : never
        : P extends keyof E
          ? E[P]
          : E extends object
            ? LacksName
            : never
    : never

/** The value at a name of an entity. A name that is a number prints as its text, so `'0'` finds the key `0`. */
type PropOf<T, P extends string> = P extends keyof T
    ? T[P]
    : P extends `${infer N extends number}`
      ? N extends keyof T
          ? T[N]
          : never
      : never

/**
 * The value at a name or at a path, through objects and unions of objects, as the run time reads
 * it. A name with a `.` is a path: the type never reads an attribute whose own name holds a `.`.
 * An option that lacks a name, and an optional name above the value, each add `undefined`. A path
 * that no option holds is `never`. A name with no `.` takes the cheap read.
 */
type ValueAt<E, P extends string> = P extends `${string}.${string}`
    ? ReadAt<E, P> extends infer R
        ? [R] extends [LacksName]
            ? never
            : R extends LacksName
              ? undefined
              : R
        : never
    : E extends unknown
      ? PropOf<E, P>
      : never

/**
 * The value of a key name. `ValueAt` reads a name that is a string: an attribute, or the value at
 * the path of a name with a `.`. A name that is no string is a key of the entity, and no path.
 */
type ValueOfKey<E, P> = P extends string
    ? ValueAt<E, P>
    : P extends PathTuple
      ? ValueAt<E, JoinPath<P>>
      : ValueOf<E, P>

type LastName<P extends string> = P extends `${string}.${infer Tail}`
    ? LastName<Tail>
    : P

/** The name that a component prints: the name of an attribute, or the last name of a path. */
type NameOf<P extends string> = Uppercase<LastName<P>>

/** The text that a key of one attribute at a path prints: the value at the path of the view of the entity. */
type PathText<Entity, Spec extends string, CodecSpec> = Replace<
    ValueAt<TextView<Entity, CodecSpec, true>, Spec>,
    null,
    undefined
>

/** The attributes of a call for a key of one attribute at a path: the object that holds the value, for each option. */
type PathAttributes<Entity, P extends string> = Entity extends unknown
    ? ProjectPath<Entity, P>
    : never

/**
 * The projection of an object onto one path: the names above the value keep the marks and the
 * unions of the entity, so an item of the entity fits. `Leaf` replaces the value at the path.
 * With `Opt`, each name on the path is optional and holds `undefined`. An option that lacks a name
 * holds `undefined` there. The intersection with `object` keeps the option out of the weak type
 * check, which refuses an option that shares no name with the target.
 */
type ProjectPath<
    E,
    P extends string,
    Leaf = never,
    Opt extends boolean = false,
> = E extends unknown
    ? P extends `${infer Head}.${infer Tail}`
        ? Head extends keyof E
            ? Opt extends true
                ? {
                      [K in Head]?:
                          | ProjectHop<E[K], Tail, Leaf, Opt>
                          | undefined
                  }
                : PickHop<E, Head, Tail, Leaf>
            : { [K in Head]?: undefined } & object
        : P extends keyof E
          ? Opt extends true
              ? {
                    [K in P]?:
                        | ([Leaf] extends [never] ? E[K] : Leaf)
                        | undefined
                }
              : PickLeaf<E, P, Leaf>
          : { [K in P]?: undefined } & object
    : never
/** The name above the value, with the mark of the name in the entity. */
type PickHop<E, H extends keyof E, Tail extends string, Leaf> = {
    [K in H]: ProjectHop<E[K], Tail, Leaf, false>
}
/** The name that holds the value, with the mark of the name in the entity. */
type PickLeaf<E, H extends keyof E, Leaf> = {
    [K in H]: [Leaf] extends [never] ? E[K] : Leaf
}
/** The value of a name above the path: an object is projected, and `null` and `undefined` stay. */
type ProjectHop<
    V,
    Tail extends string,
    Leaf,
    Opt extends boolean,
> = V extends object ? ProjectPath<V, Tail, Leaf, Opt> : V

/**
 * Any path: names joined by `.`.
 *
 * The constraint of a key spec is shallow on purpose. It admits a path and reads no path of the
 * entity, because a walk of the paths on every `tableEntry` costs far more than a spec that reads a
 * path costs: the walk measured +355% on the instantiation pin of the largest test, and a filter of
 * the names that can hold an object still measured +20% to +37%. {@link ValidatePaths} reads the
 * paths that a spec holds against the entity, and only a spec that holds one.
 */
type AnyPath = `${string}.${string}`

/**
 * The names of an entity that a key reads as an attribute: the complement of `AnyPath`. The run time
 * twin is the branch of `valueAt` on a `.`: a name with a `.` is a path, and the type never reads an
 * attribute whose own name holds a `.`.
 */
type NonPath<Entity> = Exclude<keyof Entity, AnyPath>

/**
 * A path of a key in the tuple form: the names from the top level down. A path has two names or
 * more, because one name is an attribute, and an attribute is written as a string.
 */
type PathTuple = readonly [string, string, ...string[]]

/** The names of a path joined by `.`: the text that the types below read a path as. */
type JoinPath<T extends readonly string[]> = T extends readonly [
    infer Head extends string,
    ...infer Tail extends readonly string[],
]
    ? Tail extends readonly []
        ? Head
        : `${Head}.${JoinPath<Tail>}`
    : never

/** The text of a name, or of a path in the tuple form. */
type AtText<A> = A extends PathTuple ? JoinPath<A> : A

/** A component with its path in the tuple form read as its text. */
type JoinedAt<C> = C extends { readonly at: infer A extends PathTuple }
    ? { [K in keyof C]: K extends 'at' ? JoinPath<A> : C[K] }
    : C

/**
 * A key spec with each path in the tuple form read as its text: the `at` of a component, a
 * discriminator, and a whole spec that is a record with `at`. The shape of a match stays.
 */
type JoinSpec<S> = S extends readonly unknown[]
    ? { [I in keyof S]: JoinedAt<S[I]> }
    : S extends { readonly at: infer A extends PathTuple }
      ? JoinPath<A>
      : S extends { discriminator: infer D; spec: infer Arms }
        ? {
              [K in keyof S]: K extends 'discriminator'
                  ? AtText<D>
                  : K extends 'spec'
                    ? { [L in keyof Arms]: JoinSpec<Arms[L]> }
                    : S[K]
          }
        : S extends { discriminator: infer D; cases: infer C }
          ? {
                [K in keyof S]: K extends 'discriminator'
                    ? AtText<D>
                    : K extends 'cases'
                      ? {
                            [I in keyof C]: C[I] extends readonly [
                                infer Literals,
                                infer Branch,
                            ]
                                ? readonly [Literals, JoinSpec<Branch>]
                                : C[I]
                        }
                      : S[K]
            }
          : S

/**
 * A component that reads a path: the path, the path with a tag, or the path with a transform.
 *
 * The limit: the parameter of the transform has no contextual type. The constraint types it as
 * `any`, and the transforms of the other components give the parameter more than one type, so a
 * parameter without an annotation is an implicit `any` and the checker refuses it. Annotate the
 * parameter. {@link ValidatePaths} refuses an annotation that the value at the path does not fit.
 */
type PathComponent =
    | AnyPath
    | {
          readonly at: AnyPath | PathTuple
          readonly tag?: string | false
          // `never` states no type for the parameter: ValidatePaths reads the value at the path, and
          // a function with no annotation reads a parameter of no type, so the checker refuses it
          readonly value?: (key: never) => joinable
          readonly default?: unknown
      }

// Partial<T> for objects so a default that fills the part of the value that the function reads passes
// the constraint. ValidateComponent states the default as the parameter of the function.
type DefaultOf<T> = T extends Record<string, unknown> ? Partial<T> : T

type InputSpec<E> =
    | {
          [key in keyof E]:
              | (undefined extends E[key]
                    ? {
                          readonly at: key
                          readonly tag?: string | false
                          readonly value?: (
                              key: Exclude<E[key], undefined>,
                          ) => joinable
                          readonly default: DefaultOf<
                              Exclude<E[key], undefined>
                          >
                      }
                    : null extends E[key]
                      ? {
                            readonly at: key
                            readonly tag?: string | false
                            readonly value: (key: E[key]) => joinable
                            readonly default?: never
                        }
                      : {
                            readonly at: key
                            readonly tag?: string | false
                            readonly value?: (key: E[key]) => joinable
                            readonly default?: never
                        })
              | (undefined extends E[key]
                    ? never
                    : null extends E[key]
                      ? never
                      : key)
      }[keyof E]
    | PathComponent

/**
 * What a spec holds that only the exact check reads: a path, in a component, a discriminator or an
 * attribute-name arm, and the marker `'cases'` for a match that groups literals. The marker holds no
 * `.`, so no path equals it. The walk stops at four matches, so a loose arm that names itself ends it.
 */
type NeedsExactCheck<S, Depth extends unknown[] = []> = S extends string
    ? S extends `${infer Head}.${string}`
        ? string extends Head // the pattern of the constraint, which names no path
            ? never
            : S
        : never
    : S extends readonly unknown[]
      ? NeedsExactCheck<S[number], Depth>
      : S extends { readonly at: infer A }
        ? A extends PathTuple
            ? 'tuple'
            : NeedsExactCheck<A, Depth>
        : S extends { discriminator: infer D; spec: infer Arms }
          ? Depth['length'] extends 4
              ? never
              :
                    | NeedsDiscriminator<D, Depth>
                    | NeedsExactCheck<Arms[keyof Arms], [...Depth, 0]>
          : S extends { discriminator: infer D; cases: infer C }
            ? Depth['length'] extends 4
                ? never
                :
                      | 'cases'
                      | NeedsDiscriminator<D, Depth>
                      | NeedsExactCheck<ArmOfCases<C>, [...Depth, 0]>
            : never

/** The marker of a discriminator in the tuple form, or the path that the discriminator holds. */
type NeedsDiscriminator<D, Depth extends unknown[]> = D extends PathTuple
    ? 'tuple'
    : NeedsExactCheck<D, Depth>

/** The reason that a key cannot read an attribute whose own name holds a `.`. One text for the type and the run time. */
type DotIsPath = typeof dotIsPath

/**
 * A name that no option holds as a name or a path. An option that declares the whole name of a path
 * gets the reason: a key reads a name with a `.` as a path.
 */
type NoSuchName<E, N> = AtText<N> extends infer T extends string
    ? T extends (E extends unknown ? keyof E : never)
        ? ErrorMessage<`'${T}' is an attribute of the entity, and ${DotIsPath}`>
        : ErrorMessage<`'${T}' is no name or path of the entity`>
    : never

/**
 * The refusal of a component whose value can be absent. The builder throws where the value is absent
 * and the component holds no default, so each form of a component needs a record with a default.
 * The type is `never` where the value is always present.
 */
type AbsentValue<N, V> = undefined extends V
    ? ErrorMessage<`'${AtText<N> & string}' can be absent: write a record with a default`>
    : never

/**
 * The refusal of a component with no transform whose value can be absent or `null`. A `null` is a
 * value: a transform reads the `null`, and a default stands for an absent value only. A component
 * with no transform prints the stored value, and a `null` does not print.
 */
type AbsentOrNull<N, V> = [AbsentValue<N, V>] extends [never]
    ? NullValue<N, V>
    : AbsentValue<N, V>

/**
 * The refusal of a component with no transform whose value can be `null`. A default stands for an
 * absent value only, so a tag with a default meets this refusal and no other.
 */
type NullValue<N, V> = null extends V
    ? ErrorMessage<`'${AtText<N> & string}' can be null: write a record with a function that reads the null`>
    : never

/** What a name can be where the value is `V`: a value that can be absent or `null` needs a transform. */
type NameOfValue<E, N, V> = [V] extends [never]
    ? NoSuchName<E, N>
    : [AbsentOrNull<N, V>] extends [never]
      ? N
      : AbsentOrNull<N, V>

/** One component of a spec, against the options of the entity that its arm reads. */
type ValidateComponent<E, C> = C extends string
    ? NameOfValue<E, C, ValueOfKey<E, C>>
    : C extends { readonly at: infer P extends string | PathTuple }
      ? [ValueOfKey<E, P>] extends [never]
          ? NoSuchName<E, P>
          : C extends { readonly value: unknown }
            ? C extends { readonly default: unknown }
                ? {
                      readonly at: P
                      readonly value: (
                          key: Exclude<ValueOfKey<E, P>, undefined>,
                      ) => joinable
                      readonly default: C extends {
                          readonly value: (arg: infer A) => unknown
                      }
                          ? A
                          : never
                  }
                : [AbsentValue<P, ValueOfKey<E, P>>] extends [never]
                  ? {
                        readonly at: P
                        readonly value: (key: ValueOfKey<E, P>) => joinable
                    }
                  : AbsentValue<P, ValueOfKey<E, P>>
            : C extends { readonly default: unknown }
              ? [NullValue<P, ValueOfKey<E, P>>] extends [never]
                  ? {
                        readonly at: P
                        readonly default: Exclude<ValueOfKey<E, P>, undefined>
                    }
                  : NullValue<P, ValueOfKey<E, P>>
              : [AbsentOrNull<P, ValueOfKey<E, P>>] extends [never]
                ? { readonly at: P }
                : AbsentOrNull<P, ValueOfKey<E, P>>
      : C

/**
 * A spec against the options of the entity that it reads. A bare name is a key of one attribute,
 * which takes no transform and gives no key where the value is absent, so only a name that no option
 * holds is refused there. A name that can be absent is accepted on purpose: the key is sparse, and
 * the item that lacks the value is not in the index. A match needs a tag, and a record with a default
 * always gives a key, so the bare name is the only form of a sparse key on an attribute with no tag.
 */
type ValidateSpec<E, S> = S extends string
    ? [ValueOfKey<E, S>] extends [never]
        ? NoSuchName<E, S>
        : S
    : S extends readonly unknown[]
      ? { [I in keyof S]: ValidateComponent<E, S[I]> }
      : S extends { readonly at: infer P extends PathTuple }
        ? [ValueOfKey<E, P>] extends [never]
            ? NoSuchName<E, P>
            : S
        : S extends {
                discriminator: infer D extends string | PathTuple
                spec: infer Arms
            }
          ? ValidateMatchPaths<E, AtText<D>, Arms, D>
          : S extends {
                  discriminator: infer D extends string | PathTuple
                  cases: infer C
              }
            ? ValidateCasesMatch<E, AtText<D>, C, D>
            : S

/**
 * The options that can hold no value at the discriminator: an option that lacks the name, and an
 * option whose value can be `undefined`.
 */
type LacksValueAt<E, D> = E extends unknown
    ? [ValueHeldAt<E, D>] extends [never]
        ? E
        : undefined extends ValueHeldAt<E, D>
          ? E
          : never
    : never

/**
 * The discriminator of a match, as the caller wrote it. The run time selects the arm by the value at
 * the discriminator, and throws for an item that holds no value there. So each option that the match
 * reads holds a value at the discriminator, and a discriminator that can be absent is refused on its
 * own slot.
 */
type PresentRaw<E, D, Raw> = [LacksValueAt<E, D>] extends [never]
    ? Raw
    : Raw &
          ErrorMessage<`'${D & string}' can be absent, and a match selects its arm by the value of '${D & string}'`>

/** The refusal of a discriminator that can be absent, on the slot of the discriminator. */
type AbsentDiscriminator<D> = D &
    ErrorMessage<`'${D & string}' can be absent, and a match selects its arm by the value of '${D & string}'`>

/**
 * A match: the arms name the literals of the value at the discriminator and no other, and each arm
 * is a spec of the options that its literal selects.
 */
type ValidateMatchPaths<E, D extends string, Arms, Raw = D> = {
    discriminator: PresentRaw<E, D, Raw>
    spec: {
        [Literal in ValueOfKey<E, D> & PropertyKey]: Literal extends keyof Arms
            ? ValidateSpec<ExtractVariant<E, D, Literal>, Arms[Literal]>
            : ErrorMessage<`'${D}' has the literal '${Literal & string}', and this match has no arm for it`>
    }
} & {
    spec: {
        [Literal in Exclude<
            keyof Arms,
            ValueOfKey<E, D>
        > as Arms[Literal] extends null
            ? never
            : Literal]: ErrorMessage<`'${D}' never holds '${Literal & string}'`>
    }
} & DeadNullArms<D, Arms, ValueOfKey<E, D>>

/**
 * The refusal of an arm that the discriminator never holds. A literal that no option holds at the
 * discriminator selects no option, so the arm reads nothing. The message sits on the arm. An arm of
 * `null` cannot carry it: `null` meets the message at `never`, and the whole `spec` reduces. The
 * message then sits on the `spec` of the match. An arm that is a match is read against the options
 * that its literal selects.
 */
type DeadArms<E, S> = S extends {
    discriminator: infer D extends string
    spec: infer Arms
}
    ? DeadArmsOf<E, D, Arms, ValueOfKey<E, D>>
    : unknown

type DeadArmsOf<E, D extends string, Arms, Live> = {
    spec: {
        [Literal in Exclude<keyof Arms, Live> as Arms[Literal] extends null
            ? never
            : Literal]: ErrorMessage<`'${D}' never holds '${Literal & string}'`>
    } & {
        [Literal in keyof Arms & Live as Arms[Literal] extends {
            discriminator: string
        }
            ? Literal
            : never]: DeadArms<ExtractVariant<E, D, Literal>, Arms[Literal]>
    }
} & DeadNullArms<D, Arms, Live>

/**
 * The refusal of a dead arm of the value `null`, on the `spec` of the match: the message cannot sit
 * on the arm, because `null` meets the message at `never`.
 */
type DeadNullArms<D, Arms, Live> = [
    {
        [Literal in Exclude<keyof Arms, Live>]: Arms[Literal] extends null
            ? Literal
            : never
    }[Exclude<keyof Arms, Live>],
] extends [infer Dead]
    ? [Dead] extends [never]
        ? unknown
        : {
              spec: ErrorMessage<`'${D & string}' never holds '${Dead & string}'`>
          }
    : never

/** A key spec that is a match with the form `spec`. */
type SpecMatch<S> = S extends { discriminator: string; spec: unknown }
    ? S
    : never

/** The dead arms of each key spec of a schema. A schema with no such match pays one read of its specs. */
type ValidateDeadArms<Schema, E> = string extends keyof Schema
    ? unknown
    : [SpecMatch<Schema[keyof Schema]>] extends [never]
      ? unknown
      : { [K in keyof Schema]: DeadArms<E, Schema[K]> }

type ArmOfCases<C> = C extends readonly (readonly [unknown, infer Branch])[]
    ? Branch
    : never

type LiteralOfCases<C> = C extends readonly (readonly [
    infer Literals extends readonly unknown[],
    unknown,
])[]
    ? Literals[number] & PropertyKey
    : never

type ArmOfLiteral<C, L> = C extends readonly unknown[]
    ? C[number] extends infer Case
        ? Case extends readonly [
              infer Literals extends readonly unknown[],
              infer Branch,
          ]
            ? L extends Literals[number]
                ? Branch
                : never
            : never
        : never
    : never

/**
 * A match that groups literals, as the match of one arm for each literal. Each case names its
 * literals once, so the two forms are one function from a literal to an arm.
 * The constraint is shallow, so an arm below the first match is inferred as a readonly tuple. The
 * list of components that the types of a key read is mutable, so the arm is made mutable here.
 */
type ExpandSpec<S> = S extends readonly unknown[]
    ? JoinSpec<DeepMutable<S>>
    : S extends { readonly at: infer A extends PathTuple }
      ? JoinPath<A>
      : S extends { discriminator: infer D; cases: infer C }
        ? {
              discriminator: AtText<D>
              spec: {
                  [L in LiteralOfCases<C>]: ExpandSpec<ArmOfLiteral<C, L>>
              }
          }
        : S extends { discriminator: infer D; spec: infer Arms }
          ? {
                discriminator: AtText<D>
                spec: { [L in keyof Arms]: ExpandSpec<Arms[L]> }
            }
          : S

/** The schema with each grouped match written as a match of one arm for each literal. A schema with no group is unchanged. */
type ExpandCases<Schema> = string extends keyof Schema
    ? Schema
    : [
            Extract<NeedsExactCheck<Schema[keyof Schema]>, 'cases' | 'tuple'>,
        ] extends [never]
      ? Schema
      : {
            [K in keyof Schema]: ExpandSpec<Schema[K]>
        }

/** Whether each option holds the name or the path. */
type HeldByEach<E, P extends string> = false extends (
    E extends unknown
        ? [ValueOfKey<E, P>] extends [never]
            ? false
            : true
        : never
)
    ? false
    : true

/**
 * The arm of a case, against the options that the literals of the case select. Where the case
 * selects more than one option, each option holds each name that the arm reads: an arm is one spec
 * for all of them.
 */
type ValidateGroupArm<E, Arm> = IsUnion<E> extends false
    ? ValidateSpec<E, Arm>
    : Arm extends string
      ? HeldByEach<E, Arm> extends true
          ? ValidateSpec<E, Arm>
          : ErrorMessage<`'${Arm}' is not held by each option of this case`>
      : Arm extends readonly unknown[]
        ? {
              [I in keyof Arm]: NameOfComponent<Arm[I]> extends infer N extends
                  string
                  ? [N] extends [never]
                      ? ValidateComponent<E, Arm[I]>
                      : HeldByEach<E, N> extends true
                        ? ValidateComponent<E, Arm[I]>
                        : ErrorMessage<`'${N}' is not held by each option of this case`>
                  : never
          }
        : ValidateSpec<E, Arm>

/** The name or the path that a component reads. */
type NameOfComponent<C> = C extends string
    ? C
    : C extends { readonly at: infer P extends string | PathTuple }
      ? AtText<P>
      : never

/** One case of a match, against the options that the match reads: the literals it names, then its arm. */
type ValidateCases<E, D extends string, C, Seen = never> = C extends readonly [
    readonly [infer Literals extends readonly unknown[], infer Branch],
    ...infer Rest,
]
    ? [
          [
              {
                  [I in keyof Literals]: Literals[I] extends Seen
                      ? ErrorMessage<`'${D}' has the literal '${Literals[I] & (string | number)}' in two cases`>
                      : Literals[I] extends ValueOfKey<E, D>
                        ? Literals[I]
                        : ErrorMessage<`'${D}' never holds '${Literals[I] & (string | number)}'`>
              },
              ValidateGroupArm<ExtractVariant<E, D, Literals[number]>, Branch>,
          ],
          ...ValidateCases<E, D, Rest, Seen | Literals[number]>,
      ]
    : C

/**
 * A match that groups literals: the literals of each case are literals of the value at the
 * discriminator, no case repeats a literal, the cases cover each literal, and each arm is a spec of
 * the options that its literals select.
 */
type ValidateCasesMatch<E, D extends string, C, Raw = D> = {
    discriminator: [
        Exclude<ValueOfKey<E, D> & PropertyKey, LiteralOfCases<C>>,
    ] extends [never]
        ? PresentRaw<E, D, Raw>
        : ErrorMessage<`'${D}' has the literal '${Exclude<ValueOfKey<E, D> & PropertyKey, LiteralOfCases<C>> & (string | number)}', and no case names it`>
    cases: ValidateCases<E, D, C>
}

/**
 * The member that an attribute is stored as. A union of members is each member.
 */
type MemberOf<A> = A extends unknown
    ? {
          [M in AttributeName]: [A] extends [{ readonly [K in M]: unknown }]
              ? M
              : never
      }[AttributeName]
    : never

/** The members that DynamoDB stores a key attribute as. */
type KeyMember = 'S' | 'N' | 'B'

/**
 * The member that `native` writes for a value: a string is `S`, a number or a `bigint` is `N`, and a
 * `Uint8Array` is `B`. A value of two of these types gives two members, and a value of any other type gives none.
 */
type NativeMember<V> = [NonNullable<V>] extends [never]
    ? never
    : [NonNullable<V>] extends [string | number | bigint | Uint8Array]
      ? NonNullable<V> extends infer Held
          ? Held extends string
              ? 'S'
              : Held extends number | bigint
                ? 'N'
                : 'B'
          : never
      : never

/**
 * The member that the codec writes at a top-level field, over the options of a tagged codec. `NULL`
 * is the member of a value that gives no key, so it is no member of a key.
 */
type CodecMember<Enc, Name extends string> = Enc extends unknown
    ? Exclude<MemberOf<PropOf<Enc, Name>>, 'NULL'>
    : never

/**
 * The frontier at the root of an item: one member per variant of a tagged codec, or the one member
 * of the spec. The rest of the item names no path.
 */
type RootFrontier<CodecSpec> = IsVariantSpec<CodecSpec> extends true
    ? VariantsOf<CodecSpec> extends infer V
        ? V extends unknown
            ? {
                  readonly spec: V
                  readonly rest: undefined
                  readonly t: unknown
              }
            : never
        : never
    : {
          readonly spec: CodecSpec
          readonly rest: undefined
          readonly t: unknown
      }

/**
 * The codec that the frontier holds at a path. The walk is the frontier walk of `at`: `CodecAt` reads
 * the field, and `ChildAt` goes below it through each presence mark and each union. It enters an
 * `object`, a union of objects, and a field under `optional`, `undefinable` or `fill`. A frontier of
 * `unknown` is a frontier that the type does not know, and the walk gives `unknown` below `refine`,
 * `legacy`, `held`, `nullable`, a leaf, a `ref`, a union with a leaf option and the open rest of the
 * item. `at` walks below `nullable`, a `ref`, a union with a leaf option and the open rest at run
 * time, because a `ref` resolves in term frames that the frontier does not hold.
 */
type CodecAtPath<
    F,
    Path extends string,
> = Path extends `${infer Head}.${infer Tail}`
    ? CodecAtPath<ChildAt<F, Head>, Tail>
    : CodecAt<F, Path>

/**
 * The member that the codec writes at a path: the member of the field at the path, over every
 * variant that declares it. `never` where the codec has no field at the path.
 */
type CodecMemberAtPath<CodecSpec, Path extends string> = CodecAtPath<
    RootFrontier<CodecSpec>,
    Path
> extends infer Found
    ? [Found] extends [never]
        ? never
        : unknown extends Found
          ? never
          : Exclude<MemberOf<AttributeOf<Found>>, 'NULL'>
    : never

/**
 * The member that a key of one attribute takes. A key of an entry with a codec takes the member
 * that the codec writes for that field, or at that path. A key of an entry with no codec takes the
 * member that `native` writes for the value. A top-level name that the codec does not declare takes
 * the second rule.
 */
type MemberOfName<E, Enc, CodecSpec, Name extends string> = [Enc] extends [
    never,
]
    ? NativeMember<ValueOfKey<E, Name>>
    : Name extends `${string}.${string}`
      ? CodecMemberAtPath<CodecSpec, Name>
      : [CodecMember<Enc, Name>] extends [never]
        ? NativeMember<ValueOfKey<E, Name>>
        : CodecMember<Enc, Name>

/** The attributes that a key spec gives as the key itself: a bare name, at any depth of a match. */
type KeyLeaves<Spec> = string extends Spec
    ? never
    : Spec extends string
      ? Spec
      : Spec extends readonly unknown[]
        ? never
        : Spec extends { readonly at: infer A extends PathTuple }
          ? AtText<A>
          : Spec extends { spec: infer Arms }
            ? KeyLeaves<Arms[keyof Arms]>
            : Spec extends { cases: infer C }
              ? KeyLeaves<ArmOfCases<C>>
              : never

/** The arms of a key spec that are a list of components, at any depth of a match. */
type KeyListArms<Spec> = string extends Spec
    ? never
    : Spec extends string
      ? never
      : Spec extends readonly unknown[]
        ? 'S'
        : Spec extends { spec: infer Arms }
          ? KeyListArms<Arms[keyof Arms]>
          : Spec extends { cases: infer C }
            ? KeyListArms<ArmOfCases<C>>
            : never

/**
 * The members that the arms of a key spec give. A list of components prints one string, so it is
 * `S`, with a codec or without one.
 */
type KeyMembers<E, Enc, CodecSpec, Spec> =
    | KeyListArms<Spec>
    | (KeyLeaves<Spec> extends infer N
          ? N extends string
              ? MemberOfName<E, Enc, CodecSpec, N>
              : never
          : never)

/**
 * One attribute that is a key, against its member. A key attribute of DynamoDB is `S`, `N` or `B`,
 * so an attribute of any other member cannot be a key. A key
 * attribute has one type, so the arms of one key give one member. The refusal names the key and the
 * attribute and holds no value. A name that no option holds has no member, and {@link NoSuchName}
 * refuses that name on the same slot. This type adds no second refusal there: the name does not
 * break the rule of a member.
 */
type ValidateLeaf<
    E,
    Enc,
    CodecSpec,
    KeyName extends string,
    Name extends string,
    All,
> = [MemberOfName<E, Enc, CodecSpec, Name>] extends [infer Own]
    ? [Own] extends [never]
        ? [ValueOfKey<E, Name>] extends [never]
            ? Name
            : // an entry with no codec has no frontier of the type: the value itself is none of the three
              [Enc] extends [never]
              ? ErrorMessage<NoKeyMember<KeyName, Name>>
              : Name extends `${string}.${string}`
                ? ErrorMessage<NoPathMember<KeyName, Name>>
                : ErrorMessage<NoKeyMember<KeyName, Name>>
        : [Exclude<Own, KeyMember>] extends [never]
          ? IsUnion<Own> extends true
              ? ErrorMessage<`[tableEntry] '${KeyName}' is built from '${Name}', which is stored as more than one type. A key attribute has one type`>
              : IsUnion<All> extends true
                ? ErrorMessage<`[tableEntry] '${KeyName}' takes '${Name}' as ${Own & string}, and another arm of '${KeyName}' takes another type. A key attribute has one type, so the arms of a key give one member`>
                : Name
          : ErrorMessage<NoKeyMember<KeyName, Name>>
    : never

/** The text of the refusal of an attribute that is stored as none of `S`, `N` and `B`. */
type NoKeyMember<
    KeyName extends string,
    Name extends string,
> = `[tableEntry] '${KeyName}' is built from '${Name}', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B`

/**
 * The causes that the type gives no member for a path. The codec has no field at the path, or the
 * frontier of the type does not know the codec there. The type does not see below nullable, a ref,
 * a union with a leaf option, or the open rest of the item, and `at` walks below each of them.
 */
type NoPathCauses =
    'The codec has no field there, or the type does not see below nullable, a ref, a union with a leaf option, or the open rest of the item'

/**
 * The text of the refusal of a path whose member the type cannot give. The instruction comes before
 * the causes, because the compiler cuts the print of a long type.
 */
type NoPathMember<
    KeyName extends string,
    Name extends string,
> = `[tableEntry] '${KeyName}' is built from '${Name}', and the type gives no member for that path. Address the attribute itself, or a path that the type enters. ${NoPathCauses}`

/** The text of the refusal of a component at a path that the codec cannot address. */
type NoPathComponent<Name extends string> =
    `[tableEntry] '${Name}' is a component, and the codec cannot address that path. Address the attribute itself, or a path that the type enters. ${NoPathCauses}`

/** A key spec against the members of its attributes. A list of components is `S` and joins the members of the arms. */
type ValidateKeyCarrier<
    E,
    Enc,
    CodecSpec,
    KeyName extends string,
    Spec,
    All = KeyMembers<E, Enc, CodecSpec, Spec>,
> = Spec extends string
    ? ValidateLeaf<E, Enc, CodecSpec, KeyName, Spec, All>
    : Spec extends readonly unknown[]
      ? Spec
      : Spec extends { readonly at: infer A extends PathTuple }
        ? [ValidateLeaf<E, Enc, CodecSpec, KeyName, JoinPath<A>, All>] extends [
              JoinPath<A>,
          ]
            ? Spec
            : ValidateLeaf<E, Enc, CodecSpec, KeyName, JoinPath<A>, All>
        : Spec extends { discriminator: infer D; spec: infer Arms }
          ? {
                discriminator: D
                spec: {
                    [L in keyof Arms]: ValidateKeyCarrier<
                        E,
                        Enc,
                        CodecSpec,
                        KeyName,
                        Arms[L],
                        All
                    >
                }
            }
          : Spec extends { discriminator: infer D; cases: infer C }
            ? {
                  discriminator: D
                  cases: {
                      [I in keyof C]: C[I] extends readonly [
                          infer Literals,
                          infer Branch,
                      ]
                          ? [
                                Literals,
                                ValidateKeyCarrier<
                                    E,
                                    Enc,
                                    CodecSpec,
                                    KeyName,
                                    Branch,
                                    All
                                >,
                            ]
                          : C[I]
                  }
              }
            : Spec

/**
 * The refusal of a key name that the codec declares. The codec writes no key name: the model derives
 * the item for a codec whose write holds no key name (`write_row`), because the key is written over
 * a field of that name and removed before a read. The refusal lands on the key. A codec of variants
 * states the names that every variant states, and an open entry states none.
 */
type ValidateKeyNames<Schema, CodecSpec, CodecRest> =
    string extends keyof Schema
        ? unknown
        : [CodecSpec] extends [undefined]
          ? unknown
          : string extends keyof EncodedAttributes<CodecSpec, CodecRest>
            ? unknown // an open entry states no name that can be found
            : {
                  [K in keyof Schema]: K extends keyof EncodedAttributes<
                      CodecSpec,
                      CodecRest
                  >
                      ? ErrorMessage<`[tableEntry] '${K & string}' is a key of the schema and a field of the codec. The codec writes no key name, because the item holds each key name once. Rename the key or the field`>
                      : unknown
              }

/**
 * Reads each key of one attribute against the member that the attribute is stored as. A boolean, an
 * object, a list, and an attribute that holds a string and a number are each refused on the
 * attribute that is wrong, and so are the arms of a match that give `S` in one arm and `N` in
 * another. Short-circuits to `unknown` when the schema holds no attribute as a key, so a schema of
 * lists pays nothing.
 */
type ValidateCarriers<Schema, E, CodecSpec, CodecRest> =
    string extends keyof Schema
        ? unknown
        : [KeyLeaves<Schema[keyof Schema]>] extends [never]
          ? unknown
          : CodecRefused<E, CodecSpec> extends true
            ? unknown
            : {
                  [K in keyof Schema]: ValidateKeyCarrier<
                      E,
                      [CodecSpec] extends [undefined]
                          ? never
                          : EncodedAttributes<CodecSpec, CodecRest>,
                      CodecSpec,
                      K & string,
                      Schema[K]
                  >
              }

/**
 * Reads each path that a schema holds against the entity. A wrong path, a path that no option
 * holds, a transform whose parameter does not fit the value, a path whose value can be absent, and a
 * match that lacks a literal are each refused on the element that is wrong. A schema with no path
 * reads only the dead arms of its matches with the form `spec`, and a schema with no such match
 * pays one read of its specs.
 */
type ValidatePaths<Schema, E> = string extends keyof Schema // the constraint, before a schema is inferred
    ? unknown
    : [NeedsExactCheck<Schema[keyof Schema]>] extends [never]
      ? ValidateDeadArms<Schema, E>
      : { [K in keyof Schema]: ValidateSpec<E, Schema[K]> }

/**
 * The name of a component. The constraint on `A` matters: a string has a method `at`, so a bare name
 * matches `{ at: unknown }` and only a property of the type of a name is the name.
 */
type extractHeadOrPass<T> = T extends {
    readonly at: infer A extends PropertyKey
}
    ? A
    : T

/**
 * A key spec that is not discriminated: a list of components, one attribute name, or nothing.
 *
 * Checked against the attributes the entity *states*. An entity carrying a string index signature
 * states none that can be found: `keyof ({ id: string } & { [key: string]: unknown })` is
 * `string | number`, because a literal unioned with `string` is `string` — so `'id'` is gone before
 * any filtering can see it, in `keyof` and in a homomorphic mapped type alike. Nothing can be
 * recovered from such an entity, which is why the way through is to name the closed part: see the
 * second type argument to {@link tableEntry}.
 */
/** A whole spec that reads one path: a record with `at`, and no tag, no transform and no default. */
type WholePath = {
    readonly at: PathTuple
    readonly tag?: never
    readonly value?: never
    readonly default?: never
}

type FullKeySpecSimple<Entity> =
    | NonEmptyArray<InputSpec<MergeIntersectionObject<Entity>>>
    | (keyof Entity & string)
    | AnyPath
    | WholePath
    | null

/**
 * The attributes that a match can read. Below a match, an attribute that the variant holds as one
 * literal has nothing to select, and an attribute that selected an arm above is used.
 */
type OpenKeys<E, Used extends PropertyKey> = {
    [K in Exclude<keyof E, Used>]: [Used] extends [never]
        ? K
        : IsUnion<E[K]> extends true
          ? K
          : never
}[Exclude<keyof E, Used>]

/**
 * A match: a discriminator and one arm for each literal of the attribute. An arm reads only the
 * variant that its literal selects, and is a key spec of that variant, so an arm can be a match
 * on an attribute that only that variant has. `Used` holds the discriminators above the match: an
 * attribute that already selected an arm selects nothing again.
 */
type DiscriminatedSchema<Entity, E, Used extends PropertyKey = never> = {
    [key in OpenKeys<E, Used>]: Exclude<E[key], undefined> extends PropertyKey
        ? {
              discriminator: undefined extends E[key]
                  ? AbsentDiscriminator<key>
                  : key
              cases?: never
              spec: {
                  [val in Exclude<E[key], undefined>]: NestedKeySpec<
                      ExtractVariant<Entity, key, val>,
                      Used | key
                  >
              }
          }
        : never
}[OpenKeys<E, Used>]

/**
 * A match on a path: the discriminator is a path below the top level. The constraint is shallow:
 * each arm is a loose spec, and {@link ValidatePaths} reads the literals of the value at the path,
 * the arms against the options that each literal selects, and the names that each arm reads.
 */
type PathMatch = {
    discriminator: AnyPath
    spec: { [literal: string]: LooseArm }
    cases?: never
}

/** A match on a path in the tuple form, with the arms in the form `spec`. */
type PathTupleMatch = {
    discriminator: PathTuple
    spec: { [literal: string]: LooseArm }
    cases?: never
}

/**
 * A match that groups literals: each case is a list of literals and the arm that they share. The
 * constraint is shallow for the same reason: {@link ValidatePaths} reads the cases.
 */
type CasesMatch = {
    discriminator: string | PathTuple
    spec?: ErrorMessage<'a match holds spec or cases, not both'>
    cases: [[string | number, ...(string | number)[]], LooseArm][]
}

type LooseArm =
    | (string | { readonly at: string | PathTuple })[]
    | string
    | WholePath
    | null
    | {
          discriminator: string | PathTuple
          spec: { [literal: string]: unknown }
      }
    | { discriminator: string | PathTuple; cases: unknown[] }

type NestedKeySpec<Entity, Used extends PropertyKey> =
    | FullKeySpecSimple<Entity>
    | DiscriminatedSchema<Entity, MergeIntersectionObject<Entity>, Used>
    | PathMatch
    | PathTupleMatch
    | CasesMatch

type FullKeySpec<Entity> =
    | FullKeySpecSimple<Entity>
    | DiscriminatedSchema<Entity, MergeIntersectionObject<Entity>>
    | PathMatch
    | PathTupleMatch
    | CasesMatch

type RotoriseErrorKind = 'refused'

export class RotoriseError extends Error {
    /**
     * What kind of refusal this is. `refused` is the one kind of a refusal at construction and of a
     * broken call. The refusal of a key is a `CodecError` value, and it has the kinds `key`,
     * `separator`, `decided` and `rewrite`.
     */
    readonly kind: RotoriseErrorKind

    constructor(
        message: string,
        kind: RotoriseErrorKind = 'refused',
        options?: ErrorOptions,
    ) {
        super(message, options)
        this.name = 'RotoriseError'
        this.kind = kind
    }
}

// Runtime implementation uses `as never` casts because the generic types are
// too complex for TS to verify at the value level. The type-level types
// (CompositeKeyStringBuilder, TableEntryImpl, etc.) state what the call accepts, and a call that
// casts around them is outside the contract.

/**
 * Answers every property with itself, so `infer` can be walked at the type level.
 *
 * Read through `typeof` and never at runtime — which is also why it answers `then` like anything
 * else. A callable target with a callable `then` is a *thenable*, so awaiting this hangs; carving
 * `then` out would fix that and cost an attribute name mid-walk, which is the worse trade for a
 * value nothing reads at runtime in the first place. Do not await it.
 */
const chainableNoOpProxy: unknown = new Proxy(() => chainableNoOpProxy, {
    get: () => chainableNoOpProxy,
})

/**
 * The reason that a key cannot read an attribute whose own name holds a `.`. DynamoDB reads a `.` in
 * a name of an expression as a path separator, so a name with a `.` in a key is a path. The type and
 * the refusal at construction state this one text.
 */
const dotIsPath =
    'a `.` in a key name is a path separator, as in DynamoDB, so a key cannot read an attribute whose own name holds a `.`' as const

/**
 * The segments of a key path in the dotted text: the document path of {@link parsePath}, without a
 * position, because a key does not read into a list. A path that `parsePath` refuses, a position,
 * and the empty path are refused. The text is an input of this step only: the entry reads each
 * path once, where it reads its schema, and the run time holds the segments.
 */
const pathSegments = (path: string): string[] => {
    const refused = () =>
        new RotoriseError(
            `'${path}' is no key path: a key path joins names with '.', and holds no empty name and no position`,
        )
    let read: readonly Segment[]
    try {
        read = parsePath(path)
    } catch (cause) {
        if (cause instanceof CodecError) throw refused()
        throw cause
    }
    const names = read.filter(
        (segment): segment is string => typeof segment === 'string',
    )
    if (names.length === 0 || names.length !== read.length) throw refused()
    return names
}

/**
 * A path of a key: the names from the top level down. A name is a path of one name. The run time
 * holds a path as the list of its names, and joins the names with a `.` in a message only: a name
 * that holds a `.` joins to the text of a path of two names, so the text is no identity.
 */
type Path = readonly string[]

const isNames = (value: unknown): value is Path =>
    Array.isArray(value) && value.every((name) => typeof name === 'string')

/**
 * The paths that the schemas hold, one list for each distinct path. A set or a map of the paths of
 * a schema keys by the list, so two equal paths are one list. A path that a caller gives is no
 * entry of the table: the caller owns the text, and `samePath` compares the names.
 */
const heldPaths = new Map<string, Path>()

/** The one list of a path of the schema. The text of the table is the list of the names, which is injective. */
const pathOf = (names: Path): Path => {
    const key = JSON.stringify(names)
    const held = heldPaths.get(key)
    if (held !== undefined) return held
    // a copy, so a caller that keeps the list it gave cannot change the path of the table
    const copy = [...names]
    heldPaths.set(key, copy)
    return copy
}

/** The text of a path for a message: the names joined with a `.`. The text names a path and is no identity. */
const shown = (path: Path): string => path.join('.')

/** The text of the value that a component names, for a message. */
const shownAt = (at: unknown): string => (isNames(at) ? shown(at) : String(at))

/** Whether two paths have the same names. */
const samePath = (a: Path, b: Path): boolean =>
    a.length === b.length && a.every((name, at) => name === b[at])

/** How a key name reads a value at a carrier: an item reads one way, and the given item of an update reads another. */
type KeyNameReader = (
    attributes: Readonly<Record<string, unknown>>,
    path: Path,
) => unknown

/**
 * The value of a path at an item. An item is a document. The path reads into objects, one own
 * property for each name, and a missing name gives `undefined`.
 */
const walk = (attributes: object, segments: readonly string[]): unknown => {
    let current: unknown = attributes
    for (const segment of segments) {
        if (
            typeof current !== 'object' ||
            current === null ||
            !Object.hasOwn(current, segment)
        ) {
            return undefined
        }
        current = (current as Record<string, unknown>)[segment]
    }
    return current
}

const valueAt: KeyNameReader = walk

/** The text of a path of the schema as a flat name, held for each list. */
const flatTexts = new WeakMap<Path, string>()
const flatOf = (path: Path): string => {
    const held = flatTexts.get(path)
    if (held !== undefined) return held
    const text = shown(path)
    flatTexts.set(path, text)
    return text
}

/**
 * The value of a key name at the given item of an update. The given item is `{ ...decided, ...changed }`,
 * and a change is a map from a written path to a value: the entry of the change at the flat name
 * comes first, then the walk into a written object. A name above a written path reads no value.
 */
const givenFrom =
    (read: KeyNameReader): KeyNameReader =>
    (attributes, path) => {
        const flat = flatOf(path)
        return Object.hasOwn(attributes, flat)
            ? attributes[flat]
            : read(attributes, path)
    }

/**
 * What a component of a list prints for the attributes: the model's `Option Comp`. A component with
 * a transform prints where its value is not `undefined`. Any other component prints where its value
 * is not `undefined`, `null` or `''`. A default stands for `undefined` only, so a `null` is a value:
 * the transform reads it, and a plain component refuses it. The component that prints gives its
 * attribute, its tag, its transform and its value, and the component that does not gives `undefined`.
 */
type Part = {
    readonly path: Path
    readonly tag: string | false | undefined
    readonly shape: ((value: never) => unknown) | undefined
    readonly value: unknown
}

/**
 * A component of a key spec in one form: a name, or a record that holds the name at `at`. A name
 * that is a number is the text of the number. A value that names no attribute gives `undefined`:
 * `checkComponents` refuses such a value before a reader runs, and `componentsOf` skips it.
 */
type Component = {
    readonly at: Path
    readonly tag?: string | false
    readonly value?: (value: never) => unknown
    readonly default?: unknown
}

const componentOf = (component: unknown): Component | undefined => {
    if (typeof component !== 'object' || component === null) return undefined
    // an object reads as a record of unknown values, and the checker gives `object` no index (TS2339 on `{}`)
    const record = component as Record<string, unknown>
    const { at } = record
    // the test narrows the local `at` and not `record.at`, so the record is no Component for the checker (TS2741).
    if (Array.isArray(at)) return record as Component
    return undefined
}

const partOf = (
    component: unknown,
    attributes: Record<string, unknown>,
    read: KeyNameReader,
): Part | undefined => {
    const named = componentOf(component)
    if (named === undefined) return undefined
    const { at: path, tag, value: shape, default: Default } = named
    const found = read(attributes, path)
    const value = found === undefined ? Default : found
    const prints =
        shape === undefined
            ? value !== undefined && value !== null && value !== ''
            : value !== undefined
    if (!prints) return undefined
    return { path, tag, shape, value }
}

/** The parts of a list of components, in order: `Leaf.parts`. */
const parts = (
    components: readonly unknown[],
    attributes: Record<string, unknown>,
    read: KeyNameReader,
): (Part | undefined)[] =>
    components.map((component) => partOf(component, attributes, read))

const componentName = (component: unknown): string =>
    shownAt(componentOf(component)?.at ?? component)

/**
 * What a key spec gives at the attributes: the model's `Arm`. A list of components is a `leaf`. A
 * `null` gives no key. A name is an `attr`, and a path or a name is read from the attributes. A match
 * selects an arm by the value of its discriminator, and the arm can be a match. A discriminator with
 * no value, or a value that names no arm, is `missing`. The arm is read as an own property, so a
 * literal that names a property of the prototype names no arm.
 */
type Arm =
    | { readonly kind: 'leaf'; readonly components: readonly unknown[] }
    | { readonly kind: 'null' }
    | { readonly kind: 'attr'; readonly name: Path }
    | {
          readonly kind: 'missing'
          readonly discriminator: Path
          readonly named: boolean
      }

/** A whole spec that reads one path: the entry wrote each name and each path of the spec as a record with `at`. */
const isWhole = (value: unknown): value is { readonly at: Path } =>
    typeof value === 'object' &&
    value !== null &&
    !Array.isArray(value) &&
    Array.isArray((value as { at?: unknown }).at)

/** Whether an attribute holds a value. A `null` is no value, as the model reads an item. */
const isValue = (value: unknown): boolean =>
    value !== undefined && value !== null

const select = (
    spec: unknown,
    attributes: Record<string, unknown>,
    read: KeyNameReader,
): Arm => {
    let arm = spec
    while (isMatch(arm)) {
        const discriminator = arm.discriminator
        const literal = read(attributes, discriminator)
        // a `null` value is no value: it selects no arm
        if (!isValue(literal))
            return { kind: 'missing', discriminator, named: false }
        arm = Object.hasOwn(arm.spec, String(literal))
            ? arm.spec[String(literal)]
            : undefined
        if (arm === undefined)
            return { kind: 'missing', discriminator, named: true }
    }
    if (arm === null) return { kind: 'null' }
    if (Array.isArray(arm)) return { kind: 'leaf', components: arm }
    if (isWhole(arm)) return { kind: 'attr', name: arm.at }
    throw new RotoriseError('a whole spec holds no path')
}

/** The name that a component prints: the name of an attribute, or the last name of a path. */
const printedName = (path: Path): string => (path.at(-1) ?? '').toUpperCase()

/** Whether the names of the first path begin the names of the second. */
const isPrefix = (
    above: readonly string[],
    below: readonly string[],
): boolean =>
    above.length <= below.length &&
    above.every((name, at) => name === below[at])

/**
 * Two key paths are related when one is the other, or one is a prefix of the other at a name. A
 * write to a path changes each key that reads a related path.
 */
const related = (a: Path, b: Path): boolean => {
    const first = a
    const second = b
    return isPrefix(first, second) || isPrefix(second, first)
}

/** Whether an item that holds these paths holds the path: it holds the path, or a path above it. */
const holdsPath = (path: Path, held: Iterable<Path>): boolean => {
    const names = path
    for (const above of held) if (isPrefix(above, names)) return true
    return false
}

const relatedToAny = (path: Path, names: Iterable<Path>): boolean => {
    for (const name of names) if (related(path, name)) return true
    return false
}

/** The attribute that a component enters: the first name of its path. A decided attribute is an attribute. */
const decidedName = (component: Path): string => component[0] ?? ''

/** The paths of the names that a caller gave, held up to a bound: a name past the bound parses on each call. */
const namedPaths = new Map<string, Path>()
const namedPathBound = 256

/**
 * The path of a name that a change or an item holds. A change names a path in the dotted text,
 * so a name with a `.` is a path of more than one name, and a name that is no key path is a path of
 * one name. The path is no entry of the table of the schema: a caller owns the text.
 */
const pathOfName = (name: string): Path => {
    const held = namedPaths.get(name)
    if (held !== undefined) return held
    const read = parsePathResult(name)
    const path =
        read instanceof CodecError || read.length === 0 || !isNames(read)
            ? [name]
            : read
    if (namedPaths.size < namedPathBound) namedPaths.set(name, path)
    return path
}

/**
 * The properties of a component record. A name that is no property of the record is a typo, and the
 * run time would read it as an absent tag or an absent function.
 */
const componentPropertyNames = ['at', 'tag', 'value', 'default'] as const
const componentProperties: ReadonlySet<string> = new Set(componentPropertyNames)

/**
 * Refuses each component of a schema that is no name and no record, and each tag that cannot print
 * as one segment, once, where the schema is read. The type refuses the same, so a call that reaches
 * this refusal casts around the type. An array holds no component: `Array.prototype.at` is a
 * function, so the reader would find no name and give a message that names no cause.
 */
const checkComponents = (
    schema: Record<string, unknown>,
    separator: string,
): void => {
    const refuse: (key: string, reason: string) => never = (key, reason) => {
        throw new RotoriseError(`'${key}': ${reason}`)
    }
    const list = (key: string, components: readonly unknown[]): void => {
        for (const component of components) {
            if (typeof component === 'string' || typeof component === 'number')
                continue
            if (
                typeof component !== 'object' ||
                component === null ||
                Array.isArray(component)
            ) {
                refuse(
                    key,
                    "a component is a name or a record { at, tag, value, default }, and an array is neither. Write { at: 'name', tag: 'TAG', value: (v) => v } in place of ['name', ...]",
                )
            }
            const record = component as Record<string, unknown>
            for (const property of Object.keys(record)) {
                if (!componentProperties.has(property)) {
                    refuse(
                        key,
                        `a component record holds at, tag, value and default, and no '${property}'`,
                    )
                }
            }
            const { at, tag, value } = record
            if (!isNames(at)) {
                refuse(key, 'a component record names its attribute at `at`')
            }
            if (tag !== undefined && tag !== false) {
                if (typeof tag !== 'string' || tag === '') {
                    refuse(
                        key,
                        `the tag of ${shownAt(at)} is a non-empty text, or false for no tag`,
                    )
                }
                if (tag.includes(separator)) {
                    refuse(
                        key,
                        `the tag of ${shownAt(at)} holds the separator '${separator}', and a segment that holds it reads back as two`,
                    )
                }
            }
            if (value !== undefined && typeof value !== 'function') {
                refuse(key, `the value of ${shownAt(at)} is a function`)
            }
        }
    }
    const walk = (key: string, spec: unknown): void => {
        if (Array.isArray(spec)) list(key, spec)
        else if (isMatch(spec))
            for (const arm of Object.values(spec.spec)) walk(key, arm)
    }
    for (const [key, spec] of Object.entries(schema)) walk(key, spec)
}

/** A match that groups literals: a discriminator and a list of cases. */
const holdsCases = (
    value: unknown,
): value is { discriminator: PropertyKey; cases?: unknown; spec?: unknown } =>
    typeof value === 'object' &&
    value !== null &&
    !Array.isArray(value) &&
    'discriminator' in value &&
    'cases' in value

/**
 * Writes each grouped match of a key spec as a match of one arm for each literal, at each level.
 * A spec that holds no group stays the same object. The refusals name the discriminator and the
 * literal, which are part of the spec and not values of an item.
 */
const expandCases = (spec: unknown): unknown => {
    if (!holdsCases(spec)) {
        if (!isMatch(spec)) return spec
        const arms = Object.entries(spec.spec)
        const expanded = arms.map(
            ([literal, arm]) => [literal, expandCases(arm)] as const,
        )
        return expanded.every(([, arm], i) => arm === arms[i]?.[1])
            ? spec
            : { ...spec, spec: Object.fromEntries(expanded) }
    }
    const name = shownAt(spec.discriminator)
    if ('spec' in spec) {
        throw new RotoriseError(
            `Match on ${name} holds both spec and cases: write one`,
        )
    }
    if (!Array.isArray(spec.cases)) {
        throw new RotoriseError(`Match on ${name}: cases is no list of cases`)
    }
    const arms = new Map<string, unknown>()
    for (const entry of spec.cases) {
        const [literals, arm] = Array.isArray(entry) ? entry : []
        if (!Array.isArray(literals) || literals.length === 0) {
            throw new RotoriseError(
                `Match on ${name}: a case names no literal, or is no pair of literals and an arm`,
            )
        }
        for (const literal of literals) {
            if (typeof literal !== 'string' && typeof literal !== 'number') {
                throw new RotoriseError(
                    `Match on ${name}: a literal is a string or a number`,
                )
            }
            if (arms.has(String(literal))) {
                throw new RotoriseError(
                    `Match on ${name}: the literal ${String(literal)} is in two cases`,
                )
            }
            arms.set(String(literal), expandCases(arm))
        }
    }
    // `fromEntries` defines each property, so a literal such as `__proto__` is a key like any other
    return { discriminator: spec.discriminator, spec: Object.fromEntries(arms) }
}

/**
 * The path in the tuple form. A path has two names or more, because one name is an attribute, and
 * an attribute is written as a string. A name has a character. The refusal names the key and the
 * place, and never a value of an item.
 */
const pathOfTuple = (key: string, place: string, path: unknown): Path => {
    const refuse = (reason: string): never => {
        throw new RotoriseError(
            `'${key}': ${place} is a path of two names or more: ${reason}`,
        )
    }
    if (!isNames(path) || path.length < 2) {
        return refuse(
            'a path of one name is a name, and a name is written as a string',
        )
    }
    for (const [at, segment] of path.entries()) {
        if (segment === '') {
            return refuse(`the name ${at} has no character`)
        }
    }
    return pathOf(path)
}

/**
 * The path of a name or of a path in the dotted text, or of a path in the tuple form. A name that
 * is a number is the text of the number. The text is an input of this step only. A value that is no
 * name and no path stays as it is.
 */
const pathOfInput = (key: string, place: string, value: unknown): unknown => {
    if (Array.isArray(value)) return pathOfTuple(key, place, value)
    if (typeof value === 'number') return pathOf([String(value)])
    if (typeof value === 'string') return pathOf(pathSegments(value))
    return value
}

/**
 * The key spec with each name and each path read as a list of names: a name of a list is a record
 * with `at`, the `at` of a component record, a discriminator, and a whole spec that is a name or a
 * record with `at`. A whole spec that is a record holds `at` and no other property. A value that is
 * no name and no path stays as it is, and `checkComponents` refuses it.
 */
const readPaths = (key: string, spec: unknown): unknown => {
    if (Array.isArray(spec)) {
        return spec.map((component) => {
            // an array is no component, and `checkComponents` refuses it
            if (Array.isArray(component)) return component
            if (typeof component === 'object' && component !== null) {
                const record = component as Record<string, unknown>
                return 'at' in record
                    ? {
                          ...record,
                          at: pathOfInput(
                              key,
                              'the `at` of a component',
                              record.at,
                          ),
                      }
                    : component
            }
            const read = pathOfInput(key, 'a component', component)
            return isNames(read) ? { at: read } : component
        })
    }
    if (typeof spec === 'string' || typeof spec === 'number')
        return { at: pathOfInput(key, 'the whole spec', spec) }
    if (typeof spec !== 'object' || spec === null) return spec
    if ('discriminator' in spec) {
        const match = spec as {
            discriminator: unknown
            spec?: Record<string, unknown>
            cases?: unknown
        }
        const read: Record<string, unknown> = {
            ...match,
            discriminator: pathOfInput(
                key,
                'the discriminator',
                match.discriminator,
            ),
        }
        if (match.spec !== undefined && typeof match.spec === 'object') {
            read.spec = Object.fromEntries(
                Object.entries(match.spec).map(([literal, arm]) => [
                    literal,
                    readPaths(key, arm),
                ]),
            )
        }
        if (Array.isArray(match.cases)) {
            read.cases = match.cases.map((entry: unknown) =>
                Array.isArray(entry) && entry.length === 2
                    ? [entry[0], readPaths(key, entry[1])]
                    : entry,
            )
        }
        return read
    }
    if ('at' in spec) {
        const record = spec as { at: unknown }
        if (Object.keys(spec).length !== 1 || !Array.isArray(record.at)) {
            throw new RotoriseError(
                `'${key}': a whole spec that is a record holds \`at\` and no other property, and \`at\` is a path of two names or more`,
            )
        }
        return { at: pathOfTuple(key, 'the whole spec', record.at) }
    }
    return spec
}

/** A key spec that matches: a discriminator and one arm for each literal. */
const isMatch = (
    value: unknown,
): value is { discriminator: Path; spec: Record<string, unknown> } =>
    typeof value === 'object' &&
    value !== null &&
    !Array.isArray(value) &&
    'discriminator' in value &&
    'spec' in value

/** The match that the run-time builders accept: the type level checks each arm against its variant. */
type ErasedMatch<Entity> = {
    discriminator: string
    spec: {
        [val in string]:
            | InputSpec<MergeIntersectionObject<Entity>>[]
            | string
            | ErasedMatch<Entity>
    }
}

/**
 * The key of a spec for an attributes object: `keyOf` of `KeyMatch`. `select` reads the arm that
 * the attributes reach. A leaf builds the word of `DerivedKey`: `printed` stops at the first absent
 * part, each part prints its segments as a `Comp`, `boundary` marks a partial key, and the test of
 * `Good` refuses a segment that holds the separator. The host checks both halves of `Good` for a
 * full key: no segment holds the separator, and the print is not the empty text. One test states the
 * second half for a key of one attribute and for a list of components, because a transform can
 * print the empty text at a component. A partial key is a call with `allowPartial`, or with a `depth`
 * below the count of components. The public `key` serves a caller that uses a partial key as a
 * `begins_with` prefix. A key of no component has no text, so the run time refuses the partial key
 * at a depth of 0, and with `allowPartial` where the first part is absent. The type of that key is
 * `never`. `sortCondition` refuses the empty prefix, and `asKey` refuses an empty `S` or `B` at
 * carry time. The host adds the refusal of an object segment, which the model does not state,
 * because a JS value can be an object.
 */
const key =
    <const Entity>() =>
    <
        const Schema extends Record<
            string,
            | InputSpec<MergeIntersectionObject<Entity>>[]
            | keyof Entity
            | ErasedMatch<Entity>
        >,
        Separator extends string = '#',
    >(
        schema: Schema,
        // the default of a type parameter is a type, and the checker does not take the literal for `Separator` (TS2322).
        // A call that names a separator fixes `Separator` by that argument.
        separator: Separator = '#' as Separator,
        /** The text that the codec of a component writes, where the entry has a codec. */
        text?: (
            path: Path,
            value: unknown,
            attributes: Record<string, unknown>,
            alone?: boolean,
        ) => Result<unknown>,
        /** How a key name reads a value at the carrier of the call: an item, or the given item of an update. */
        reading: KeyNameReader = valueAt,
    ) => {
        checkComponents(schema, separator)
        // the label of a path is a constant of the schema, so each key builds the text once
        const labels = new Map<Path, string>()
        const labelOf = (path: Path): string => {
            const known = labels.get(path)
            if (known !== undefined) return known
            const label = printedName(path)
            labels.set(path, label)
            return label
        }
        return <
            const Key extends keyof Schema,
            const Config extends {
                depth?: number
                allowPartial?: boolean
                enforceBoundary?: boolean
            },
            const Attributes extends Partial<Entity>,
        >(
            key: Key,
            attributes: Attributes,
            config?: Config,
        ): Result<string | undefined> => {
            // a full key is not empty, whether the key is one attribute or a print of components. A
            // partial key can be empty. The error names the key and holds no value.
            const nonEmpty = (
                text: unknown,
                full: boolean,
                what: string,
            ): CodecError | undefined =>
                full && text === ''
                    ? keyRefusal(`Key ${key.toString()}: ${what}`)
                    : undefined
            const case_ = schema[key]

            if (case_ === undefined) {
                return keyRefusal(`Key ${key.toString()} not found in schema`)
            }
            const arm = select(case_, attributes, reading)
            if (arm.kind === 'missing') {
                // an error names the discriminator and holds no value
                return keyRefusal(
                    arm.named
                        ? `Discriminator value of ${shown(arm.discriminator)} not found in the spec`
                        : `Discriminator ${shown(arm.discriminator)} not found in the attributes`,
                )
            }
            // a `null` arm gives no key, as an attribute key gives none
            if (arm.kind === 'null') return undefined
            if (arm.kind === 'attr') {
                const value = reading(attributes, arm.name)
                if (value === null) return undefined
                // a key of one attribute holds the stored payload of an attribute under the adapter
                // of a caller, as the row holds it
                const stored =
                    text === undefined || value === undefined
                        ? value
                        : text(arm.name, value, attributes, true)
                if (failed(stored)) return stored
                const empty = nonEmpty(
                    stored,
                    true,
                    `the attribute '${shown(arm.name)}' is empty, so the key is empty. Give '${shown(arm.name)}' a value, or leave it out.`,
                )
                if (empty !== undefined) return empty
                // a typed entry refuses a key attribute that is stored as none of S, N and B, at `tableEntry`
                // (TS2322), so `stored` is text, a number or bytes. The checker does not carry that refusal here.
                // `unsafeKey` with a value of another type returns the value unchanged
                return stored as never
            }

            const fullLength = arm.components.length
            let structure = arm.components

            if (config?.depth !== undefined) {
                // a depth that keeps no whole number of components has no key to print. The error
                // names the key and holds no value.
                if (!Number.isInteger(config.depth) || config.depth < 0) {
                    return keyRefusal(
                        `Key ${key.toString()}: depth is a non-negative integer`,
                    )
                }
                structure = structure.slice(0, config.depth)
            }
            const segments: {
                path: Path
                what: string | undefined
                segment: joinable
            }[] = []
            let printed = 0

            // An object has no text of its own, so the key cannot print it. The refusal names the
            // component, and never the value.
            // The text of the component is built where a refusal names it, and not for each print.
            const textOf = (path: Path, what: string | undefined): string =>
                what === undefined ? shown(path) : `${what} ${shown(path)}`
            const push = (
                path: Path,
                what: string | undefined,
                segment: joinable,
            ): CodecError | undefined => {
                if (typeof segment === 'object' && segment !== null) {
                    return keyRefusal(
                        `buildCompositeKey: the value of ${textOf(path, what)} is an object, so the key cannot print it. Give the attribute a codec that writes text or a number.`,
                    )
                }
                segments.push({ path, what, segment })
                return undefined
            }

            const printedParts = parts(structure, attributes, reading)
            for (const [at, part] of printedParts.entries()) {
                if (part === undefined) {
                    if (config?.allowPartial) {
                        // a present component after the absent one is a hole: the print stops at
                        // the absent component and would drop the present one
                        const later = structure.findIndex(
                            (_, after) =>
                                after > at && printedParts[after] !== undefined,
                        )
                        if (later < 0) break
                        return keyRefusal(
                            `Key ${key.toString()}: '${componentName(structure[later])}' is given and '${componentName(structure[at])}' before it is not, so a partial key would drop '${componentName(structure[later])}' and select more items than the attributes name. Give '${componentName(structure[at])}' or leave '${componentName(structure[later])}' out.`,
                        )
                    }
                    return keyRefusal(
                        `buildCompositeKey: Attribute ${componentName(structure[at])} not found`,
                    )
                }
                const { path, tag, shape, value } = part
                if (tag !== false) {
                    const refusedLabel = push(
                        path,
                        tag === undefined ? 'the name' : 'the tag of',
                        tag ?? labelOf(path),
                    )
                    if (refusedLabel !== undefined) return refusedLabel
                }
                // `shape` is the transform that the caller wrote at the type of its attribute, and this walk erases that type (TS2345, `unknown` to `never`).
                const stored =
                    shape !== undefined
                        ? shape(value as never)
                        : text === undefined
                          ? value
                          : text(path, value, attributes)
                if (failed(stored)) return stored
                // `push` refuses an object only. A symbol or a function passes this cast: a symbol throws a TypeError at the print,
                // and a function prints its source. A typed entry refuses such a key attribute at `tableEntry`.
                const refusedValue = push(path, undefined, stored as joinable)
                if (refusedValue !== undefined) return refusedValue
                printed++
            }

            /**
             * The separator half of `Good` of `DerivedKey`: no segment holds the separator, because a
             * segment that holds it reads back as two. The half that refuses an empty print is the
             * test of `nonEmpty` below. The test runs over the
             * segments that the parts print, after
             * `printed` has stopped at the first absent part, so an absent part refuses before a
             * separator in a part that precedes it. The refusal names the component, and never the
             * value that it printed.
             */
            for (const { path, what, segment } of segments) {
                if (
                    segment !== undefined &&
                    segment !== null &&
                    String(segment).includes(separator)
                ) {
                    return keyRefusal(
                        `buildCompositeKey: the print of ${textOf(path, what)} holds the separator, so the key cannot be read back. Remove the separator from the value, or choose another separator.`,
                        'separator',
                    )
                }
            }
            const composite = segments.map(({ segment }) => segment)

            // A component prints one or two segments: a transform that gives a value with no tag prints
            // one. So the components are counted, and not the segments. If the print stops before the
            // last component (a partial key), append a trailing separator.
            // A key of no component that stops before the last component has no text.
            if (printed === 0 && !config?.enforceBoundary && fullLength > 0) {
                return keyRefusal(
                    `Key ${key.toString()}: the print of no component is empty, so the key has no text. Give the first component, or leave the key out.`,
                )
            }
            if (config?.enforceBoundary && printed < fullLength) {
                const next = arm.components[printed]
                const named = componentOf(next)
                if (named === undefined) {
                    throw new RotoriseError(
                        'a component that follows the print names no attribute',
                    )
                }
                const { tag, at: nextAt } = named
                const label =
                    tag === false ? undefined : (tag ?? labelOf(nextAt))
                if (label === undefined && printed === 0) {
                    return keyRefusal(
                        `Key ${key.toString()}: the first component has no tag, so a key of no component has no text. Give the first component, or leave the key out.`,
                    )
                }
                if (label !== undefined) composite.push(label)
                composite.push('')
            }

            const built = composite.join(separator)
            const empty = nonEmpty(
                built,
                printed === fullLength,
                'the print of the components is empty, so the key is empty. Give a component a value, or leave the key out.',
            )
            if (empty !== undefined) return empty
            return built
        }
    }

/** The entry without its derived keys. A read never reads a key: the entity holds the information. */
const fromEntry =
    (schema: object) =>
    <V>(entry: Record<string, V>): Record<string, V> => {
        const item = { ...entry }
        for (const key_ in schema) delete item[key_]
        return item
    }

type ProcessSpecType<
    Entity,
    Spec,
    Config extends SpecConfigShape,
> = Spec extends string
    ? Spec extends NonPath<Entity>
        ? DistributivePick<Entity, Spec>
        : Spec extends AnyPath
          ? PathAttributes<Entity, Spec>
          : never
    : Spec extends InputSpecShape
      ? CompositeKeyParamsImpl<
            Entity,
            Spec,
            Config['allowPartial'] extends true
                ? 0
                : Extract<Config['depth'], number>
        >
      : Spec extends null | undefined
        ? unknown
        : Spec extends DiscriminatedSchemaShape
          ? OptimizedAttributes<Entity, Spec, Config>
          : ErrorMessage<'Invalid Spec: Expected string, InputSpecShape, null, undefined or a match'>

// Cache commonly used conditional types
type SpecConfig<Spec> = Spec extends string ? never : SpecConfigShape

/** The text of the refusal of a slot of the config that is no one literal. */
type NoLiteralSlot<Slot extends string> =
    `[key] ${Slot} is one literal or absent: a wide type or a union does not say which key the call builds`

/**
 * The refusal of a slot of the config that is no one literal. The type of `key` is a function of the
 * three slots, and each reader of a slot reads one value. So a slot holds one literal, `undefined`
 * alone, or nothing. `number` is wide, and a `boolean`, a literal beside `undefined` and two depths
 * are each a union. `OfLiteral` is the refusal that one literal can still owe. The refusal lands on
 * the slot.
 */
type SlotRefusal<
    Slot extends keyof SpecConfigShape,
    Config,
    OfLiteral = unknown,
> = Slot extends keyof Config
    ? (number extends Config[Slot] ? true : IsUnion<Config[Slot]>) extends true
        ? { [K in Slot]: ErrorMessage<NoLiteralSlot<Slot>> }
        : OfLiteral
    : unknown

/**
 * The refusal of one literal depth that is no non-negative integer. A depth keeps that many
 * components of the list, so a negative and a fraction keep no whole number of components. A depth
 * of `0` keeps none, and the key is the empty prefix.
 */
type DepthRefusal<Config> = Config extends { depth: infer D extends number }
    ? `${D}` extends `${bigint}`
        ? `${D}` extends `-${string}`
            ? {
                  depth: ErrorMessage<'[key] depth is a non-negative integer, and a negative depth keeps no whole number of components'>
              }
            : unknown
        : {
              depth: ErrorMessage<'[key] depth is a non-negative integer, and this depth keeps no whole number of components'>
          }
    : unknown

/** The refusal of a config that does not say which key the call builds. */
type ConfigRefusal<Config> = SlotRefusal<
    'depth',
    Config,
    DepthRefusal<Config>
> &
    SlotRefusal<'allowPartial', Config> &
    SlotRefusal<'enforceBoundary', Config>

type SpecConfigShape = {
    depth?: number | undefined
    allowPartial?: boolean | undefined
    enforceBoundary?: boolean | undefined
}

/** The arm of a literal of a match on a path: what the arm reads, from the options that can hold the literal. */
type PathArm<
    Entity,
    K extends string,
    V extends PropertyKey,
    Spec extends DiscriminatedSchemaShape,
    Config extends SpecConfigShape,
    VariantSpec = Spec['spec'][V & keyof Spec['spec']],
> = VariantSpec extends null | undefined
    ? unknown
    : ProcessSpecType<ExtractVariant<Entity, K, V>, VariantSpec, Config>

/**
 * The call of a match on a path: the arm of one literal, with the literal at the path, or an item
 * of the entity. An item holds a value of the declared type at the path, and the components of
 * every arm, so the run time selects the arm by the value.
 */
type PathCall<
    Entity,
    K extends string,
    Spec extends DiscriminatedSchemaShape,
    Config extends SpecConfigShape,
> = {
    [V in keyof Spec['spec']]: PathArm<Entity, K, V, Spec, Config>
} extends infer Arms
    ?
          | {
                [V in keyof Arms]: [Arms[V]] extends [never]
                    ? ProjectPath<ExtractVariant<Entity, K, V>, K, V>
                    : Arms[V] & ProjectPath<ExtractVariant<Entity, K, V>, K, V>
            }[keyof Arms]
          | (ProjectPath<Entity, K> &
                ({
                    [V in keyof Arms]: (x: Arms[V]) => void
                }[keyof Arms] extends (x: infer I) => void
                    ? I
                    : never))
    : never

/**
 * The options that a literal of a discriminator selects: each option whose value at the
 * discriminator can be the literal. The run time selects the arm by the value. An option that
 * holds two literals does not extend the tag of one literal, and the arm of each literal reads it.
 */
type ExtractVariant<Entity, K, V> = Entity extends unknown
    ? V extends ValueOfKey<Entity, K>
        ? Entity
        : never
    : never

/**
 * The value that an option holds at a discriminator. A name with no `.` is an attribute, and the
 * read of an attribute is the cheap case: a path is parsed only where the name holds a `.`.
 */
type ValueHeldAt<Entity, K> = K extends `${string}.${string}`
    ? ValueOfKey<Entity, K>
    : K extends keyof Entity
      ? Entity[K]
      : never

type TagVariant<Entity, K extends PropertyKey, V extends PropertyKey> = [
    Entity,
] extends [never]
    ? { [k in K]: V }
    : Entity & { [k in K]: V }

// Flatten nested type computation
type ProcessVariant<
    Entity,
    K extends PropertyKey,
    V extends PropertyKey,
    Spec extends DiscriminatedSchemaShape,
    Config extends SpecConfigShape,
    VariantSpec = Spec['spec'][V & keyof Spec['spec']],
> = TagVariant<
    VariantSpec extends null | undefined
        ? unknown
        : ProcessSpecType<ExtractVariant<Entity, K, V>, VariantSpec, Config>,
    K,
    V
>

// Optimized attribute processing
type OptimizedAttributes<Entity, Spec, Config extends SpecConfigShape> = show<
    Spec extends DiscriminatedSchemaShape
        ? Spec['discriminator'] extends `${string}.${string}`
            ? {
                  [K in Spec['discriminator']]: PathCall<
                      Entity,
                      K,
                      Spec,
                      Config
                  >
              }[Spec['discriminator']]
            : {
                  [K in Spec['discriminator']]: {
                      [V in keyof Spec['spec']]: ProcessVariant<
                          Entity,
                          K,
                          V,
                          Spec,
                          Config
                      >
                  }[keyof Spec['spec']]
              }[Spec['discriminator']]
        : ProcessSpecType<Entity, Spec, Config>
>

/**
 * The key that a call builds, from the attributes of the call. A key of one attribute is the value
 * of that attribute in the call, and `null` gives no key. The call holds every attribute that the
 * key reads, so the value is read at the name of the spec and not from the call as a whole.
 * An empty separator gives `never`. A call with an empty separator is a refusal, and on TypeScript
 * 5.5 and later the recursion on that separator reaches the depth limit before the refusal shows.
 */
type ProcessKey<
    Entity,
    Spec,
    Separator extends string,
    Config extends SpecConfigShape = SpecConfigShape,
    CodecSpec = undefined,
> = Separator extends ''
    ? never
    : [Entity] extends [never]
      ? never
      : Spec extends NonPath<Entity>
        ? Replace<Entity[Spec], null, undefined>
        : Spec extends AnyPath
          ? PathText<Entity, Spec, CodecSpec>
          : Spec extends InputSpecShape
            ? CompositeKeyBuilderImpl<
                  TextView<Entity, CodecSpec>,
                  Spec,
                  Separator,
                  Exclude<Config['depth'], undefined>,
                  Exclude<Config['allowPartial'], undefined>,
                  [Config['enforceBoundary']] extends [true] ? true : false
              >
            : Spec extends null | undefined
              ? undefined
              : Spec extends DiscriminatedSchemaShape
                ? ProcessKey<
                      Entity,
                      ValueOf<
                          Spec['spec'],
                          ValueOfKey<Entity, Spec['discriminator']>
                      >,
                      Separator,
                      Config,
                      CodecSpec
                  >
                : ErrorMessage<'Invalid Spec'>

type OptimizedBuiltKey<
    Entity,
    Spec,
    Separator extends string,
    Config extends SpecConfigShape,
    CodecSpec = undefined,
> = Entity extends unknown
    ? show<
          Separator extends ''
              ? never
              : [Entity] extends [never]
                ? never
                : Spec extends NonPath<Entity>
                  ? Exclude<
                        Replace<
                            SingleText<Entity, Spec, CodecSpec>,
                            null,
                            undefined
                        >,
                        ''
                    >
                  : Spec extends DiscriminatedSchemaShape
                    ? ValueOf<
                          Spec['spec'],
                          ValueOfKey<Entity, Spec['discriminator']>
                      > extends infer Branch
                        ? Branch extends NonPath<Entity>
                            ? Exclude<
                                  Replace<
                                      SingleText<Entity, Branch, CodecSpec>,
                                      null,
                                      undefined
                                  >,
                                  ''
                              >
                            : Branch extends DiscriminatedSchemaShape
                              ? OptimizedBuiltKey<
                                    Entity,
                                    Branch,
                                    Separator,
                                    Config,
                                    CodecSpec
                                >
                              : ProcessKey<
                                    Entity,
                                    Branch,
                                    Separator,
                                    Config,
                                    CodecSpec
                                >
                        : never
                    : ProcessKey<Entity, Spec, Separator, Config, CodecSpec>
      >
    : never

/**
 * The entity as a key prints it. A component of a key prints the stored text of its attribute, so
 * a field under the adapter of a caller prints the stored literal where the entity holds the
 * caller's value. A variant spec declares one field per variant, and the text is the union of the
 * texts of the variants that {@link VariantFor} names for the call. An attribute that an `object` codec writes prints
 * as the view of that object, so a path reads the text of the field below. A component prints the
 * digits of a `DynamoNumber`. With `Whole`, a key of one attribute at a path reads the view, and a
 * leaf keeps its value as the key of a top-level attribute does.
 */
type TextView<Entity, CodecSpec, Whole extends boolean = false> = [
    CodecSpec,
] extends [undefined]
    ? Entity
    : { [K in keyof Entity]: TextAt<Entity, K, CodecSpec, Whole> }

/** The value that one attribute prints in a key: its stored text, or the view of its object. */
type TextAt<
    Entity,
    K extends PropertyKey,
    CodecSpec,
    Whole extends boolean = false,
> = [CodecSpec] extends [undefined]
    ? Entity[K & keyof Entity]
    : FieldOf<
            IsVariantSpec<CodecSpec> extends true
                ? VariantFor<Entity, CodecSpec>
                : CodecSpec,
            K
        > extends infer Found
      ? [Found] extends [never]
          ? Entity[K & keyof Entity]
          : Marks<Found> extends { readonly spec: infer Nested }
            ? Entity[K & keyof Entity] extends infer Value
                ? Value extends object
                    ? TextView<Value, Nested, Whole>
                    : Value
                : never
            : Whole extends true
              ? KeyText<Entity[K & keyof Entity], Found>
              : DigitsOf<KeyText<Entity[K & keyof Entity], Found>>
      : never

/** The text that a `DynamoNumber` component prints: its digits. A key of one attribute holds the value itself. */
type DigitsOf<Text> = Text extends DynamoNumber ? string : Text

type VariantsOf<CodecSpec> = CodecSpec extends readonly unknown[]
    ? CodecSpec[number]
    : CodecSpec[keyof CodecSpec]

/**
 * The variants that a call names. A variant is named where each attribute of the call that the
 * variant declares admits the value of the call, so `{ kind: 'cat' }` names the cat and not the
 * dog. The call holds a part of the entity and the discriminator is no type parameter, so the
 * type reads the attributes and not the name of the discriminator. **The narrowing:** the type
 * stays the union of all variants in two cases. Two variants admit the call, as `{ adopted: true }`
 * does where both declare `adopted`. No variant admits the call, as `{ kind: 'dog' | 'cat' }`
 * does, because `'dog' | 'cat'` is assignable to neither literal. The text of a union of two
 * codecs is the text that {@link KeyText} gives the union, which reads the variants that hold an
 * adapter of a caller only, so the second case gives `'D'` for that call.
 */
type VariantFor<Attrs, CodecSpec> = [
    NamedVariants<Attrs, VariantsOf<CodecSpec>>,
] extends [never]
    ? VariantsOf<CodecSpec>
    : NamedVariants<Attrs, VariantsOf<CodecSpec>>
type NamedVariants<Attrs, Variant> = Variant extends unknown
    ? [Attrs] extends [
          Pick<ObjectOf<Variant>, keyof Attrs & keyof ObjectOf<Variant>>,
      ]
        ? Variant
        : never
    : never

type FieldOf<Spec, K> = Spec extends unknown
    ? K extends keyof Spec
        ? Spec[K]
        : never
    : never

/** The value that a key of one attribute holds: the stored payload under the adapter of a caller. */
type SingleText<Entity, Spec extends keyof Entity, CodecSpec> = [
    CodecSpec,
] extends [undefined]
    ? Entity[Spec]
    : KeyText<
          Entity[Spec],
          FieldOf<
              IsVariantSpec<CodecSpec> extends true
                  ? VariantFor<Entity, CodecSpec>
                  : CodecSpec,
              Spec
          >
      >

export type TableEntryDefinition<
    Entity,
    Schema,
    Separator extends string,
    CodecSpec = undefined,
    CodecRest = undefined,
    Roles = undefined,
    Indexes = undefined,
> = {
    /**
     * Converts a raw entity into a complete table entry with all keys computed.
     * Use this when preparing items for insertion into DynamoDB.
     *
     * The type refuses an item whose value has a type that the entity does not hold, an item that
     * lacks a name of the entity, and a name in excess at each depth below an object and below an
     * element of a list. An object of a union is compared against every member, so a name of another
     * member compiles, and the codec refuses it. `toEntry` prints each key from the attributes of the
     * item, so a wrong value prints a key that `toItem` of the same entity never writes.
     *
     * With a codec, the run time asks the codec after the keys: an item that the codec refuses is
     * refused with the refusal of the codec, as `toItem` refuses it. With no codec, the run time
     * holds no codec to ask, so the entry checks no value of the item.
     *
     * A refusal of the item is a value: a key that cannot print, a name of a key that the item holds,
     * and a numeral that the marshaller cannot write give a `CodecError`. The error of a key has the
     * kind `key`, `separator`, `decided` or `rewrite`, and the error of the codec has another kind.
     */
    toEntry: <const ExactEntity extends Entity>(
        item: ExactDeep<Entity, ExactEntity>,
    ) => Result<HeldEntry<ExactEntity, Schema, Separator, CodecSpec, CodecRest>>

    /** The same, throwing the error that `toEntry` returns. */
    unsafeToEntry: <const ExactEntity extends Entity>(
        item: ExactDeep<Entity, ExactEntity>,
    ) => HeldEntry<ExactEntity, Schema, Separator, CodecSpec, CodecRest>

    /**
     * Extracts the raw entity from a table entry by removing all computed keys.
     *
     * A read never reads a key. A key that the entry holds, a stale key included, and a key that the
     * entry lacks give the same entity, because the key adds no information to the attributes.
     * Use this when processing items retrieved from DynamoDB.
     */
    fromEntry: <
        const Entry extends HeldEntry<
            Entity,
            Schema,
            Separator,
            CodecSpec,
            CodecRest
        >,
    >(
        entry: Entry,
    ) => DistributiveOmit<Entry, keyof Schema & keyof Entry>

    /**
     * Generates a specific key for the given entity attributes.
     * Supports partial keys and depth limiting for query operations.
     * Returns a `CodecError` that names the component where a segment of its print holds the
     * separator, because the key would read back as another list of segments. A key name that the
     * schema does not declare, and a depth that is no non-negative integer, are refused by the type,
     * so the call is broken and throws a `RotoriseError`.
     *
     * @param key The name of the key to generate (e.g., 'PK', 'GSIPK').
     * @param attributes the object containing the values needed to build the key.
     * @param config Optional configuration for partial keys or depth limiting.
     */
    key: <
        const Key extends keyof Schema,
        const Config extends SpecConfig<Spec>,
        const Attributes extends OptimizedAttributes<Entity, Spec, Config_>,
        Spec = Schema[Key],
        Config_ extends SpecConfigShape = [SpecConfigShape] extends [Config]
            ? {
                  depth?: undefined
                  allowPartial?: undefined
                  enforceBoundary?: boolean
              }
            : Config,
    >(
        key: Key,
        attributes: Attributes,
        config?: Config & ConfigRefusal<Config>,
    ) => Result<
        OptimizedBuiltKey<Attributes, Spec, Separator, Config_, CodecSpec>
    >

    /** The same, throwing the error that `key` returns. */
    unsafeKey: <
        const Key extends keyof Schema,
        const Config extends SpecConfig<Spec>,
        const Attributes extends OptimizedAttributes<Entity, Spec, Config_>,
        Spec = Schema[Key],
        Config_ extends SpecConfigShape = [SpecConfigShape] extends [Config]
            ? {
                  depth?: undefined
                  allowPartial?: undefined
                  enforceBoundary?: boolean
              }
            : Config,
    >(
        key: Key,
        attributes: Attributes,
        config?: Config & ConfigRefusal<Config>,
    ) => OptimizedBuiltKey<Attributes, Spec, Separator, Config_, CodecSpec>

    /**
     * The keys a change to these attributes invalidates, rebuilt.
     *
     * Changing an attribute without rewriting the keys built from it leaves an index pointing at a
     * value the item no longer has — the write succeeds and nothing fails until something reads it.
     * Only this layer can see it: the schema knows what a key is built from, the caller knows what
     * is changing, neither knows alone.
     *
     * A change carries every component of each key it touches. The keys share attributes, so the
     * change is a union of blocks: the attributes that the keys tie together, however far the tie
     * runs. The refusal names the whole block. A block that holds a component of a table key is
     * frozen, because rewriting it moves the item, and the refusal says so.
     *
     * Components a single-valued `literal` already decides join no key and are never written —
     * see {@link ConstantAttributes}. A discriminated key reads the components of the variant that
     * the change selects. A change that carries no discriminator reads every variant, so it has to
     * carry the discriminator.
     *
     * The key part of a row is a function from a key name to an optional string: a `null` arm gives
     * no key. A map of `SET` values cannot remove an attribute, so the result has the two clauses of
     * an `UpdateExpression`. `set` holds the keys the item writes after the change. `remove` holds
     * the keys the item omits after the change, which only a key with a `null` arm or an attribute can name. A key
     * is in one of the two and never in both. The two agree with {@link toEntry} on the merged item.
     *
     * A change is a map from a written path to a value, and an item is a document. The two carriers
     * read a name with a `.` in two ways. The item that `toEntry` and `toItem` read gives the value
     * at the path only, one own property for each name: it never gives an attribute whose own name
     * holds a `.`. The given item of this update, `{ ...decided, ...changed }`, gives the entry of the
     * change at the written name first, and then the walk into a written object: a component above a
     * written path reads no value. A written path meets each component at the path, above it and
     * below it. The type refuses a name that the entity does not hold, below an object too, and a name
     * with a `.` that no key reads as a path. With a codec, the run time refuses a name that the codec
     * does not write, and a value that the codec refuses, with the refusal of the codec. A change
     * whose type is a union of object types is one of the options, so the type refuses it where it
     * refuses one option.
     *
     * A refusal of the change is a value: a decided attribute written at another value, a change that
     * cannot rebuild a touched key, and a table key that the change would rewrite give a `CodecError`
     * of the kind `decided` or `rewrite`, or of the kind `key` or `separator` that the step keeps.
     */
    keyUpdates: <const Changed extends ChangeShape<Entity, Schema>>(
        changed: ExactDeep<ChangeShape<Entity, Schema>, Changed> &
            ChangeRefusal<
                ChangeShape<Entity, Schema>,
                Schema,
                Roles,
                Changed,
                DecidedValues<CodecSpec>
            >,
    ) => Result<KeyUpdate<AbsentKeyNames<Schema>>>

    /** The same, throwing the error that `keyUpdates` returns. */
    unsafeKeyUpdates: <const Changed extends ChangeShape<Entity, Schema>>(
        changed: ExactDeep<ChangeShape<Entity, Schema>, Changed> &
            ChangeRefusal<
                ChangeShape<Entity, Schema>,
                Schema,
                Roles,
                Changed,
                DecidedValues<CodecSpec>
            >,
    ) => KeyUpdate<AbsentKeyNames<Schema>>

    /**
     * The named keys, encoded.
     *
     * `key` gives one key's value, because that is what a query condition holds. `keys` gives an
     * item, because that is what a request's `Key` holds — the plural is not only about how many.
     *
     * A refusal of the attributes is a value: a key that cannot print, a decided attribute that the
     * call writes at another value, and a key that the attributes give no value for are a
     * `CodecError`. A name that the schema does not declare is refused by the type, so the call
     * throws a `RotoriseError`.
     */
    keys(
        names: readonly (keyof Schema)[],
        attributes: Partial<Entity> & Record<string, unknown>,
    ): Result<AttributeMap>

    /** The same, throwing the error that `keys` returns. */
    unsafeKeys(
        names: readonly (keyof Schema)[],
        attributes: Partial<Entity> & Record<string, unknown>,
    ): AttributeMap

    /**
     * A zero-runtime inference helper. Use this with `typeof` to get the
     * total type of a table entry.
     */
    infer: HeldEntry<Entity, Schema, Separator, CodecSpec, CodecRest>

    /**
     * Creates a proxy to generate property paths as strings.
     * Useful for building UpdateExpressions or ProjectionExpressions.
     * A name has a string where the name is a letter, then letters, digits and `_`. An expression reads
     * no other name as one name, so `toString` throws a `CodecError` for a key of a record such as
     * `'rabies.2024'` or `'rabies-2024'`. A reserved word of DynamoDB, such as `name` or `data`, has a
     * string, and DynamoDB refuses the expression: such a name needs a placeholder of
     * `ExpressionAttributeNames`.
     *
     * @example
     * table.path().vaccine.lastDose.toString() // returns "vaccine.lastDose"
     */
    path: () => PathOf<
        HeldEntry<Entity, Schema, Separator, CodecSpec, CodecRest>
    >
} & ([CodecSpec] extends [undefined]
    ? Record<never, never>
    : EntryCodecMethods<Entity, Schema, CodecSpec, CodecRest, Separator>) &
    ([TableKeys<Roles>] extends [never]
        ? Record<never, never>
        : {
              /**
               * The table's keys, encoded — together they are the `Key` of a request.
               *
               * The no-names form of {@link TableEntryDefinition.keys}, in role order. Absent
               * unless the entry declares the `key` option, because until it does the schema does
               * not know which keys address the table.
               */
              keys(
                  attributes: Partial<Entity> & Record<string, unknown>,
              ): Result<AttributeMap>

              /** The same, throwing the error that `keys` returns. */
              unsafeKeys(
                  attributes: Partial<Entity> & Record<string, unknown>,
              ): AttributeMap

              /**
               * The condition of a query on the table. The attributes give every component of the
               * partition key. They give the sort key whole for `equals`, a leading part of a list
               * for `beginsWith`, or none of it for `beginsWith` of the first tag. A first component
               * with `tag: false` gives no sort condition.
               */
              keyCondition(
                  attributes: Partial<Entity> & Record<string, unknown>,
              ): Result<KeyCondition<Extract<Roles, KeyRoles>>>

              /** The same, throwing the error that `keyCondition` returns. */
              unsafeKeyCondition(
                  attributes: Partial<Entity> & Record<string, unknown>,
              ): KeyCondition<Extract<Roles, KeyRoles>>
          }) &
    ([Indexes] extends [undefined]
        ? Record<never, never>
        : {
              /**
               * The condition of a query on an index that the `indexes` option names, with the
               * rules of the condition on the table.
               */
              keyCondition<const Index extends keyof Indexes & string>(
                  index: Index,
                  attributes: Partial<Entity> & Record<string, unknown>,
              ): Result<KeyCondition<Extract<Indexes[Index], KeyRoles>, Index>>

              /** The same, throwing the error that `keyCondition` returns. */
              unsafeKeyCondition<const Index extends keyof Indexes & string>(
                  index: Index,
                  attributes: Partial<Entity> & Record<string, unknown>,
              ): KeyCondition<Extract<Indexes[Index], KeyRoles>, Index>
          })

/**
 * Present only when a codec spec was given.
 *
 * Reading and writing an item is `tableEntry` and a codec doing half a job each, so they are
 * declared together: the keys the schema computes are encoded as `S` without being declared, and
 * `fromItem` never reads them at all — which is why it needs no cast where `fromEntry` needed one.
 */
type EntryCodecMethods<
    Entity,
    Schema,
    CodecSpec,
    CodecRest,
    Separator extends string,
> = {
    /**
     * Entity to a complete item, or why it could not be written: keys computed by the schema,
     * attributes encoded by the codec. A refusal of the codec and a refusal of a key are both
     * values. The error of a key has the kind `key`, `separator`, `decided` or `rewrite`, and the
     * error of the codec has another kind.
     *
     * Typed attribute by attribute, which is what makes this the shape to diff in review: the
     * declared attributes come from the codec and the computed keys from the schema.
     */
    toItem: (
        item: Entity,
    ) => Result<EncodedItem<Entity, Schema, CodecSpec, CodecRest, Separator>>
    /** The same, throwing. */
    unsafeToItem: (
        item: Entity,
    ) => EncodedItem<Entity, Schema, CodecSpec, CodecRest, Separator>
    /** Item back to the entity. Key attributes are not decoded, because they are not the entity. */
    fromItem: (item: StoredItem) => Result<Entity>
    /** The same, throwing. */
    unsafeFromItem: (item: StoredItem) => Entity
    /**
     * The underlying attribute codecs — a discriminated one where the entity is a union, since that is
     * what had to be passed for one.
     */
    codec: IsVariantSpec<CodecSpec> extends true
        ? TaggedCodec<Entity, CodecSpec>
        : ItemCodec<Entity, CodecSpec>
}

/**
 * Nothing, or why this entry does not write the row it was pinned to.
 *
 * Intersected with the *options* argument rather than the schema, because that is where the codec
 * arrives and so where `CodecSpec` is inferred from — a check on the schema would run before the
 * codec was known. `unknown` is the identity of intersection, so an entry that agrees is left
 * exactly as it was.
 */
type WritesRow<
    Pinned,
    Entity,
    Schema,
    CodecSpec,
    CodecRest,
    Separator extends string,
> = [Pinned] extends [never]
    ? unknown
    : EncodedItem<
            Entity,
            Schema,
            CodecSpec,
            CodecRest,
            Separator
        > extends infer Row
      ? [Row] extends [Pinned]
          ? [Pinned] extends [Row]
              ? unknown
              : ErrorMessage<'[tableEntry] this entry does not write the row it is pinned to — compare the row against the shape and fix whichever is wrong'>
          : ErrorMessage<'[tableEntry] this entry does not write the row it is pinned to — compare the row against the shape and fix whichever is wrong'>
      : never

/**
 * A whole row: the attributes the codec writes, and the keys the schema computes.
 *
 * A composite key is a joined string, so every one of them is carried as `S` — the reason they are
 * derived here rather than declared beside the attributes they are built from.
 *
 * Present exactly where the entry says the key is: a discriminated key spec can name `null` for a
 * variant, which computes no key at all, and the implementation omits what came back `undefined`.
 * {@link TableEntryImpl} already works that out, so this reads the answer rather than repeating it.
 */
type EncodedItem<
    Entity,
    Schema,
    CodecSpec,
    CodecRest,
    Separator extends string,
> = [Schema] extends [never]
    ? // a schema that is not statically known cannot say which keys it computes, and an
      // intersection with `never` is `never` — which would describe a row nobody can read
      AttributeMap
    : TableEntryImpl<Entity, Schema, Separator> extends infer Entry
      ? show<
            EncodedAttributes<CodecSpec, CodecRest> & {
                [K in keyof Schema as NamedKey<
                    Schema,
                    Entry,
                    K,
                    false
                >]: KeyAttribute<
                    StoredMembers<Entity, Schema, CodecSpec, CodecRest, K>
                >
            } & {
                [K in keyof Schema as NamedKey<
                    Schema,
                    Entry,
                    K,
                    true
                >]?: KeyAttribute<
                    StoredMembers<Entity, Schema, CodecSpec, CodecRest, K>
                >
            }
        >
      : never

/**
 * The member that the codec stores for key `K` of the schema. `toItem` writes it as an attribute,
 * and `toEntry` holds it as the value that the AWS SDK marshaller writes as the same member.
 */
type StoredMembers<
    Entity,
    Schema,
    CodecSpec,
    CodecRest,
    K extends keyof Schema,
> = KeyMembers<
    Entity,
    EncodedAttributes<CodecSpec, CodecRest>,
    CodecSpec,
    Schema[K]
>

/**
 * The member that a key takes, which `Members` holds: the member of the attribute of a key of one
 * attribute, and `S` for a composite key, a joined string.
 */
type KeyAttribute<Members> = Carrying<Members & AttributeName>

/**
 * A key the schema names, kept when whether it may be absent matches `Absent`.
 *
 * The `string extends K` guard is what keeps the result an {@link AttributeMap}. A schema whose keys
 * are not statically known maps to an index signature, and the optional half of one is
 * `Attribute<'S'> | undefined` — which no request will accept. Only named keys are ever computed,
 * so only named keys are described.
 */
type NamedKey<
    Schema,
    Entry,
    K extends keyof Schema,
    Absent extends boolean,
> = string extends K ? never : KeyWhere<Schema, Entry, K, Absent>

/**
 * A key of the schema, kept where whether the key can be absent matches `Absent`. The entry holds
 * `undefined` in the text of a key that can be absent, and the run time writes no such key.
 */
type KeyWhere<Schema, Entry, K extends keyof Schema, Absent extends boolean> = (
    undefined extends Entry[K & keyof Entry]
        ? true
        : false
) extends Absent
    ? K
    : never

/**
 * What the codec half writes.
 *
 * A tagged spec is a map of variants rather than of attributes, so the shape is the union of what
 * each variant writes — which is what a row of that entity may hold.
 */
type EncodedAttributes<CodecSpec, CodecRest> =
    IsVariantSpec<CodecSpec> extends true
        ? EncodedVariants<CodecSpec>
        : EncodedBy<CodecSpec, CodecRest>

/**
 * The primary key of the table: the name of the partition key, and the name of the sort key.
 *
 * DynamoDB addresses an item by one partition key and at most one sort key, and cannot update
 * either. The role is a fact of the table, not of a spec, so it is declared once, by name.
 */
type KeyRoles<Name extends string = string> = {
    readonly partition: Name
    readonly sort?: Name
}

/**
 * The keys that the `key` option names. Roles without a sort key name the partition key alone. The
 * roles are a parameter of the entry and not a mark on a spec, so a spec keeps the type that the
 * caller wrote.
 */
type TableKeys<Roles> = Roles extends KeyRoles
    ?
          | Roles['partition']
          | (Roles extends { readonly sort: infer Sort extends string }
                ? Sort
                : never)
    : never

/** Nothing, or why the sort key names the partition key. */
type DistinctRoles<Roles> = Roles extends {
    readonly partition: infer P
    readonly sort: infer S
}
    ? [P] extends [S]
        ? {
              readonly sort: ErrorMessage<'the sort key and the partition key are one key'>
          }
        : unknown
    : unknown

/** Nothing, or why the roles of an index name one key in two roles. */
type DistinctIndexes<Indexes> = Indexes extends undefined
    ? unknown
    : { readonly [Index in keyof Indexes]: DistinctRoles<Indexes[Index]> }

/**
 * The condition of a query on a sort key: one arm for each condition that the attributes give.
 *
 * The arms map one to one to the sort conditions of a key condition expression: `equals` to `=`,
 * and `beginsWith` to `begins_with`. A prefix is a joined string, so it is `S`.
 */
export type SortCondition<Name extends string = string> =
    | { readonly name: Name; readonly equals: Carrying<KeyMember> }
    | { readonly name: Name; readonly beginsWith: Attribute<'S'> }

/**
 * The condition of a query, as names and encoded values: the partition key, and the condition on
 * the sort key where the attributes give one. A query on an index carries the name of the index,
 * and a query on the table carries none. Rotorise builds no expression string.
 */
export type KeyCondition<
    Roles extends KeyRoles = KeyRoles,
    Index extends string = never,
> = show<
    ([Index] extends [never] ? unknown : { readonly index: Index }) & {
        readonly partition: {
            readonly name: Roles['partition']
            readonly value: Carrying<KeyMember>
        }
    } & ('sort' extends keyof Roles
            ? {
                  readonly sort?: SortCondition<
                      Exclude<Roles['sort'], undefined> & string
                  >
              }
            : unknown)
>

/** The cases of a grouped match hold lists in lists, and `const` infers each as a readonly tuple. */
type DeepMutable<T> = T extends (...args: never[]) => unknown
    ? T
    : T extends object
      ? { -readonly [K in keyof T]: DeepMutable<T[K]> }
      : T

/**
 * The components that a write to one of the names changes: a component is related to a name when
 * the two are one path, or one is a prefix of the other at a name.
 */
type TouchedBy<Components, Names> = Components extends string
    ? Names extends string
        ? Components extends Names | `${Names}.${string}`
            ? Components
            : Names extends `${Components}.${string}`
              ? Components
              : never
        : never
    : never

/** The components that an item with these names holds: a name, or a name above the path. */
type HeldBy<Components, Names> = Components extends string
    ? Names extends string
        ? Components extends Names | `${Names}.${string}`
            ? Components
            : never
        : never
    : never

/**
 * The table keys a change would move the item out of.
 *
 * Not something to rebuild — something to refuse. Rewriting the address is a delete and a create,
 * and an `UpdateItem` carrying a key attribute is rejected by the service anyway; catching it here
 * says why, which the service's error does not.
 */
export type MovesTheItem<Schema, Roles, Changed> = {
    [K in TableKeys<Roles> & keyof Schema]: [
        TouchedBy<KeyComponents<Schema[K]>, keyof Changed>,
    ] extends [never]
        ? never
        : K
}[TableKeys<Roles> & keyof Schema]

/** The `SET` and `REMOVE` clauses of the key part of an update. A key name is in one clause only. */
type KeyUpdate<RemovableName extends string> = {
    set: AttributeMap
    remove: readonly RemovableName[]
}

/**
 * Whether a key spec can give no key: a `null` arm at any depth of the match, or an attribute that
 * is the key. A list of components gives a key or a refusal, because a component cannot be absent.
 * The type does not read the attribute, so a required attribute is in the set too.
 */
type CanBeAbsent<Spec> = [Spec] extends [null]
    ? true
    : Spec extends string
      ? true
      : Spec extends { readonly spec: infer Arms }
        ? true extends { [L in keyof Arms]: CanBeAbsent<Arms[L]> }[keyof Arms]
            ? true
            : false
        : false

type AbsentKeyNames<Schema> = {
    [K in keyof Schema]: CanBeAbsent<Schema[K]> extends true ? K : never
}[keyof Schema] &
    string

/**
 * The attributes a key is built from, at the type level.
 *
 * The mirror of {@link keyComponents}, and the reason this is worth doing twice: a runtime check
 * tells you what is missing after you have written the call and run it. This one asks for it while
 * you are writing the call, which is the only place it stops being your problem.
 */
export type KeyComponents<Spec, Given = unknown> = Spec extends string
    ? Spec
    : Spec extends null | undefined
      ? never
      : Spec extends readonly unknown[]
        ? {
              [I in keyof Spec]: Spec[I] extends string
                  ? Spec[I]
                  : Spec[I] extends {
                          readonly at: infer Named extends string | PathTuple
                      }
                    ? AtText<Named>
                    : never
          }[number]
        : Spec extends { readonly at: infer Named extends PathTuple }
          ? AtText<Named>
          : Spec extends {
                  discriminator: infer Discriminator extends string
                  spec: infer Variants
              }
            ? // the discriminator chooses which list applies, so it is a component of the key
              Discriminator | VariantComponents<Variants, Discriminator, Given>
            : never

/**
 * The value of a name at the given item of an update, as `givenFrom` reads it at run time: the entry of
 * the change at the written name comes first, then the walk into a written object.
 */
type GivenAt<Given, P extends string> = P extends keyof Given
    ? Given[P]
    : ValueAt<Given, P>

/**
 * The components of the variants that the given discriminant selects, or of every variant.
 *
 * The type half of the narrowing in {@link componentsOf}. The discriminator can name a path below
 * the top level, as `meta.kind` does, and the change holds the value at that path. A discriminant
 * that is not a literal of a variant selects nothing, so every variant is read.
 */
type VariantComponents<Variants, Discriminator extends string, Given> = [
    GivenAt<Given, Discriminator>,
] extends [never]
    ? KeyComponents<Variants[keyof Variants], Given>
    : GivenAt<Given, Discriminator> extends infer Picked extends keyof Variants
      ? KeyComponents<Variants[Picked], Given>
      : KeyComponents<Variants[keyof Variants], Given>

/**
 * The components a change touches but does not carry, across every key it touches.
 *
 * `never` when the change is self-sufficient, which is what makes the refusal disappear from the
 * signature. A table key is read as any other key: a change that touches one is refused by
 * {@link MovesTheItem} whatever this holds.
 *
 * `KeyComponents` is bound once for each key. Asking twice for the same answer, once to decide
 * whether a key is touched and once to say what the key lacks, is what made this the most
 * expensive type in the signature.
 */
type MissingComponents<Schema, Changed, Known = never, Given = Changed> = {
    [K in keyof Schema]: KeyComponents<Schema[K], Given> extends infer Of
        ? [TouchedBy<Of, Exclude<keyof Changed, Known>>] extends [never]
            ? never
            : Exclude<Of, HeldBy<Of, keyof Changed | Known>>
        : never
}[keyof Schema]

/**
 * The attributes that the keys tie to a set of attributes, the set included.
 *
 * Two attributes are tied when a key holds both, so the tie is transitive and the result is the
 * block of the set. A component that the codec decides joins no key: it is read from the codec and
 * never written. The recursion ends because each step only grows a finite union. The refusal reads
 * it on the failing path only, so a complete change never pays for it.
 */
type BlockOf<Schema, Given, Known, Block> = {
    [K in keyof Schema]: KeyComponents<Schema[K], Given> extends infer Of
        ? [TouchedBy<Of, Block>] extends [never]
            ? never
            : Exclude<Of, Known>
        : never
}[keyof Schema] extends infer Joined
    ? [Joined] extends [Block]
        ? Block
        : BlockOf<Schema, Given, Known, Block | Joined>
    : never

/**
 * The table keys that hold a component of the block, which freezes the block.
 *
 * `never` when the block moves no item.
 */
type FrozenBy<Schema, Roles, Given, Block> = {
    [K in TableKeys<Roles> & keyof Schema]: [
        TouchedBy<KeyComponents<Schema[K], Given>, Block>,
    ] extends [never]
        ? never
        : K
}[TableKeys<Roles> & keyof Schema]

/**
 * The shape of a change: the entity, partial, where a name with a `.` is a path. The ruling is that a
 * key name with a `.` is always a path, and the run time reads each name of a change the same way.
 * So a change at a name with a `.` has the type at the path where a key reads that name, and an
 * attribute whose own name holds a `.` gives the name no type. The dotted names are the finite set
 * that the schema reads, and not each path of the entity. An entity with no dotted attribute, under
 * a schema with no such name, keeps the entity, partial.
 */
type ChangeShape<Entity, Schema> = [
    DottedNames<Entity> | Extract<ComponentNames<Schema>, AnyPath>,
] extends [never]
    ? Partial<Entity>
    : Partial<
          WithoutNames<
              Entity,
              DottedNames<Entity> | Extract<ComponentNames<Schema>, AnyPath>
          >
      > & {
          [P in Extract<ComponentNames<Schema>, AnyPath>]?: ValueAt<Entity, P>
      }

/** A key of a member of a union of shapes, without `undefined`. */
type ShapeAt<Shape, K> = Shape extends unknown
    ? K extends keyof Shape
        ? Exclude<Shape[K], undefined>
        : never
    : never

/** A value that holds no names of its own to compare: a function, a binary value, a set, a map, a date. */
type Leaf =
    | ((...args: never[]) => unknown)
    | Uint8Array
    | ReadonlySet<unknown>
    | ReadonlyMap<unknown, unknown>
    | Date

/**
 * `Exact` for the value at one name. A list compares each element with the element of the shape, and
 * keeps the form of the list, a tuple included. A list of a primitive holds no name to compare, so
 * the element is a leaf. A plain object compares its names. A leaf stops the comparison.
 */
type ExactAt<Shape, Candidate> = Candidate extends readonly unknown[]
    ? [Shape] extends [readonly (infer Element)[]]
        ? { [I in keyof Candidate]: ExactAt<Element, Candidate[I]> }
        : Candidate
    : Candidate extends object
      ? [Shape] extends [Leaf]
          ? Candidate
          : [Shape] extends [object]
            ? ExactDeep<Shape, Candidate>
            : Candidate
      : Candidate

/**
 * `Exact`, at each depth. A name that the shape does not hold is refused below a plain object too,
 * because the codec refuses the same object, and below an element of a list.
 */
type ExactDeep<Shape, Candidate> = ExactIn<Chosen<Shape, Candidate>, Candidate>

type ExactIn<Shape, Candidate> = Candidate & {
    [K in keyof Candidate]: K extends EntityNames<Shape>
        ? ExactAt<ShapeAt<Shape, K>, Candidate[K]>
        : never
}

/**
 * The members of a union of shapes that the candidate can be. The codec chooses a member that admits
 * the value, and such a member holds the literal of the value at each literal name. So a member that
 * shares no literal with the candidate at a literal name is not the member of the codec, and dropping
 * the member never refuses a value that the codec admits. A candidate that holds a union of literals
 * keeps each member that holds one of them, and a union with no literal name drops no member.
 *
 * The test is the intersection of the member and the candidate. The rule that it relies on: an
 * intersection of two objects with disjoint unit types at one property reduces to `never`. A member
 * with `k: 'a'` and a candidate with `k: 'b'` give `never`, and a candidate with `k: 'a' | 'b'` does
 * not. The compiler states the rule, and `scripts/consumer` holds the cases that each supported
 * version of the compiler must refuse.
 */
type Chosen<Shape, Candidate> = Shape extends unknown
    ? [Shape & Candidate] extends [never]
        ? never
        : Shape
    : never

/** The attributes of the entity whose own name holds a `.`. */
type DottedNames<E> = Extract<EntityNames<E>, AnyPath>

/** Each member of the entity, without the attributes of the names. */
type WithoutNames<E, Names> = E extends unknown
    ? { [K in keyof E as K extends Names ? never : K]: E[K] }
    : never

/**
 * Nothing, or why a change is refused. A change whose type is a union is one of its options, and
 * the refusal of one option holds for the argument. This is the one site that distributes over the
 * options: each reader below reads one object type, and `keyof` of a union holds the common names
 * only. The refused options are collected first, because `unknown | X` is `unknown` and would
 * delete the refusal.
 */
type ChangeRefusal<Entity, Schema, Roles, Changed, Decided> = (
    Changed extends unknown
        ? OptionRefusal<Entity, Schema, Roles, Changed, Decided>
        : never
) extends infer Refusal
    ? [Refusal] extends [never]
        ? unknown
        : Refusal
    : never

/** The refusal of one option: `never` where the option is accepted. */
type OptionRefusal<Entity, Schema, Roles, Changed, Decided> =
    | UnknownNames<Entity, Changed>
    | Refused<KeyUpdateRefusal<Schema, Roles, Changed, Decided>>

type Refused<R> = unknown extends R ? never : R

/** The names of one option that no variant of the entity holds. */
type UnknownNames<Entity, Changed> = [
    Exclude<keyof Changed, EntityNames<Partial<Entity>>>,
] extends [never]
    ? never
    : ErrorMessage<`[keyUpdates] the entity holds no attribute '${Exclude<keyof Changed, EntityNames<Partial<Entity>>> & string}'`>

type EntityNames<E> = E extends unknown ? keyof E : never

/**
 * Nothing, or why a change is not a union of blocks.
 *
 * The refusal lands on the parameter. A change that lacks a component of a touched key, or that
 * touches a table key, gets a message that names the whole block. Where the block holds a component
 * of a table key, the message names the table key and says that the block is frozen. The block is
 * bound once with `infer`: naming it twice evaluates it twice.
 */
type KeyUpdateRefusal<Schema, Roles, Changed, Decided> = KeyRefusal<
    Schema,
    Roles,
    Changed,
    keyof Decided,
    Changed & Decided
>

type KeyRefusal<Schema, Roles, Changed, Known, Given> = [
    | MissingComponents<Schema, Changed, Known, Given>
    | MovesTheItem<Schema, Roles, Omit<Changed, Known & string>>,
] extends [never]
    ? unknown
    : BlockOf<
            Schema,
            Given,
            Known,
            Exclude<keyof Changed, Known>
        > extends infer Block
      ? [FrozenBy<Schema, Roles, Given, Block>] extends [never]
          ? ErrorMessage<`[keyUpdates] this change touches a key and lacks '${Exclude<Block, HeldBy<Block, keyof Changed | Known>> & string}', which the keys tie to what it writes. Write the whole block`>
          : ErrorMessage<`[keyUpdates] '${FrozenBy<Schema, Roles, Given, Block> & string}' is a table key that holds '${TouchedBy<KeyComponents<Schema[FrozenBy<Schema, Roles, Given, Block> & keyof Schema], Given>, Block> & string}', and the block of this change is frozen: a rewrite would move the item. DynamoDB cannot update a key attribute`>
      : never

/**
 * The value of each attribute that the codec decides, as the codec states it.
 *
 * The type twin of `decided` at run time, and read from the codec as {@link ConstantAttributes}
 * reads the names. The entity can type a decided attribute wider than the codec does, so the
 * entity is not read. A variant spec reads the value that every variant agrees on.
 */
type DecidedValues<Spec> = {
    [K in ConstantAttributes<Spec>]: IsVariantSpec<Spec> extends true
        ? AcrossVariants<Spec, K> extends readonly [unknown, infer Value]
            ? Value
            : unknown
        : ConstantValue<Spec[K & keyof Spec]>
}

/**
 * The attributes whose codec admits exactly one value.
 *
 * Gated on the codec, not the entity type: `TAG: 'PET'` is a type and types are gone by the time a
 * key is built, whereas a codec is still there at runtime. So the signature stops
 * asking for exactly what the implementation can supply. `never` without a codec.
 */
export type ConstantAttributes<Spec> = [Spec] extends [undefined]
    ? never
    : IsVariantSpec<Spec> extends true
      ? AgreedAttributes<Spec>
      : {
            // the constant's *value* and not merely its presence, so that a codec admitting two of
            // them decides neither — which is what `constantOf` answers at runtime. Asking only whether
            // a `constant` was declared had the type promise a component nobody needed to pass,
            // while the implementation went on to demand it
            [K in keyof Spec]: [ConstantPairOf<Spec[K]>] extends [never]
                ? never
                : K
        }[keyof Spec]

/**
 * A spec of variants, as opposed to a spec of attributes.
 *
 * Structural, because the codec is inferred through its `spec` and is itself gone
 * by the time this is asked. Every attribute codec reads and writes; a variant's map of them
 * does not.
 */
type IsVariantSpec<Spec> = [Spec[keyof Spec]] extends [
    // a member declares one attribute either way, and the two say so differently: a codec by its
    // pair, a field by its definition. A variant is a spec rather than a declaration and has neither
    | { readonly unsafeEncode: unknown; readonly unsafeDecode: unknown }
    | { readonly def: Field },
]
    ? false
    : true

/**
 * What one declared attribute decides, as {@link ConstantOf} reads it, with the two presence marks
 * of a field read.
 *
 * The type half of {@link constantOf}: a name that may be absent decides nothing, and a fill value
 * is written always, so what it fills still decides. The constants spec holds the two together.
 */
type ConstantPairOf<C> = C extends {
    readonly def: { readonly mark: 'fill' }
    readonly codec: infer Marked
}
    ? ConstantPairOf<Marked>
    : ConstantOf<C>

/** The value that a constant decides, or `unknown` where the attribute decides none. */
type ConstantValue<C> = [ConstantPairOf<C>] extends [never]
    ? unknown
    : ConstantPairOf<C> extends readonly [unknown, infer Value]
      ? Value
      : unknown

/**
 * A constant, or the fact that there is none.
 *
 * `unknown` rather than `never` because these are unioned across variants: `never` vanishes and
 * would let a variant that decides nothing be outvoted, where `unknown` absorbs. One silent variant
 * is enough.
 */
type ConstantOrAny<C> = [ConstantPairOf<C>] extends [never]
    ? unknown
    : ConstantPairOf<C>

/** What the variants say about one attribute, collapsed. */
type AcrossVariants<Variants, K> = {
    [V in keyof Variants]: K extends keyof Variants[V]
        ? ConstantOrAny<Variants[V][K]>
        : unknown
}[keyof Variants]

/**
 * The attributes every variant decides, and decides the same way.
 *
 * The rule a union needs, and the same rule one map needs — "exactly one value" — asked of the
 * variants together rather than of a single codec. `TAG: string('PAYMENT')` in every variant is
 * decided; a discriminator is not, because deciding it is the variants' whole disagreement.
 *
 * `keyof Variants[keyof Variants]` is the attributes *shared* by every variant, because `keyof` of
 * a union is the intersection of its keys — an attribute one variant lacks is not one they agree on.
 */
type AgreedAttributes<Variants> = {
    [K in keyof Variants[keyof Variants]]: AcrossVariants<
        Variants,
        K
    > extends infer Said
        ? // bound once: what the variants say is asked for twice — is it a string at all, and is it
          // one string — and answering it walks every variant
          [Said] extends [readonly [unknown, unknown]]
            ? IsUnion<Said> extends true
                ? never
                : K
            : never
        : never
}[keyof Variants[keyof Variants]]

/**
 * A built key, as the attribute that carries it.
 *
 * A key attribute of DynamoDB is `S`, `N` or `B`. A composite key is a joined string, so it is `S`.
 * A key of one attribute carries the value of that attribute: a string is `S`, a number is `N`, and
 * a `Uint8Array` is `B`, so an `N` sort key orders by number. `native` writes the value, so a value
 * that the store refuses is refused here too. The refusal names the key and never the value.
 */
const asKey = (name: string, value: unknown): Result<Carrying<KeyMember>> => {
    const written = keyValueOf(value)
    if (typeof written === 'string' && written !== '')
        return carrying('S', written)
    if (written instanceof DynamoNumber) return carrying('N', written.digits)
    if (written instanceof Uint8Array && written.length > 0)
        return carrying('B', written)
    return notAKey(name)
}

/**
 * The refusal of a separator passed as the bare second argument. The type refuses the form, and a
 * caller without the type would otherwise get keys joined with the default.
 */
const refuseBareSeparator = (): never => {
    throw new RotoriseError(
        'tableEntry takes the separator in the options: pass { separator }, not a bare string',
    )
}

/**
 * The value that `toEntry` holds for a carried key: the carrier that the AWS SDK marshaller
 * (`marshall` of `@aws-sdk/util-dynamodb`) writes as the member of `toItem`. `S` holds the string,
 * and `B` holds the `Uint8Array`. `N` holds a `number` where the number is within the safe integer
 * range and equals the numeral, because DynamoDB normalises a number on write, so `1e-7` and
 * `0.0000001` are one number. Otherwise `N` holds a `bigint` where the numeral is an integer, which
 * the marshaller writes in full. A numeral that is no integer and that no `number` holds exactly has
 * no form that the marshaller writes, so the refusal is an expected refusal of the data: it points to
 * `toItem`, which writes the numeral as the attribute that it is.
 */
const heldKey = (
    name: string,
    key: Carrying<KeyMember>,
): Result<string | number | bigint | Uint8Array> => {
    if ('S' in key) return key.S
    if ('B' in key) return key.B
    const numeral = key.N
    const held = Number(numeral)
    if (Math.abs(held) <= Number.MAX_SAFE_INTEGER) {
        const same = DynamoNumber.fromNumber(held)
        if (!(same instanceof CodecError) && same.digits === numeral)
            return held
    }
    if (/^-?\d+$/.test(numeral)) return BigInt(numeral)
    return keyRefusal(
        `'${name}' holds a number that the AWS SDK marshaller cannot write: it is no integer, and no JS number holds it exactly. Read the key from toItem, which writes it as the attribute that it is.`,
    )
}

/**
 * The refusal of a key, as a value. The kind `key` marks a refusal of a key that no other kind
 * names, and `separator`, `decided` and `rewrite` mark the refusals that have their own kind. The
 * codec gives a refusal of another kind, so a reader tells a refusal of a key from a refusal of the
 * codec by the kind.
 */
const keyRefusal = (
    message: string,
    kind: CodecError['kind'] = 'key',
): CodecError => new CodecError(message, kind)

/** The refusal of a key value that DynamoDB cannot store. It names the key and holds no value. */
const notAKey = (name: string): CodecError =>
    keyRefusal(
        `'${name}' is built from a value that DynamoDB cannot store as a key. A key is a non-empty string, a number, or a non-empty Uint8Array.`,
    )

/** The term of a slot: a codec, or a field that marks a codec. */
const termOfSlot = (slot: ObjectSlot): Term => {
    const def = slot.def
    return 'mark' in def ? def.t : def
}

/**
 * The attribute that the first slot which writes the value gives, or the refusal of the last slot,
 * or `undefined` where no slot holds the field. A slot is a codec, or a field that marks a codec.
 */
const keyAttribute = (
    slots: readonly ObjectSlot[],
    value: unknown,
): AttributeValue | CodecError | undefined => {
    let refused: CodecError | undefined
    for (const slot of slots) {
        // a field that marks a codec holds it at `codec`, and `ObjectSlot` does not declare that member (TS18046 on `unknown`).
        const codec = ('codec' in slot ? slot.codec : slot) as {
            readonly encode: (value: unknown) => AttributeValue | CodecError
        }
        const written = codec.encode(value)
        if (!(written instanceof CodecError)) return written
        refused = written
    }
    return refused
}

/**
 * A key as the attribute that an encoding wrote: `S`, `N` or `B`, and a refusal of any other member.
 * DynamoDB refuses an empty `S` or `B` value at a key of a table or an index, so the empty value is
 * refused here too. The refusal names the key and holds no value.
 */
const keyOfAttribute = (
    name: string,
    written: AttributeValue | CodecError,
): Result<Carrying<KeyMember>> => {
    if (!(written instanceof CodecError)) {
        const member = memberOf(written)
        if (member === 'S' && typeof written.S === 'string' && written.S !== '')
            return carrying('S', written.S)
        if (member === 'N' && typeof written.N === 'string')
            return carrying('N', written.N)
        if (
            member === 'B' &&
            written.B instanceof Uint8Array &&
            written.B.length > 0
        )
            return carrying('B', written.B)
    }
    return notAKey(name)
}

/**
 * The named members are present and callable.
 *
 * One object check instead of three, but the point is the `keys` parameter: it is
 * `(keyof T & string)[]`, so the names a probe looks for are checked against the type that declares
 * them. These predicates decide which branch a codec argument takes. A probe that looks for
 * `'unsafeEncodePartial'` as a bare string keeps compiling after a rename of `unsafeEncodePartial`
 * on {@link ItemCodec}, and then matches nothing, which sends every codec down the "this is a
 * spec" branch.
 */
const callable = <T>(
    value: unknown,
    keys: readonly (keyof T & string)[],
): value is T =>
    typeof value === 'object' &&
    value !== null &&
    keys.every(
        (key) => typeof (value as Record<string, unknown>)[key] === 'function',
    )

/** An erased item codec — what {@link isItemCodec} narrows to, and all this layer uses. */
type ItemCodecRuntime = ItemCodec<
    Record<string, unknown>,
    Record<string, ObjectSlot>
>

/**
 * An item codec, as opposed to any other codec that could be passed here.
 *
 * `rest` is what separates one: a union of maps has `unsafeEncode`, `unsafeDecode` and even `unsafeEncodePartial`,
 * but no single set of attributes, and so no open entry for an attribute that the set lacks. Checking the member this actually uses is what
 * keeps a wrong argument a reported error rather than a `TypeError` two lines later.
 */
const isItemCodec = (value: unknown): value is ItemCodecRuntime =>
    callable<ItemCodecRuntime>(value, ['unsafeEncodePartial']) &&
    'rest' in value

/** Anything that reads and writes an attribute — the shape a spec is *not*. */
const isCodecLike = (value: unknown): value is AnyCodec =>
    callable<AnyCodec>(value, ['unsafeEncode', 'unsafeDecode'])

/**
 * An erased tagged codec: the spec of each variant, keyed by the tag of the variant.
 *
 * `TaggedCodec` is the erased form that a signature admits, and it holds no `encodePartial`.
 * Every tagged codec that the library builds has one, and the discriminator of a patch chooses the
 * variant, so the guard asks for it.
 */
type TaggedRuntime = TaggedCodec<
    Record<string, unknown>,
    Record<string, Record<string, ObjectSlot>>
> & {
    readonly encodePartial: (
        patch: Record<string, unknown>,
    ) => AttributeMap | CodecError
    readonly variantOf: (
        item: Record<string, unknown>,
    ) => ItemCodecRuntime | CodecError
    readonly variants: () => readonly ItemCodecRuntime[]
}

/**
 * The readers of a path that a codec carries, or nothing. The item codec and the tagged codec of the
 * library carry them, and a codec that a caller builds by hand may not.
 */
const carriedReads = (codec: object): PathReads | undefined =>
    // a slot is a symbol that no published type declares, and the codec layer writes it
    (codec as { readonly [readSlot]?: PathReads })[readSlot]

/** The readers of a path of a codec that the entry accepted. The entry refuses a codec with none at construction. */
const pathReadsOf = (codec: object): PathReads => {
    const reads = carriedReads(codec)
    if (reads === undefined) {
        throw new RotoriseError(
            'a codec of the entry carries no reader of paths. The entry refuses such a codec at construction',
        )
    }
    return reads
}

/** A codec that decides its variant from the item, rather than having one set of attributes. */
const isTagged = (value: unknown): value is TaggedRuntime =>
    callable<TaggedRuntime>(value, [
        'unsafeEncode',
        'unsafeDecode',
        'encodePartial',
        'variantOf',
        'variants',
    ]) && typeof value.discriminator === 'string'

/**
 * Whether two values are one constant, for a change that writes a decided attribute and for the
 * variants of a tagged codec that decide one.
 *
 * A primitive constant is compared as it is. A constant that an adapter puts back, such as a
 * decimal, is an object, so two of them are the same when they print the same: the key is built
 * from that print.
 */
const sameConstant = (written: unknown, constant: unknown): boolean =>
    Object.is(written, constant) ||
    (typeof written === 'object' &&
        written !== null &&
        typeof constant === 'object' &&
        constant !== null &&
        String(written) === String(constant))

/**
 * The constant that a slot decides at a component. A throw of the adapter of a caller is a bug of
 * the caller, and the entry refuses at construction with the component and the original error as
 * the cause. A refusal that the adapter returns decides nothing.
 */
const decidedBy = (component: string, slot: ObjectSlot): unknown => {
    try {
        return constantOf(slot)
    } catch (cause) {
        throw new RotoriseError(
            `'${component}' is a key component under the adapter of a caller, and the adapter threw while the entry read the constant of the attribute. A throw of caller code is a bug in the adapter, and a refusal is a returned value.`,
            'refused',
            { cause },
        )
    }
}

/**
 * The value every variant writes at this attribute, when they all write the same one.
 *
 * The rule for a union is the rule for one codec, asked of each variant: one value, or none. A
 * variant that decides nothing, one that lacks the attribute, and two that disagree all answer the
 * same way — nothing is decided, so the caller is asked, as it was before any of this.
 */
const agreedConstant = (codec: TaggedRuntime, component: string): unknown => {
    let agreed: unknown
    for (const name of Object.keys(codec.spec)) {
        const found = own(codec.spec, name)?.[component]
        const value = found && decidedBy(component, found)
        if (value === undefined) return undefined
        if (agreed === undefined) agreed = value
        else if (!sameConstant(agreed, value)) return undefined
    }
    return agreed
}

/**
 * The attributes a key is built from, at runtime.
 *
 * The mirror of {@link KeyComponents}, and the two must agree: the type decides what `keyUpdates`
 * *asks* for, this decides what it actually *needs*. Exported so that agreement can be asserted
 * rather than assumed — a spec shape one walk learns and the other does not is a key that is either
 * demanded without being used, or used without being demanded.
 *
 * `given` narrows a discriminated spec: when the discriminant's value is known, only that variant's
 * components are needed, because the others describe an item this is not.
 */
export const keyComponents = (
    spec: unknown,
    given: Record<string, unknown> = {},
): readonly (readonly string[])[] => [
    ...componentsOf(readPaths('the spec', spec), given, valueAt).components,
]

/**
 * The one walk, which also says whether a discriminant chose anything along the way.
 *
 * Walks the shapes a schema entry can take: a bare attribute name, a list of them, a list carrying
 * records, and a discriminated spec, whose discriminator is itself a component because it
 * chooses which list applies.
 *
 * `narrows` is what lets a key be walked once at declaration instead of once per update: without a
 * discriminator the answer cannot depend on the item, so there is nothing to recompute. With one, it
 * can, and it is.
 */
const componentsOf = (
    spec: unknown,
    given: Record<string, unknown>,
    read: KeyNameReader,
): { components: ReadonlySet<Path>; narrows: boolean } => {
    const components = new Set<Path>()
    let narrows = false

    const walk = (value: unknown): void => {
        if (value === null || value === undefined) return
        // the entry wrote each name and each path of the spec as a record with `at`
        if (isWhole(value)) {
            components.add(value.at)
            return
        }
        if (Array.isArray(value)) {
            for (const entry of value) {
                const named = componentOf(entry)
                if (named !== undefined) components.add(named.at)
            }
            return
        }
        if (typeof value !== 'object') return

        // the destructure reads `discriminator` after a `typeof` test, and reads `spec` through `Object.values` and `Object.hasOwn`,
        // which take any value. The checker gives `object` no such members (TS2339 on `{}`).
        const { discriminator, spec: variants } = value as {
            discriminator?: unknown
            spec?: Record<string, unknown>
        }
        if (!isNames(discriminator)) return
        components.add(discriminator)
        narrows = true

        // the discriminant chooses which list applies, so when its value is known only that
        // variant's components are needed — the others describe an item this is not
        const chosen = read(given, discriminator)
        if (!isValue(chosen)) {
            for (const variant of Object.values(variants ?? {})) walk(variant)
            return
        }
        // an own property, so a value that names a property of the prototype names no variant
        if (variants !== undefined && Object.hasOwn(variants, String(chosen)))
            walk(variants[String(chosen)])
    }

    walk(spec)
    return { components, narrows }
}

type PlainComponent = string | number | bigint | boolean | null | undefined

/**
 * The name of a component that prints the stored value: a bare name, and the name of a record that
 * holds no function. A tag changes the label only. A transform prints what the function
 * gives, so the name of a transform is no component of this kind.
 */
type StoredName<C> = C extends string | number
    ? `${C}`
    : C extends { readonly at: infer P extends string | number | PathTuple }
      ? C extends { readonly value: unknown }
          ? never
          : `${AtText<P> & (string | number)}`
      : never

/**
 * The names that a key spec uses as a component: each name of a list, at any depth of a match. A
 * name that stands alone is a key of one attribute, and `ValidateLeaf` owns that name.
 */
type ComponentsOf<Spec> = Spec extends readonly unknown[]
    ? StoredName<Spec[number]>
    : Spec extends { readonly spec: infer Arms }
      ? ComponentsOf<Arms[keyof Arms]>
      : Spec extends { readonly cases: infer C }
        ? ComponentsOf<ArmOfCases<C>>
        : never

/** The names that the specs of `Schema` use as a component. One test of the union is the cheap path. */
type ComponentNames<Schema> = {
    [K in keyof Schema]: ComponentsOf<Schema[K]>
}[keyof Schema]

/** The value of each name of a union of names, one by one: a name that is a path reads at the path. */
type ValuesOfNames<E, Names> = Names extends unknown
    ? ValueOfKey<E, Names>
    : never

/** The refusal of one component, by the type of its value: an object prints as its `toString`. */
type RefuseObject<
    E,
    Name extends string,
    Own extends string,
> = unknown extends ValueOfKey<E, Name>
    ? unknown
    : [ValueOfKey<E, Name>] extends [PlainComponent]
      ? unknown
      : ErrorMessage<`[tableEntry] '${Name}' holds an object, and ${Own} prints its toString. Give the attribute a codec that writes text or a number`>

/**
 * The refusals of a key spec, on the component that is wrong, in a list and in each arm of a match.
 * `Refuse` reads one name. `E` is the entity and `Enc` the attributes that the codec writes, or
 * `never` for an entry with no codec.
 */
type RefuseComponents<E, Enc, CodecSpec, Spec> = Spec extends readonly unknown[]
    ? {
          [I in keyof Spec]: [StoredName<Spec[I]>] extends [never]
              ? unknown
              : RefuseComponent<E, Enc, CodecSpec, StoredName<Spec[I]>>
      }
    : Spec extends { readonly spec: infer Arms }
      ? {
            spec: {
                [L in keyof Arms]: RefuseComponents<E, Enc, CodecSpec, Arms[L]>
            }
        }
      : Spec extends { readonly cases: infer C }
        ? {
              cases: {
                  [I in keyof C]: C[I] extends readonly [unknown, infer Branch]
                      ? readonly [
                            unknown,
                            RefuseComponents<E, Enc, CodecSpec, Branch>,
                        ]
                      : unknown
              }
          }
        : unknown

/**
 * One component. An entry with no codec prints the value, so an object is refused. An entry with a
 * codec prints the text that the codec writes, so a member other than `S` and `N` is refused: a
 * list, a map and a boolean print nothing. A path reads the member that the codec writes at the
 * path, and a path that the codec cannot address is refused with the reason of `at`.
 */
type RefuseComponent<E, Enc, CodecSpec, Name extends string> = [Enc] extends [
    never,
]
    ? RefuseObject<E, Name, 'an entry with no codec'>
    : Name extends `${string}.${string}`
      ? // a name with a `.` is a path, so the codec writes the member at the path
        CodecMemberAtPath<CodecSpec, Name> extends infer M
          ? [M] extends [never]
              ? ErrorMessage<NoPathComponent<Name>>
              : [Exclude<M, 'S' | 'N'>] extends [never]
                ? unknown
                : ErrorMessage<`[tableEntry] '${Name}' is a component, and the codec writes it as ${Exclude<M, 'S' | 'N'> & string}. A component is text or a number: write the attribute as S or N`>
          : never
      : [Exclude<CodecMember<Enc, Name>, 'S' | 'N'>] extends [never]
        ? unknown
        : ErrorMessage<`[tableEntry] '${Name}' is a component, and the codec writes it as ${Exclude<CodecMember<Enc, Name>, 'S' | 'N'> & string}. A component is text or a number: write the attribute as S or N`>

/**
 * The refusal of a component that cannot print as one key segment. The refusal lands on the
 * component. A component of a type that the check cannot read (`unknown`) passes, and so does an
 * entry with an open codec, which states no name that can be found. The cheap path is one test of
 * the union of names.
 */
type ValidateComponents<Schema, E, CodecSpec, CodecRest> =
    string extends keyof Schema
        ? unknown
        : [CodecSpec] extends [undefined]
          ? [ValuesOfNames<E, ComponentNames<Schema>>] extends [PlainComponent]
              ? unknown
              : {
                    [K in keyof Schema]: RefuseComponents<
                        E,
                        never,
                        never,
                        Schema[K]
                    >
                }
          : string extends keyof EncodedAttributes<CodecSpec, CodecRest>
            ? unknown
            : [
                    Exclude<
                        CodecMember<
                            EncodedAttributes<CodecSpec, CodecRest>,
                            ComponentNames<Schema>
                        >,
                        'S' | 'N'
                    >,
                ] extends [never]
              ? [Extract<ComponentNames<Schema>, AnyPath>] extends [never]
                  ? unknown
                  : RefuseEach<Schema, E, CodecSpec, CodecRest>
              : RefuseEach<Schema, E, CodecSpec, CodecRest>

/** The refusals of each key of a schema, over the text view of the entity and the codec. */
type RefuseEach<Schema, E, CodecSpec, CodecRest> = {
    [K in keyof Schema]: RefuseComponents<
        TextView<E, CodecSpec>,
        EncodedAttributes<CodecSpec, CodecRest>,
        CodecSpec,
        Schema[K]
    >
}

/**
 * Whether a literal separator holds more than one character. A plain `string` is no literal, so the
 * type cannot tell and the run time refuses it. The type counts UTF-16 units and the run time counts
 * code points.
 */
type ManyCharacters<S extends string> = string extends S
    ? false
    : S extends `${infer _Head}${infer Rest}`
      ? '' extends Rest
          ? false
          : true
      : false

/**
 * The refusal of a record of attributes where a codec is wanted. A built codec carries the readers
 * of a path, and a record carries none, so the entry takes no record. A built codec states its own
 * decoded type, so it passes unchecked here.
 */
type BuiltCodecOnly<S> = [S] extends [undefined]
    ? unknown
    : S extends { readonly [itemMark]: true }
      ? unknown
      : ErrorMessage<'[tableEntry] a record of attributes is no codec. Pass a codec that `item` builds, as item(object({ ... }))'>

/**
 * A built item codec that decodes to the entity or to a narrower type. The decode side is
 * covariant, so a narrower decoded type passes. The encode side takes the entity at the call, and a
 * codec of a narrower type refuses a value outside it as a value, so the encode parameters are not
 * compared.
 */
type NarrowerItemCodec<Entity, Spec, Rest> = Omit<
    ItemCodec<Entity, Spec, Rest>,
    'encode' | 'unsafeEncode' | 'encodePartial' | 'unsafeEncodePartial'
> & {
    readonly encode: (this: Closed, item: never) => unknown
    readonly unsafeEncode: (this: Closed, item: never) => unknown
    readonly encodePartial: (this: Closed, patch: never) => unknown
    readonly unsafeEncodePartial: (this: Closed, patch: never) => unknown
}

/**
 * The refusal of a field of the codec that the entity does not admit. Each message names the field.
 * A field that decodes to a type outside the entity's type, a field the entity lacks, and an
 * attribute of the entity that the codec omits are each refused at the field.
 */
type FieldsCheck<E, S> = [S] extends [undefined]
    ? unknown
    : [LackedBy<E, S>] extends [never]
      ? [MismatchedIn<E, S>] extends [never]
          ? [Exclude<KnownKeys<E>, keyof S>] extends [never]
              ? unknown
              : ErrorMessage<`[tableEntry] the codec omits '${Exclude<KnownKeys<E>, keyof S> & string}'`>
          : ErrorMessage<`[tableEntry] '${MismatchedIn<E, S> & string}' decodes to a type that the entity does not admit`>
      : ErrorMessage<`[tableEntry] the entity has no attribute '${LackedBy<E, S> & string}'`>

/** The fields of the codec that the entity lacks. */
type LackedBy<E, S> = Exclude<keyof S, keyof E>

/** The fields of the codec that decode to a type outside the type of the entity. */
type MismatchedIn<E, S> = {
    [K in keyof S & keyof E]: [
        Pick<ObjectOf<S>, K & keyof ObjectOf<S>>,
    ] extends [Pick<E, K>]
        ? never
        : K
}[keyof S & keyof E]

/**
 * Whether the option `codec` is refused at the codec: the entity is a union, and the codec names no
 * variant.
 *
 * The call has two failing arguments, and the compiler reports the first. The key carriers come
 * first, and an untagged codec gives them no member to read. The key carriers step aside here, so
 * the one error lands at the option `codec`, where the cause is.
 */
type CodecRefused<Entity, CodecSpec> = IsUnion<Entity> extends true
    ? [CodecSpec] extends [undefined]
        ? false
        : [CodecSpec] extends [{ readonly discriminator: unknown }]
          ? false
          : [CodecSpec] extends [Untagged<infer _Item, infer _Specs>]
            ? true
            : false
    : false

/**
 * The option `codec` of an entity that is a union. A tagged codec gives a spec of variants. A record
 * of codecs names the attributes of one variant, so the entity needs a codec `union` built with a
 * discriminator. The record is a member of the option, so the call infers `CodecSpec` from it, and
 * the one error lands at the option `codec`, with the text first.
 */
type TaggedOrRefused<Entity, CodecSpec> = undefined extends CodecSpec
    ? TaggedCodec<Entity, CodecSpec>
    : IsVariantSpec<CodecSpec> extends true
      ? TaggedCodec<Entity, CodecSpec>
      : ErrorMessage<'[tableEntry] an entity that is a union takes a codec `union` built with a discriminator, because a record of codecs states the attributes of one variant'> &
            CodecSpec

/**
 * Entry point for defining a DynamoDB table schema with Rotorise.
 *
 * @template Entity The base entity type that this table represents.
 * @returns A builder function that accepts the schema and an optional separator.
 *
 * Note: the double-call `<Entity>()(schema)` is required for partial type parameter inference.
 *
 * @example
 * const userTable = tableEntry<User>()({
 *   PK: ["orgId", "id"],
 *   SK: "role"
 * })
 */
export const tableEntry =
    <
        const Entity extends Record<string, unknown>,
        /**
         * The row this entry must write, to be told when it stops writing it.
         *
         * The second slot for the same reason it is `item`'s: the pin is the thing most often
         * reached for, and one place for it across the API is worth more than saving a `never` at
         * the rare call that needs {@link KeyedBy} too.
         *
         * Pinned against the whole *row* — the attributes the codec writes and the keys the schema
         * computes — because that is what a table holds and what a team diffs in review. A shape
         * that is only the attributes would not notice a key changing name.
         */
        Pinned = never,
        /**
         * The attributes a key may be built from, when that is not the whole entity.
         *
         * Only useful for an entity carrying a string index signature, and necessary there. Such an
         * entity states no findable attribute names — `keyof` collapses them into `string` — so a
         * schema checked against it is checked against nothing: `['nonsense']` is as valid as
         * `['id']`, and a key built from an attribute that does not exist is a wrong index entry
         * rather than an error. Naming the closed part restores the check, and costs nothing,
         * because it is the type the entity was built from:
         *
         * ```ts
         * type MetaKeys = { TAG: 'META'; id: string }
         * type Meta = MetaKeys & { [key: string]: unknown }
         *
         * tableEntry<Meta, MetaKeys>()({ PK: ['id'], SK: ['TAG'] }, { codec })
         * ```
         */
        const KeyedBy extends Record<string, unknown> = Entity,
    >() =>
    <
        const Schema extends Record<string, FullKeySpec<KeyedBy>>,
        const CodecSpec extends Record<string, unknown> | undefined = undefined,
        const CodecRest = undefined,
        Separator extends string = '#',
        const Roles extends
            | KeyRoles<keyof Schema & string>
            | undefined = undefined,
        const Indexes extends
            | Readonly<Record<string, KeyRoles<keyof Schema & string>>>
            | undefined = undefined,
    >(
        schema: Schema &
            ValidatePaths<Schema, KeyedBy> &
            ValidateRecords<Schema> &
            ValidateCarriers<Schema, KeyedBy, CodecSpec, CodecRest> &
            ValidateKeyNames<Schema, CodecSpec, CodecRest> &
            ValidateComponents<Schema, KeyedBy, CodecSpec, CodecRest>,
        ...[options]: [Separator] extends ['']
            ? [ErrorMessage<'Separator must not be an empty string'>]
            : ManyCharacters<Separator> extends true
              ? [ErrorMessage<'Separator must be one character'>]
              : [
                    /**
                     * Everything else this entry needs, each in a named slot.
                     *
                     * The separator is a slot and not a bare string. A parameter typed
                     * `Separator | {...}` makes the object a candidate for `Separator`, the candidate
                     * fails the constraint, and the inference falls back to `string`: every key of an
                     * entry with options then typed as `${string}` in place of the default `'#'`. One
                     * shape gives `Separator` one inference site, so a missing separator takes the
                     * default.
                     */
                    options?: {
                        /**
                         * The attributes, as a codec built with `item`.
                         *
                         * A record of attributes is no codec, and the entry refuses it. The
                         * entry reads a path through the codec, so the codec carries the readers
                         * of a path, and a bundle of an entry with no codec holds none.
                         *
                         * Where the entity is a union this must be a codec `union` built with
                         * a discriminator, for the reason `item` refuses one: a single map of
                         * attributes names one variant's, and the type would let the others
                         * through it. That is worse here than it is there, because a
                         * discriminant is usually a key component, so the mis-description lands
                         * in an index rather than in a field.
                         */
                        readonly codec?: IsUnion<Entity> extends true
                            ? TaggedOrRefused<Entity, CodecSpec>
                            :
                                  | (CodecSpec &
                                        BuiltCodecOnly<NoInfer<CodecSpec>>)
                                  | (FieldsCheck<Entity, NoInfer<CodecSpec>> &
                                        NarrowerItemCodec<
                                            Entity,
                                            CodecSpec,
                                            CodecRest
                                        > &
                                        Closed)
                        readonly separator?: Separator
                        /**
                         * The keys that address the item: the partition key and the sort key.
                         *
                         * `keyUpdates` refuses a change that touches either, because DynamoDB
                         * cannot update a key attribute of the table. `keys` with no names
                         * builds these.
                         */
                        readonly key?: Roles & DistinctRoles<Roles>
                        /**
                         * The keys of each secondary index, by the name of the index: the
                         * partition key and the sort key. `keyCondition` with the name of an
                         * index builds the condition of a query on that index.
                         */
                        readonly indexes?: Indexes & DistinctIndexes<Indexes>
                    } & WritesRow<
                        Pinned,
                        Entity,
                        ExpandCases<Schema>,
                        CodecSpec,
                        CodecRest,
                        Separator
                    >,
                ]
    ): TableEntryDefinition<
        Entity,
        ExpandCases<Schema>,
        Separator,
        CodecSpec,
        CodecRest,
        Roles,
        Indexes
    > => {
        // the type of `options` holds an `ErrorMessage` where a call gives a bare separator (TS2339). `refuseBareSeparator`
        // throws for a text, so the value that stays is the options record.
        const {
            codec: codecSpec,
            separator,
            key: roles,
            indexes,
        } = (
            typeof options === 'string'
                ? refuseBareSeparator()
                : (options ?? {})
        ) as {
            codec?: unknown
            separator?: Separator
            key?: KeyRoles
            indexes?: Readonly<Record<string, KeyRoles>>
        }

        const sep = separator ?? '#'
        if (sep === '' || typeof sep !== 'string') {
            throw new RotoriseError('Separator must not be an empty string')
        }
        // the model has one separator character: a longer separator joins two lists to one key
        if (Array.from(sep).length !== 1) {
            throw new RotoriseError('Separator must be one character')
        }

        const expanded = Object.fromEntries(
            Object.entries(schema).map(([name, spec]) => [
                name,
                expandCases(readPaths(name, spec)),
            ]),
        )

        // the names that roles give, in role order. A role that names no key, or one key in two
        // roles, addresses no item, so construction refuses it as the type does
        const namesOf = (where: string, given: KeyRoles): string[] => {
            const names =
                given.sort === undefined
                    ? [given.partition]
                    : [given.partition, given.sort]
            for (const name of names) {
                if (!Object.hasOwn(expanded, name)) {
                    throw new RotoriseError(
                        `${where} names '${name}', which is no key of the schema`,
                    )
                }
            }
            if (given.sort !== undefined && given.sort === given.partition) {
                throw new RotoriseError(
                    `${where} names '${given.sort}' as the sort key and the partition key`,
                )
            }
            return names
        }
        const tableKeyNames =
            roles === undefined ? [] : namesOf('the key option', roles)
        for (const [index, given] of Object.entries(indexes ?? {}))
            namesOf(`the index '${index}'`, given)

        const readItem = valueAt
        const readGiven = givenFrom(readItem)

        const buildKey = key()(
            expanded as never,
            sep,
            (path, value, given, alone) =>
                storedText(path, value, given, alone),
        )

        /** The builder of an update: it reads the given item by the written name first, as `given` of the model does. */
        const buildGiven = key()(
            expanded as never,
            sep,
            (path, value, given, alone) =>
                storedText(path, value, given, alone),
            readGiven,
        )

        /**
         * A built codec carries its own options; a spec takes the defaults.
         *
         * Asked once each, in the order the three answers actually rank: a codec this layer can
         * use, a codec it cannot, or a spec. The probes used to run twice — once to reject and once
         * to choose — which is two chances for the two lists to disagree about what a codec is.
         */
        const attributes: ItemCodecRuntime | TaggedRuntime | undefined =
            (() => {
                if (codecSpec === undefined) return undefined
                if (isItemCodec(codecSpec) || isTagged(codecSpec)) {
                    if (carriedReads(codecSpec) === undefined) {
                        throw new RotoriseError(
                            'the codec passed here carries no reader of paths, and a key component is read by path. Build the codec with `item` or `tagged`, and pass that codec',
                        )
                    }
                    return codecSpec
                }
                if (isCodecLike(codecSpec)) {
                    throw new RotoriseError(
                        'the codec passed here is neither an item codec nor a tagged one. A union of maps only knows which attributes an item has once it knows which variant the item is, so it has to be able to say — which is what `tagged` adds and a bare union codec does not.',
                    )
                }
                throw new RotoriseError(
                    'the codec passed here is no codec. A record of attributes is no codec: wrap the record, as `item(object({ ... }))`, and pass that',
                )
            })()

        /**
         * The value a component is already decided to have, or `undefined` if it is not.
         *
         * How a constant is read depends on the *codec*, which does not change between components,
         * so the choice is made once rather than at each one.
         */
        const constantAt =
            attributes === undefined
                ? undefined
                : isTagged(attributes)
                  ? (component: Path) =>
                        agreedConstant(attributes, decidedName(component))
                  : (component: Path) => {
                        // the spec and not the codec that a member marks:
                        // the two marks are the answer here, so the declaration is what is read.
                        // A component meets a decided attribute through its first name
                        const found = own(
                            attributes.spec,
                            decidedName(component),
                        )
                        return found && decidedBy(shown(component), found)
                    }

        /**
         * What the codec decides, so nobody has to pass it.
         *
         * Read from the components the schema actually builds keys from — a constant on an attribute
         * no key mentions is not a fact about any key.
         */
        const decided: Record<string, unknown> = {}

        /**
         * One key, with everything knowable about it before any item exists.
         *
         * The schema is walked once here rather than once per key per update, and `decided` is
         * filled from the same walk. A key whose components a discriminant chooses is the one that
         * must still be walked per update, and says so — see {@link componentsOf}.
         */
        const keys = Object.keys(expanded).map((name) => {
            const spec = expanded[name]
            const { components, narrows } = componentsOf(spec, {}, valueAt)
            if (constantAt) {
                for (const component of components) {
                    const value = constantAt(component)
                    if (value !== undefined)
                        decided[decidedName(component)] = value
                }
            }
            return {
                name,
                spec,
                ofTable: tableKeyNames.includes(name),
                fixed: narrows ? undefined : components,
            }
        })

        const quoted = (names: Iterable<Path>) =>
            [...names].map((x) => `'${shown(x)}'`).join(', ')

        /** Whether the codec decides a component: a component meets a decided attribute through its first name. */
        const isDecided = (component: Path): boolean =>
            Object.hasOwn(decided, decidedName(component))

        /**
         * `touched` of `KeyDef`, as the model states it in `KeyUpdate`: the component that this change
         * carries, which is what rewrites a key. A component that the codec decides is never carried.
         * This is the one statement of the predicate: the step of a key and the message of a refusal
         * both read it.
         */
        const touchedBy = (changed: Record<string, unknown>) => {
            const written = Object.keys(changed).map(pathOfName)
            return (component: Path) =>
                relatedToAny(component, written) && !isDecided(component)
        }

        /**
         * The attributes that the keys tie to the change, the change included.
         *
         * The runtime half of {@link BlockOf}. Two attributes are tied when a key holds both, so the
         * walk repeats until no key adds an attribute. A component that the codec decides joins no key.
         */
        const blockOf = (
            changed: Record<string, unknown>,
            given: Record<string, unknown>,
        ): Path[] => {
            const block = Object.keys(changed)
                .filter((name) => !Object.hasOwn(decided, name))
                .map(pathOfName)
            for (let grew = true; grew; ) {
                grew = false
                for (const key of keys) {
                    const components =
                        key.fixed ??
                        componentsOf(key.spec, given, readGiven).components
                    if (![...components].some((c) => relatedToAny(c, block)))
                        continue
                    for (const component of components) {
                        if (
                            isDecided(component) ||
                            block.some((held) => samePath(held, component))
                        )
                            continue
                        block.push(component)
                        grew = true
                    }
                }
            }
            return block
        }

        /**
         * The error of a step that refuses: the `Refusal` of the model in `KeyUpdate`, with the key
         * that refused.
         *
         * The message names the key that refused first. Where the block of the change meets a table
         * key, the message then names that table key and says why its block is frozen.
         */
        const refusal = (
            changed: Record<string, unknown>,
            given: Record<string, unknown>,
            step: {
                key: string
                ofTable: boolean
                components: ReadonlySet<Path>
            },
        ): CodecError => {
            const block = blockOf(changed, given)
            const touched = [...step.components].filter(touchedBy(changed))
            const givenNames = Object.keys(given).map(pathOfName)
            const missing = [...step.components].filter(
                (c) => !holdsPath(c, givenNames),
            )
            const head = step.ofTable
                ? `'${step.key}' is the table's own key and is built from ${quoted(step.components)}. This change writes ${quoted(Object.keys(changed).map(pathOfName))}.`
                : `'${step.key}' is built from ${quoted(step.components)} and this change touches ${quoted(touched)}, so it has to be rebuilt, but ${quoted(missing)} ${missing.length === 1 ? 'is' : 'are'} not given.`
            for (const key of keys) {
                if (!key.ofTable) continue
                const components =
                    key.fixed ??
                    componentsOf(key.spec, given, readGiven).components
                const held = [...components].filter((c) =>
                    relatedToAny(c, block),
                )
                if (held.length === 0) continue
                return keyRefusal(
                    `${head} The keys tie ${step.ofTable ? 'it' : 'the change'} to ${quoted(block)}, and the block holds ${quoted(held)} of '${key.name}'. A table key freezes its block, because rewriting the block would move the item and DynamoDB cannot update a key attribute. Write the new item and delete the old one.`,
                    'rewrite',
                )
            }
            const needed = [...block].filter((c) => !holdsPath(c, givenNames))
            return keyRefusal(
                `${head} The keys tie ${quoted(block)} together. Write ${quoted(needed)} in the change.`,
                'rewrite',
            )
        }

        /**
         * The member that the codec stores at a field, or `undefined` where the term states none.
         *
         * `NULL` is the member of a value that gives no key, so it is no member of a key. A union
         * that stores two other members stores the field as more than one type, which the key
         * refuses.
         */
        const storedAt = (slot: ObjectSlot): Set<AttributeName> => {
            const walk = (t: Term): Set<AttributeName> => {
                if (t.kind === 'union')
                    return new Set(t.options.flatMap((o) => [...walk(o)]))
                if (
                    t.kind === 'held' ||
                    t.kind === 'refine' ||
                    t.kind === 'legacy'
                )
                    return walk(t.inner)
                const stored = member(t)
                return new Set(stored === undefined ? [] : [stored])
            }
            const found = walk(termOfSlot(slot))
            found.delete('NULL')
            return found
        }

        /**
         * The slots that the codec declares at a top-level field: one for each variant that has it.
         */
        const slotsAt = (field: string): ObjectSlot[] => {
            if (attributes === undefined) return []
            if (!isTagged(attributes)) {
                const slot = own(attributes.spec, field)
                return slot === undefined ? [] : [slot]
            }
            return Object.values(attributes.spec)
                .map((variant) => own(variant, field))
                .filter((slot) => slot !== undefined)
        }

        const pathSlots = new Map<Path, ObjectSlot | undefined>()
        /** The refusal of a path that the codec cannot address, with the reason of `at`. */
        const pathRefusal = (path: Path, error: CodecError): CodecError =>
            keyRefusal(
                `'${shown(path)}' is a component of a key, and the codec cannot address that path, so the key cannot print the stored text. ${error.message}${slotsAt(shown(path)).length > 0 ? ` The codec declares an attribute of that name, but ${dotIsPath}.` : ''}`,
            )
        /**
         * The codec that the entry writes at a path below the top level, or the refusal of a path
         * that the codec cannot address, with the reason of `at`. The located codec of `at` is that
         * codec.
         */
        const pathAt = (path: Path): ObjectSlot | CodecError | undefined => {
            // an entry without a codec states no slot
            if (attributes === undefined) return undefined
            if (pathSlots.has(path)) return pathSlots.get(path)
            const refused = (error: CodecError) => pathRefusal(path, error)
            const segments = path
            let found: AnyCodec
            try {
                // the checks of `at` read the type of the codec, and a codec of `never` states none, so the segments cast with the codec
                found = pathReadsOf(attributes).at(
                    attributes as never,
                    segments as never,
                )
            } catch (error) {
                if (!(error instanceof CodecError)) throw error
                return refused(error)
            }
            // a path that the codec cannot address is a codec of the term `never`, and the one
            // refusal sits in its closures, so `encode` gives it back for any value. The kinds that
            // `narrow` answers (a path that variants declare differently, or only some of them) stay
            // refusals on use
            const address =
                termOfSlot(found).kind === 'never'
                    ? encodeAny(found, undefined)
                    : undefined
            if (address instanceof CodecError && address.kind === 'refused')
                return refused(address)
            pathSlots.set(path, found)
            return found
        }

        /**
         * The slots that write a field: the declared slots, or the slot of the rest where the codec
         * declares none and holds a rest. The rest writes each attribute that the fields lack, so a
         * key on such an attribute takes the member of the rest on every route.
         */
        const fieldSlots = (
            field: string,
            item?: Record<string, unknown>,
        ): ObjectSlot[] => {
            if (attributes === undefined) return []
            if (isTagged(attributes)) {
                // each variant writes the field with its own slot, or with its rest where it
                // declares none. The tags of the item select the variant as `encode` reads them, so a
                // tag under an adapter of a caller selects by the stored literal. An item that gives
                // no tag reads every variant
                const named =
                    item === undefined ||
                    item[attributes.discriminator] === undefined
                        ? undefined
                        : attributes.variantOf(item)
                if (named instanceof CodecError) return []
                const variants =
                    named === undefined ? attributes.variants() : [named]
                return variants.flatMap((variant) => {
                    const declared = own(variant.spec, field)
                    if (declared !== undefined) return [declared]
                    return variant.rest === undefined ? [] : [variant.rest]
                })
            }
            const declared = slotsAt(field)
            if (declared.length > 0) return declared
            // the erased item codec types its rest as `undefined`, and the run time holds a codec there
            const rest = attributes.rest
            return rest === undefined ? [] : [rest]
        }

        /**
         * The slots that write a component of a key. A name with a `.` is a path, and takes the one
         * slot of the codec at the path. Any other name is an attribute, and takes the slots of the
         * field, or of the rest.
         */
        const componentSlots = (
            name: Path,
            item?: Record<string, unknown>,
        ): Result<readonly ObjectSlot[]> => {
            // the slots of a name are a fact of the schema. Only a tagged codec reads the tags of the
            // item, so only that call is no fact of the schema. A refusal is not held: each call
            // builds its own error, as before
            const ofSchema =
                item === undefined ||
                attributes === undefined ||
                !isTagged(attributes)
            const held = ofSchema ? slotMemo.get(name) : undefined
            if (held !== undefined) return held
            const slots = slotsOf(name, item)
            if (ofSchema && !failed(slots)) slotMemo.set(name, slots)
            return slots
        }
        const slotMemo = new Map<Path, readonly ObjectSlot[]>()
        const slotsOf = (
            name: Path,
            item?: Record<string, unknown>,
        ): Result<readonly ObjectSlot[]> => {
            const [field, ...below] = name
            if (field !== undefined && below.length === 0)
                return fieldSlots(field, item)
            // a key cannot print the stored text at a path that is refused
            const slot = pathAt(name)
            if (failed(slot)) return slot
            return slot === undefined ? [] : [slot]
        }

        /**
         * The slots of a component at construction, where a path that the codec cannot address is refused,
         * and so is a name that the codec declares no field of, and holds no rest for. The run time
         * gives an error value for each item of such a key, so the refusal moves to the schema.
         */
        const slotsAtConstruction = (name: Path): readonly ObjectSlot[] => {
            const slots = componentSlots(name)
            if (failed(slots)) throw new RotoriseError(slots.message)
            if (attributes !== undefined && slots.length === 0)
                throw new RotoriseError(
                    `'${shown(name)}' is a component of a key, and the codec declares no attribute of that name, so the key cannot print the stored text`,
                )
            return slots
        }

        /**
         * The text that a component prints, as the codec writes the attribute: the `S` text or the `N`
         * digits. A component of an attribute that the codec does not write prints as it is. A key
         * follows its attribute on every route that writes a row.
         */
        const storedText = (
            path: Path,
            value: unknown,
            item: Record<string, unknown>,
            alone = false,
        ): Result<unknown> => {
            if (attributes === undefined) return value
            const slots = componentSlots(path, item)
            if (failed(slots)) return slots
            if (slots.length === 0) return value
            const written = keyAttribute(slots, value)
            // a path that variants declare differently, or only some of them, refuses on use with the
            // reason of `at`
            if (written instanceof CodecError && written.kind !== 'refused')
                return pathRefusal(path, written)
            if (alone) {
                // a key of one attribute under no adapter of a caller holds the value, which the type says
                if (
                    !slots.some((slot) =>
                        isCallerPin(storedPin(termOfSlot(slot))),
                    )
                )
                    return value
                if (written === undefined || written instanceof CodecError)
                    return value
                // the codec wrote `written`, so it carries one member and the read needs no parse
                if (typeof written.S === 'string') return written.S
                if (typeof written.N === 'string') return written.N
                if (written.B instanceof Uint8Array) return written.B
                return value
            }
            if (written !== undefined && !(written instanceof CodecError)) {
                if (typeof written.S === 'string') return written.S
                if (typeof written.N === 'string') return written.N
            }
            return keyRefusal(
                `'${shown(path)}' is a component of a key, and the codec writes no text or number for the value, so the key cannot print it.`,
            )
        }

        /**
         * Two variants that write a field with two codecs are refused. No value exists at
         * construction, so the test is the identity of the two terms: two codecs that write the same
         * text for every value are refused too. The discriminator is the exception: each variant
         * states its own literal there, and the item names the variant.
         */
        const oneCodec = (
            name: string,
            field: Path,
            slots: readonly ObjectSlot[],
        ): void => {
            const [top, ...below] = field
            if (
                isTagged(attributes) &&
                below.length === 0 &&
                top === attributes.discriminator
            )
                return
            const [firstSlot, ...otherSlots] = slots
            if (
                firstSlot !== undefined &&
                otherSlots.some(
                    (other) =>
                        !sameTerm(termOfSlot(firstSlot), termOfSlot(other)),
                )
            ) {
                throw new RotoriseError(
                    `'${name}' is built from '${shown(field)}', which two variants write with two codecs. A key attribute has one codec, so every variant writes the key one way.`,
                )
            }
        }

        /**
         * The one member that a key stores, decided at construction from the codec.
         *
         * A list of components prints one string, so it is `S`. A top-level attribute takes the member
         * that the codec stores at the attribute, in every variant that holds it. All arms of a key
         * give one member, as the model gives one member to a key name. A `null` arm and a field
         * whose term states no member add none. A path is addressed here, so the codec that cannot
         * address it is refused at construction. An entry without a codec has no member here, and
         * the run time reads the member of the value. The type refuses arms that disagree.
         */
        const memberOfKey = (
            name: string,
            spec: unknown,
        ): AttributeName | undefined => {
            const found = new Map<AttributeName, string>()
            const arm = (value: unknown): void => {
                if (isMatch(value)) {
                    for (const next of Object.values(value.spec ?? {}))
                        arm(next)
                } else if (Array.isArray(value)) {
                    found.set('S', 'a list of components')
                    // a component with no transform prints the text that the codec writes, so the
                    // codec writes text or a number there
                    for (const component of value) {
                        const named = componentOf(component)
                        if (named === undefined) continue
                        const { at: field, value: transform } = named
                        const slots = slotsAtConstruction(field)
                        if (typeof transform === 'function') continue
                        oneCodec(name, field, slots)
                        for (const slot of slots) {
                            const stored = storedAt(slot)
                            if (
                                ![...stored].every(
                                    (m) => m === 'S' || m === 'N',
                                )
                            )
                                throw new RotoriseError(
                                    `'${name}' prints '${shown(field)}' as a component, and the codec writes it as ${[...stored].join(' and ')}. A component is text or a number: write the attribute as S or N.`,
                                )
                        }
                    }
                } else if (isWhole(value)) {
                    // a slot of two members is one field stored as two types. A second slot of the
                    // field is another variant. A path has the one slot of the codec at the path
                    const field = value.at
                    const written = slotsAtConstruction(field)
                    oneCodec(name, field, written)
                    for (const [at, slot] of written.entries()) {
                        const stored = storedAt(slot)
                        if (stored.size > 1) {
                            throw new RotoriseError(
                                `'${name}' is built from '${shown(field)}', which is stored as more than one type (${[...stored].join(' and ')}). A key attribute has one type.`,
                            )
                        }
                        for (const member of stored)
                            if (!found.has(member))
                                found.set(
                                    member,
                                    at === 0
                                        ? `'${shown(field)}'`
                                        : `'${shown(field)}' in another variant`,
                                )
                    }
                }
            }
            arm(spec)
            const [first, second] = [...found]
            if (second !== undefined) {
                throw new RotoriseError(
                    `'${name}' stores ${first?.[1]} as ${first?.[0]} and ${second[1]} as ${second[0]}. A key attribute has one type, so the arms of a key give one member.`,
                )
            }
            return first?.[0]
        }

        /**
         * The codec writes no key name. The model derives the item for a codec whose write holds no
         * key name (`write_row` premise `hdisj`): `toItem` writes the key over a field of that name,
         * and `fromItem` removes the field before the decode. The refusal names the key, and holds no value.
         */
        for (const { name } of keys) {
            if (slotsAt(name).length > 0) {
                throw new RotoriseError(
                    `'${name}' is a key of the schema and a field of the codec. The codec writes no key name, because the item holds each key name once. Rename the key or the field.`,
                )
            }
        }

        /** The member of each key name, decided once. Construction refuses a key whose arms disagree. */
        const keyMembers = new Map(
            keys.map((key) => [key.name, memberOfKey(key.name, key.spec)]),
        )

        /**
         * A built key as the attribute that carries it.
         *
         * A key of one attribute of an entry with a codec takes the attribute that the codec writes
         * for that field or at that path, as the row holds it: a decimal that the codec writes as `N`
         * is an `N` key, and so is a number at a path. The variants that hold the field store one
         * member, and the variant that the item names gives the attribute. Any other key takes the
         * member that `native` writes.
         */
        const carried = (
            name: string,
            item: Record<string, unknown>,
            value: unknown,
            written?: AttributeMap,
            read: KeyNameReader = readItem,
        ): Result<Carrying<KeyMember>> => {
            const selected = select(expanded[name], item, read)
            // a list of components and a `null` arm read no attribute of the codec
            if (attributes === undefined || selected.kind !== 'attr')
                return asKey(name, value)
            const field = selected.name
            // a path of more than one name is no attribute, so the attribute that the codec wrote under the name is no reading
            const [top] = field
            let encoded: AttributeValue | CodecError | undefined =
                top === undefined || field.length > 1
                    ? undefined
                    : written?.[top]
            if (encoded === undefined) {
                const slots = componentSlots(field, item)
                if (failed(slots)) return slots
                encoded = keyAttribute(slots, read(item, field))
            }
            if (encoded === undefined) return asKey(name, value)
            const stored = keyMembers.get(name)
            // the member is decided at construction, so a write at another member is no key
            if (
                stored !== undefined &&
                !(encoded instanceof CodecError) &&
                memberOf(encoded) !== stored
            )
                return notAKey(name)
            return keyOfAttribute(name, encoded)
        }

        /**
         * The attributes over the values that the codec decides, so no caller passes a decided
         * component. The codec admits one value for a decided attribute, so any other value is not a
         * write of that attribute. The message names the constant and never the given value.
         */
        const overDecided = (
            given: Record<string, unknown>,
        ): Result<Record<string, unknown>> => {
            for (const name of Object.keys(decided)) {
                if (
                    Object.hasOwn(given, name) &&
                    !sameConstant(given[name], decided[name])
                ) {
                    return keyRefusal(
                        `'${name}' is decided by the codec as '${String(decided[name])}', and this change writes another value. The codec admits one value, so write '${String(decided[name])}' or leave '${name}' out.`,
                        'decided',
                    )
                }
            }
            return { ...decided, ...given }
        }

        /**
         * Where each name of a change lands, or the refusal of a name that the entry cannot write. A
         * name is a path, because a `.` in a name is a path separator. With a codec, the codec states
         * the names: `reachAt` gives the refusal of the codec for a name that it does not declare, and
         * for a path that it cannot enter. A rest declares each other name at the top level. A tagged
         * codec refuses a name that every variant refuses, and reads only the chosen variant where the
         * change holds the discriminator. With no codec, the entry refuses only a name that is no
         * path, or that holds a position, because a key does not read into a list, and no name lands.
         */
        // The segments of a name that parsed. A name is the text of a caller, so the table stops at a
        // bound: a name past the bound parses on each call, as before. A refusal is never held.
        const parsedNames = new Map<string, readonly Segment[]>()
        const parsedName = (name: string): readonly Segment[] | CodecError => {
            const held = parsedNames.get(name)
            if (held !== undefined) return held
            const read = parsePathResult(name)
            if (!(read instanceof CodecError) && parsedNames.size < 256)
                parsedNames.set(name, read)
            return read
        }
        const landedBy = (
            changed: Record<string, unknown>,
        ):
            | readonly (readonly [string, readonly Segment[], Reached])[]
            | CodecError => {
            const root =
                attributes !== undefined &&
                isTagged(attributes) &&
                Object.hasOwn(changed, attributes.discriminator)
                    ? attributes.variantOf(changed)
                    : attributes
            if (root instanceof CodecError) return root
            const landed: (readonly [string, readonly Segment[], Reached])[] =
                []
            for (const name of Object.keys(changed)) {
                const read = parsedName(name)
                if (read instanceof CodecError) return read
                if (root === undefined) {
                    if (
                        read.length === 0 ||
                        read.some((s) => typeof s === 'number')
                    ) {
                        return keyRefusal(
                            `'${name}' is no key path: a key path joins names with '.', and holds no empty name and no position`,
                        )
                    }
                    continue
                }
                // the erased TaggedRuntime states no `def`, and each codec that the library builds holds one, as for `at` above
                const reached = pathReadsOf(root).reachAt(
                    root as never,
                    read,
                    name,
                )
                if (reached instanceof CodecError) return reached
                landed.push([name, read, reached])
            }
            return landed
        }

        /**
         * The refusal of a value that the codec refuses, or `undefined`. The codec at each changed
         * name checks the value, as `encode` does. A frontier of more than one codec refuses where
         * every codec refuses. A write of `undefined` is a removal and holds no value to check. The
         * step of the keys runs first, so a refusal of a key keeps its own kind and text. With no
         * codec, the run time holds no fact about the value, so no name lands and the entry checks
         * none.
         */
        const valueRefusal = (
            changed: Record<string, unknown>,
            landed: readonly (readonly [string, readonly Segment[], Reached])[],
        ): CodecError | undefined => {
            for (const [name, segments, reached] of landed) {
                const given = changed[name]
                // a removal is no value for the codec to encode, as the model states it: `changed: name → none`
                if (given === undefined) continue
                const refusals = reached.frontier.map((codec) =>
                    encodeAny(codec, given),
                )
                const [first] = refusals
                if (
                    first instanceof CodecError &&
                    refusals.every((one) => one instanceof CodecError)
                ) {
                    // the codec at the name refuses at its own path, so the refusal names the path of the change first, as toItem names it
                    return segments.reduceRight<CodecError>(
                        (error, segment) => error.under(segment),
                        first,
                    )
                }
            }
            return undefined
        }

        /**
         * The keys that a change rebuilds: `update` of `KeyUpdate`, as the model states it. A
         * change at a name that the entry cannot write is refused first. With no codec, the run
         * time holds no fact that tells `note` from `ghost`, so a well formed name that no key
         * reads gives the empty patch. Each key takes one `step` of `KeyDef`. A key that the change
         * does not touch gives no entry. A key that the change touches either builds its value, or
         * refuses with the key that refused, which is the `Refusal` of the step. A built key is
         * carried at the member of the key, so the patch holds the attribute that `toItem` writes:
         * the model prints each key at `KeyDef.mem`, as `keyPartOf` reads `mem`.
         */
        const updateKeys = (
            changed: Record<string, unknown>,
        ): Result<KeyUpdate<string>> => {
            const landed = landedBy(changed)
            if (landed instanceof CodecError) return landed
            // `setOwn`, so a key named `__proto__` is an own attribute of the result
            const set: Record<string, AttributeValue> = {}
            const remove: string[] = []
            const given = overDecided(changed)
            if (failed(given)) return given
            const touched = touchedBy(changed)

            for (const key of keys) {
                const components =
                    key.fixed ??
                    componentsOf(key.spec, given, readGiven).components

                /**
                 * Two questions of the components, as two flags.
                 *
                 * Most keys a change reaches nothing of, so the answer is usually "no" and the
                 * lists that name the components are only ever read to build a message. They are
                 * gathered on the paths that throw instead of on every key of every update.
                 *
                 * `else if` is exact rather than a shortcut: a component that the change carries is
                 * touched, unless the codec decides it, so only a decided name is held without being
                 * touched. The entry refuses a path below a decided name at construction.
                 */
                let touches = false
                let lacks = false
                for (const component of components) {
                    if (touched(component)) touches = true
                    else if (!isDecided(component)) lacks = true
                }
                if (!touches) continue

                if (key.ofTable || lacks) {
                    return refusal(changed, given, {
                        key: key.name,
                        ofTable: key.ofTable,
                        components,
                    })
                }

                // the step names the key that refused, and keeps the kind of the refusal, whether
                // the builder or the carrier refused
                const stepRefusal = (error: CodecError) =>
                    keyRefusal(
                        `'${key.name}' cannot be rebuilt from this change: ${error.message}`,
                        error.kind,
                    )
                const built = buildGiven(key.name, given)
                if (failed(built)) return stepRefusal(built)
                if (built === undefined) {
                    remove.push(key.name)
                    continue
                }
                const value = carried(
                    key.name,
                    given,
                    built,
                    undefined,
                    readGiven,
                )
                if (failed(value)) return stepRefusal(value)
                setOwn(set, key.name, value)
            }

            const wrong = valueRefusal(changed, landed)
            if (wrong !== undefined) return wrong
            return { set, remove }
        }

        /** The names the schema computes, as opposed to the attributes the codec declares. */
        const keyNames = keys.map((key) => key.name)

        /** A key that addresses an item, encoded, or a refusal where the attributes build no key. */
        const address = (
            name: string,
            attributes: Record<string, unknown>,
        ): Result<Carrying<KeyMember>> => {
            const built = buildKey(name, attributes)
            if (failed(built)) return built
            if (built === undefined) {
                return keyRefusal(
                    `'${name}' gives no key for these attributes, so it cannot address the item`,
                )
            }
            return carried(name, attributes, built)
        }

        /**
         * The condition on a sort key that the attributes give. Attributes that hold no part of the
         * key give the position of no component, closed: `beginsWith` of the first tag and the
         * separator. A first component with no tag, a key of one attribute and a spec with no arm
         * give no condition. Attributes that give every part give `equals`. Attributes that give a
         * leading part of a list give `beginsWith` with the boundary, so the prefix selects no key
         * whose component only starts with the last value. A `null` arm and a list whose first
         * component is absent select nothing, and are refused. The attributes are read over the
         * values that the codec decides.
         */
        const sortCondition = (
            name: string,
            attributes: Record<string, unknown>,
        ): Result<SortCondition | undefined> => {
            const arm = select(expanded[name], attributes, readItem)
            const components =
                arm.kind === 'leaf'
                    ? arm.components
                    : arm.kind === 'attr'
                      ? [{ at: arm.name }]
                      : []
            const printed = parts(components, attributes, readItem)
            // a `null` arm and a missing arm have no part, so the names of the spec stand for the parts
            const given =
                arm.kind === 'null' || arm.kind === 'missing'
                    ? [
                          ...componentsOf(expanded[name], attributes, readItem)
                              .components,
                      ].some((c) => isValue(readItem(attributes, c)))
                    : arm.kind === 'attr'
                      ? isValue(readItem(attributes, arm.name))
                      : printed.some((part) => part !== undefined)
            if (!given) {
                // the position of no component, closed: the tag of the first component and the
                // separator. A first component with no tag, a key of one attribute and a spec with
                // no arm give no text, so they give no condition
                const [first] = arm.kind === 'leaf' ? arm.components : []
                if (first === undefined) return undefined
                if (componentOf(first)?.tag === false) return undefined
                const closed = buildKey(name, attributes, {
                    allowPartial: true,
                    enforceBoundary: true,
                })
                if (failed(closed)) return closed
                return closed === undefined
                    ? undefined
                    : { name, beginsWith: carrying('S', String(closed)) }
            }
            const built = buildKey(name, attributes, {
                allowPartial: true,
                enforceBoundary: true,
            })
            if (failed(built)) return built
            if (built === undefined) {
                return keyRefusal(
                    `'${name}' gives no key and no prefix for these attributes, so the condition selects nothing`,
                )
            }
            if (!printed.every((part) => part !== undefined))
                return { name, beginsWith: carrying('S', String(built)) }
            const equals = carried(name, attributes, built)
            return failed(equals) ? equals : { name, equals }
        }

        const dropKeys = fromEntry(expanded)

        /**
         * The key part of an item: the value that each key name builds, and no name that builds no
         * value. `keysMap` of `keyOf`, over the keys that `keyOf` gives a value: at each key name,
         * `keyOf` gives a value, or none, so a sparse key has no entry. Where `keyOf` refuses, the
         * host builder throws inside this function, which the model does not state. `carry` gives
         * the carrier of each value. `toItem` carries each value as the attribute that the codec
         * writes. `toEntry` holds the carrier that the AWS SDK marshaller writes as the member of
         * `toItem`, so `marshall` of the held key is the key that `toItem` writes, and so is
         * `native.encode`. The carrier is the one
         * difference between the two routes, so each route passes it. The pairs
         * go through `Object.fromEntries`, so a key named `__proto__` is an own attribute.
         */
        const keyPart = <V>(
            item: Record<string, unknown>,
            carry: (name: string, value: unknown) => Result<V>,
        ): Result<Record<string, V>> => {
            const entries: (readonly [string, V])[] = []
            for (const name of keyNames) {
                const value = buildKey(name, item)
                if (failed(value)) return value
                if (value === undefined) continue
                const carriedValue = carry(name, value)
                if (failed(carriedValue)) return carriedValue
                entries.push([name, carriedValue] as const)
            }
            return Object.fromEntries(entries)
        }

        /**
         * The row with a key part: `joinMap` of `dropMap`. The key names leave the row first, and the
         * key part is written over the rest, so a key that builds no value leaves no value in the row,
         * also where the entity holds `undefined` at the name of the key.
         */
        const joinRow = <V>(
            row: Record<string, V>,
            part: Record<string, V>,
        ): Record<string, V> => ({ ...dropKeys(row), ...part })

        /**
         * The refusal of a row that holds a key name, or `undefined`. The model derives the item for
         * a write that holds no key name: the key is written over the attribute of that name, and a
         * read removes it. `write_row` proves that premise for a declared name, and construction
         * refuses a declared key name. The open key entry is outside `write_row`. The premise of a
         * write is `hw` of `Split.derive_core`, and it is a test on the row that the route writes,
         * stated once. `toItem` writes the write of the codec, and `toEntry` writes the entity,
         * which no codec checks.
         */
        const holdsKeyName = (
            row: Record<string, unknown>,
            holder: 'the write of the codec' | 'the entity',
        ): string | undefined => {
            const held = keyNames.find(
                (name) => Object.hasOwn(row, name) && row[name] !== undefined,
            )
            return held === undefined
                ? undefined
                : `'${held}' is a key of the schema, and ${holder} holds an attribute of that name. The item holds each key name once. Remove the attribute from the entity, or rename the key`
        }

        const buildEntry = (item: Record<string, unknown>) => {
            const held = holdsKeyName(item, 'the entity')
            if (held !== undefined) return keyRefusal(held)
            const entry = andThen(
                keyPart(item, (name, value) =>
                    andThen(carried(name, item, value), (key) =>
                        heldKey(name, key),
                    ),
                ),
                (part) => joinRow(item, part),
            )
            // a refusal of a key keeps its own kind and text, so the codec checks the item last
            if (failed(entry) || attributes === undefined) return entry
            const written = attributes.encode(item)
            return written instanceof CodecError ? written : entry
        }

        /**
         * The keys of the names, as the AttributeMap of a request. A name that the schema does not
         * declare, the form with no names where the entry has no `key` option, and the form with names
         * and no item, are refused by the type, so they are a broken call and throw. Every other
         * refusal is a value.
         */
        const keysOf = (
            first: readonly string[] | Record<string, unknown>,
            second?: Record<string, unknown>,
        ): Result<AttributeMap> => {
            const noItem = (): never => {
                throw new RotoriseError(
                    'the call names keys and gives no item, so each component of a key has no attributes to be read from. The second argument is the item',
                )
            }
            // `Array.isArray` does not narrow a `readonly string[]` in the false branch, so `first` stays a union (TS2345).
            // The false branch holds the record.
            const [names, given] = Array.isArray(first)
                ? [first, second ?? noItem()]
                : [tableKeyNames, first as Record<string, unknown>]
            if (!Array.isArray(first) && names.length === 0) {
                throw new RotoriseError(
                    'the entry declares no `key` option, so the schema does not say which keys address the table',
                )
            }
            const unknown = names.find((name) => !keyNames.includes(name))
            if (unknown !== undefined) {
                throw new RotoriseError(`Key ${unknown} not found in schema`)
            }
            // the codec decides a component, so no caller passes it
            const attributes = overDecided(given)
            if (failed(attributes)) return attributes
            if (names.length === 0) {
                return keyRefusal(
                    'the call names no key, so the schema does not say which keys address the table',
                )
            }
            const entries: (readonly [string, Carrying<KeyMember>])[] = []
            for (const name of names) {
                const built = address(name, attributes)
                if (failed(built)) return built
                entries.push([name, built] as const)
            }
            return Object.fromEntries(entries)
        }

        /**
         * The condition of a query. An index that the options do not declare, and the table form where
         * the entry has no `key` option, are refused by the type, so they are a broken call and throw.
         * Every other refusal is a value.
         */
        const keyConditionOf = (
            first: string | Record<string, unknown>,
            second?: Record<string, unknown>,
        ): Result<KeyCondition> => {
            const [index, passed] =
                typeof first === 'string'
                    ? [first, second ?? {}]
                    : [undefined, first]
            const given =
                index === undefined
                    ? roles
                    : indexes !== undefined && Object.hasOwn(indexes, index)
                      ? indexes[index]
                      : undefined
            if (given === undefined) {
                throw new RotoriseError(
                    index === undefined
                        ? 'the entry declares no `key` option, so the schema does not say which keys address the table'
                        : `the indexes option declares no index '${index}'`,
                )
            }
            // the codec decides a component, so no caller passes it
            const attributes = overDecided(passed)
            if (failed(attributes)) return attributes
            const sort =
                given.sort === undefined
                    ? undefined
                    : sortCondition(given.sort, attributes)
            if (failed(sort)) return sort
            const value = address(given.partition, attributes)
            if (failed(value)) return value
            return {
                ...(index === undefined ? {} : { index }),
                partition: { name: given.partition, value },
                ...(sort === undefined ? {} : { sort }),
            }
        }

        /**
         * One key of the entry. A name that the schema does not declare, and a depth that is no
         * non-negative integer, are refused by the type, so the call is broken and throws. Every other
         * refusal is a value.
         */
        const keyValue = (
            name: string,
            attributes: Record<string, unknown>,
            config?: { depth?: number },
        ): Result<string | undefined> => {
            if (!keyNames.includes(name)) {
                throw new RotoriseError(`Key ${name} not found in schema`)
            }
            if (
                config?.depth !== undefined &&
                (!Number.isInteger(config.depth) || config.depth < 0)
            ) {
                throw new RotoriseError(
                    `Key ${name}: depth is a non-negative integer`,
                )
            }
            return buildKey(name, attributes, config)
        }

        const definition = {
            keyUpdates: updateKeys,
            unsafeKeyUpdates: (changed: Record<string, unknown>) =>
                orThrow(updateKeys(changed)),
            keys: keysOf,
            unsafeKeys: (
                first: readonly string[] | Record<string, unknown>,
                second?: Record<string, unknown>,
            ) => orThrow(keysOf(first, second)),
            keyCondition: keyConditionOf,
            unsafeKeyCondition: (
                first: string | Record<string, unknown>,
                second?: Record<string, unknown>,
            ) => orThrow(keyConditionOf(first, second)),
            toEntry: buildEntry,
            unsafeToEntry: (item: Record<string, unknown>) =>
                orThrow(buildEntry(item)),
            fromEntry: dropKeys,
            key: keyValue,
            unsafeKey: (
                name: string,
                attributes: Record<string, unknown>,
                config?: object,
            ) => orThrow(keyValue(name, attributes, config)),
            infer: chainableNoOpProxy,
            path: () => pathBuilder(),
        }

        if (attributes === undefined) return definition as never

        const toItem = (item: Record<string, unknown>): Result<AttributeMap> =>
            andThen(attributes.encode(item), (written: AttributeMap) => {
                const held = holdsKeyName(written, 'the write of the codec')
                return held !== undefined
                    ? new CodecError(held)
                    : andThen(
                          keyPart(item, (name, value) =>
                              carried(name, item, value, written),
                          ),
                          (part) => joinRow(written, part),
                      )
            })
        /**
         * The keys are removed before decoding, not merely left undeclared.
         *
         * A closed codec refuses an attribute that it does not declare, so a row of a closed entry
         * would be refused for its own key attributes. An open key entry takes every attribute, so
         * it would sweep the computed keys into the entity, and `PK` is not an attribute of
         * anything. Removing the keys here is what makes `fromItem` mean the same thing for a
         * closed entry and for an open one.
         */
        const fromItem = (item: AttributeMap) =>
            attributes.decode(dropKeys(item))

        return {
            ...definition,
            codec: attributes,
            toItem,
            fromItem,
            unsafeToItem: (item: Record<string, unknown>) =>
                orThrow(toItem(item)),
            unsafeFromItem: (item: AttributeMap) => orThrow(fromItem(item)),
        } as never
    }

export type {
    Attribute,
    // the declaration of a codec constant prints it, so a consumer needs the name
    AttributeCarries,
    AttributeMap,
    AttributeName,
    AttributeValue,
    B,
    BOOL,
    BS,
    Carrying,
    L,
    M,
    N,
    NS,
    NULL,
    S,
    SS,
    StoredItem,
} from './codec/attribute'
export { carrying, DynamoNumber } from './codec/attribute'

/**
 * The codec surface, **enumerated rather than starred**, because not everything `codec.ts` exports
 * is API.
 *
 * `member`, `occV`, `agrees` and `constantOf`
 * read a **term**, and `accepts` and `readsBack` ask the **pair**. Both kinds exist
 * so this library's own resolver, declaration guard and emitter can ask what a codec is; a caller
 * has the codec's behaviour instead, which is the thing they are derived from. A lower file
 * declares each of them, and `codec.ts` exports none of them. `codecOfTerm`, `termOf` and
 * `valueKinds` are the values of `codec.ts` that are not API. A re-export written as
 * `export * from './codec/codec'` would publish those three, so each export here is a decision.
 * `Rotorise.spec.ts` holds the list, and holds it at the live names for the reason written there.
 *
 * `CodecError`, `andThen`, `every`, `failed` and `orThrow` reach here *through*
 * `codec.ts` from `result.ts`, which is where the pair's error and its combinators live. They are
 * listed like the rest.
 *
 * The list holds each type that the declaration of a codec constant prints by name. The
 * declaration emitter of a consumer names only a type that the entry publishes, so a type that is
 * missing here refuses `export const Pet = object({ ... })` in the code of the consumer.
 * `scripts/emit-check.sh` pins the list.
 *
 * The attribute names of `./codec/attribute` are a second source of the list: the two statements
 * above this docstring list them by name, under the same rule.
 *
 * The values and the types are each listed by name. **Adding a codec means adding a line here**,
 * which is the cost of the list and the point of it: an export becomes a decision rather than a
 * consequence of where a function happens to live. `Rotorise.spec.ts` pins the names that are API
 * and the names that are not, so a name cannot rejoin the surface by accident either.
 * `scripts/surface-names.sh` compares the whole name set against `scripts/surface/*.txt`.
 */
export type {
    AllObjects,
    AnyCodec,
    AnyObjectCodec,
    AnySpread,
    ArrayOver,
    AttributeCodec,
    AttributeOf,
    Attributes,
    BaseT,
    BinaryCodec,
    BooleanCodec,
    Closed,
    ConstantOf,
    DecimalCodec,
    Decoded,
    DecodeObject,
    DerivedUnion,
    DerivedVariants,
    DiscriminatedCodec,
    Dissected,
    DissectedCodec,
    Dissection,
    ElementMark,
    Encoded,
    EncodedPatch,
    EncodedVariants,
    EntryOptionSpecs,
    EntrySpec,
    EveryButNumberT,
    FloatT,
    Free,
    HeldT,
    IsUnion,
    ItemCodec,
    ItemSpec,
    ListCodec,
    ListOf,
    ListWrites,
    LiteralBase,
    LiteralValue,
    LitT,
    LocatedCodec,
    Marks,
    MissingCodec,
    Nestable,
    NumberCodec,
    ObjectCodec,
    ObjectEntry,
    ObjectOf,
    ObjectSlot,
    ObjectTermOf,
    OptionalCodec,
    OptionsMark,
    PathOf,
    PathTerminal,
    Precondition,
    Reader,
    Refinement,
    Result,
    Rng,
    ScopeTerms,
    Segment,
    SetBase,
    SetOf,
    SetOver,
    SetSlot,
    Shape,
    SpecsOf,
    SpreadCodec,
    SpreadOnce,
    StringCodec,
    Tagged,
    TaggedCodec,
    TermMark,
    UndefinableCodec,
    UnionCodec,
    Untagged,
    UntaggedSpec,
    VariantOf,
    Writes,
    WrittenBy,
} from './codec/codec'
export {
    andThen,
    array,
    at,
    binary,
    boolean,
    CodecError,
    decimal,
    discriminatedUnion,
    every,
    exclude,
    extract,
    failed,
    fill,
    held,
    item,
    legacy,
    list,
    meet,
    narrow,
    never,
    nullable,
    nullValue,
    number,
    object,
    opaque,
    optional,
    orThrow,
    path,
    pathBuilder,
    preconditions,
    ref,
    refine,
    scope,
    set,
    spread,
    string,
    undefinable,
    union,
} from './codec/codec'
export { pin } from './codec/pin'
export type { Field, Term } from './codec/term'
