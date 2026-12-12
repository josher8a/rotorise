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
    Precondition,
    Result,
    TaggedCodec,
} from './codec/codec'
import {
    andThen,
    at,
    CodecError,
    encodeAny,
    extract,
    failed,
    item,
    orThrow,
    pathBuilder,
    preconditions,
} from './codec/codec'
import { entryCodec, fieldOf, type KnownKeys } from './codec/derivedItem'
import type { Reached, Segment } from './codec/frontier'
import { keyValueOf } from './codec/nativeWrite'
import { constantOf } from './codec/objects'
import { setOwn } from './codec/result'
import { itemMark } from './codec/scope'
import type { ChildAt, CodecAt, PathReads } from './codec/scopePath'
import type { KeyText } from './codec/sums'
import type { Field, markedCodec, Term, writesMarker } from './codec/term'
import {
    isCallerPin,
    member,
    readSlot,
    sameTerm,
    storedPin,
    widensRead,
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
    : // A contravariant read intersects the parameter types of one key.
      (
            Matched extends { readonly value: (x: infer P) => unknown }
                ? (x: P) => void
                : never
        ) extends (x: infer I) => void
      ? I
      : Fallback

type PathHeads<Entity, Names> = Names extends string
    ? Names extends NonPath<Entity>
        ? never
        : [ValueAt<Entity, Names>] extends [never]
          ? never
          : Names
    : never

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
> = HoldsPath<Spec> extends true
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

type MarkStray<S> = S extends readonly unknown[]
    ? {
          [I in keyof S]: [StrayOf<S[I]>] extends [never]
              ? S[I]
              : S[I] & {
                    [P in StrayOf<S[I]> &
                        string]: ErrorMessage<`a component record holds at, tag, value and default, and no '${P}'`>
                }
      }
    : ErrorMessage<`a component record holds at, tag, value and default, and no '${SpecFacts<S>['stray'] & string}'`>

/** The path of each part of a key spec that has the type `any`: the spec, an element, a discriminator, an arm, or a branch. */
type AnyPaths<S, P extends string> = 0 extends 1 & S
    ? P
    : S extends readonly unknown[]
      ? {
            [I in keyof S & `${number}`]: 0 extends 1 & S[I]
                ? `${P}[${I}]`
                : never
        }[keyof S & `${number}`]
      : S extends { readonly discriminator: infer D }
        ? 0 extends 1 & D
            ? `${P}.discriminator`
            : S extends { readonly spec: infer Arms }
              ? {
                    [L in keyof Arms & string]-?: AnyPaths<
                        Arms[L],
                        `${P}.spec.${L}`
                    >
                }[keyof Arms & string]
              : S extends {
                      readonly cases: infer C extends readonly unknown[]
                  }
                ? {
                      [I in keyof C & `${number}`]: C[I] extends readonly [
                          unknown,
                          infer Branch,
                      ]
                          ? AnyPaths<Branch, `${P}.cases[${I}]`>
                          : never
                  }[keyof C & `${number}`]
                : never
        : never

/**
 * The type checks no part of type `any`. An intersection with `any` is `any`, so the refusal lands on
 * the schema and names the path of each such part.
 */
type RefuseAny<Schema> = {
    [K in keyof Schema & string]: AnyPaths<Schema[K], K>
}[keyof Schema & string] extends infer Paths extends string
    ? ErrorMessage<`the type cannot check a part of a key spec that has the type any: '${Paths}'. Give the part a literal type`>
    : unknown

/** The run time refuses the same property in `checkComponents`. */
type ValidateRecords<Schema> = [
    SpecFacts<Schema[keyof Schema]>['stray'],
] extends [never]
    ? unknown
    : {
          [K in keyof Schema]: [SpecFacts<Schema[K]>['stray']] extends [never]
              ? Schema[K]
              : MarkStray<Schema[K]>
      }

type joinable = string | number | bigint | boolean | null | undefined

/** What a transform result prints: `Array.join` prints `null` and `undefined` as the empty string. */
type Print<Value> = Value extends null | undefined ? '' : Value

type DefaultOfComponent<C> = C extends { readonly default: infer D } ? [D] : []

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
 * A full key throws at the empty text, so its type drops it.
 * `true extends Partial` avoids a distribution over `never`.
 */
type Printed<Value, Partial extends boolean> = true extends Partial
    ? Exclude<Value, undefined | null | ''>
    : Exclude<Value, ''>

/**
 * `'always'` stops the partial builder. `'can'` joins the prefix. `'never'` joins nothing.
 * A component with a transform is absent at `undefined` only, because the transform reads the others.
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

type Defaulted<Value, Rest> = Rest extends [infer Default, ...unknown[]]
    ? [Value] extends [never]
        ? Default
        : Exclude<Value, undefined> | Default
    : Value

/**
 * A key of no component has no text, and the run time refuses it, so the type is `never`.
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

// The path copy reads a value at a path and the last name. A merge with ExtractPair breaks path names.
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
            Printed<ValueOfKey<Entity, Spec>, Partial>,
            true extends Partial
                ? Absence<ValueOfKey<Entity, Spec>, false>
                : 'never',
        ]
      : never

type HoldsPath<Spec> = [
    Extract<
        extractHeadOrPass<
            Spec extends readonly unknown[] ? Spec[number] : never
        >,
        `${string}${Sep}${string}`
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
 * The AWS SDK marshaller writes the member that the value carries.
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

/**
 * The type of each key of the schema. Each reader indexes the result by a key of the schema, so the
 * result holds no attribute of the entity.
 */
type TableEntryImpl<
    Entity,
    Schema,
    Separator extends string = '#',
    CodecSpec = undefined,
> = Entity extends unknown
    ? show<{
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
                ? ComputeTableKeyType<Entity, Schema[Key], Separator, CodecSpec>
                : ErrorMessage<'Invalid schema definition'>
      }>
    : never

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
type LacksName = typeof lacksName

/**
 * A name that no option holds reads `never`, so the mark never reaches a caller.
 */
type ReadAt<E, P extends string> = E extends unknown
    ? P extends `${infer Head}${Sep}${infer Tail}`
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

/** A numeric name prints as its text, so `'0'` finds the key `0`. */
type PropOf<T, P extends string> = P extends keyof T
    ? T[P]
    : P extends `${infer N extends number}`
      ? N extends keyof T
          ? T[N]
          : never
      : never

/**
 * A name with no `.` takes the cheap read.
 */
type ValueAt<E, P extends string> = P extends `${string}${Sep}${string}`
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

type ValueOfKey<E, P> = P extends string
    ? ValueAt<E, P>
    : P extends PathTuple
      ? ValueAt<E, JoinPath<P>>
      : ValueOf<E, P>

type LastName<P extends string> = P extends `${string}${Sep}${infer Tail}`
    ? LastName<Tail>
    : P

type NameOf<P extends string> = Uppercase<LastName<P>>

type PathText<Entity, Spec extends string, CodecSpec> = Replace<
    ValueAt<TextView<Entity, CodecSpec, true>, Spec>,
    null,
    undefined
>

type PathAttributes<Entity, P extends string> = Entity extends unknown
    ? ProjectPath<Entity, P>
    : never

/**
 * With `Opt`, each name on the path is optional and holds `undefined`.
 * The intersection with `object` keeps the option out of the weak type check.
 */
type ProjectPath<
    E,
    P extends string,
    Leaf = never,
    Opt extends boolean = false,
> = E extends unknown
    ? P extends `${infer Head}${Sep}${infer Tail}`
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
type PickHop<E, H extends keyof E, Tail extends string, Leaf> = {
    [K in H]: ProjectHop<E[K], Tail, Leaf, false>
}
type PickLeaf<E, H extends keyof E, Leaf> = {
    [K in H]: [Leaf] extends [never] ? E[K] : Leaf
}
type ProjectHop<
    V,
    Tail extends string,
    Leaf,
    Opt extends boolean,
> = V extends object ? ProjectPath<V, Tail, Leaf, Opt> : V

/**
 * The constraint is shallow on purpose: a walk of the paths costs far more instantiation.
 */
type AnyPath = `${string}${Sep}${string}`

type NonPath<Entity> = Exclude<keyof Entity, AnyPath>

/**
 * Each name must lack this character, or two paths would give one text in the types.
 */
type Sep = '\u001F'

type DottedName = `${string}.${string}`

type ShownPath<T extends string> = T extends `${infer Head}${Sep}${infer Tail}`
    ? `${Head}.${ShownPath<Tail>}`
    : T

type PathTuple = readonly [string, string, ...string[]]

type JoinPath<T extends readonly string[]> = T extends readonly [
    infer Head extends string,
    ...infer Tail extends readonly string[],
]
    ? Tail extends readonly []
        ? Head
        : `${Head}${Sep}${JoinPath<Tail>}`
    : never

type AtText<A> = A extends PathTuple ? JoinPath<A> : A

type JoinedAt<C> = C extends { readonly at: infer A extends PathTuple }
    ? { [K in keyof C]: K extends 'at' ? JoinPath<A> : C[K] }
    : C

/** The list is a type parameter, so the mapped type keeps the tuple. */
type JoinedList<L> = { [I in keyof L]: JoinedAt<L[I]> }

/**
 * The transform parameter has no contextual type, so the parameter needs an annotation.
 */
type PathComponent =
    | DottedName
    | {
          readonly at: DottedName | PathTuple
          readonly tag?: string | false
          // `never` states no type for the parameter, so an unannotated parameter is refused.
          readonly value?: (key: never) => joinable
          readonly default?: unknown
      }

// Partial<T> lets a default fill the part of the value that the transform reads.
type DefaultOf<T> = T extends Record<string, unknown> ? Partial<T> : T

type InputSpec<E> =
    | {
          [key in keyof E]-?: KeyRecord<key, E[key]>
      }[keyof E]
    | PathComponent

/**
 * The alias reads the name and its value only, so the variants of a union entity that hold one value
 * at a name share one instantiation of the record.
 */
type KeyRecord<key, V> = undefined extends V
    ? {
          readonly at: key
          readonly tag?: string | false
          readonly value?: (key: Exclude<V, undefined>) => joinable
          readonly default: DefaultOf<Exclude<V, undefined>>
      }
    : null extends V
      ? {
            readonly at: key
            readonly tag?: string | false
            readonly value: (key: V) => joinable
            readonly default?: never
        }
      :
            | {
                  readonly at: key
                  readonly tag?: string | false
                  readonly value?: (key: V) => joinable
                  readonly default?: never
              }
            | key

/**
 * The mark of one name or component that only the exact check reads. A record with a transform and
 * a default is marked too, because the constraint types the default as part of the value.
 */
type ExactMark<S> = 0 extends 1 & S
    ? 'any'
    : S extends string
      ? S extends `${infer Head}.${string}`
          ? string extends Head // the pattern of the constraint, which names no path
              ? never
              : S
          : S extends `${infer Head}${Sep}${string}`
            ? string extends Head
                ? never
                : S
            : never
      : S extends { readonly at: infer A }
        ? A extends PathTuple
            ? 'tuple'
            : S extends { readonly value: unknown; readonly default: unknown }
              ? 'default'
              : ExactMark<A>
        : never

type NeedsDiscriminator<D> = D extends PathTuple ? 'tuple' : ExactMark<D>

type Facts = {
    exact: unknown
    /** A property that a component record does not hold. */
    stray: unknown
    /** A name that stands alone. */
    leaf: unknown
    /** The stored name of a component. */
    names: unknown
    /** `'S'` when an arm is a list, because a list of components gives text. */
    list: unknown
}

/**
 * The facts of a key spec that the checks of `tableEntry` read, from one walk. A check reads only
 * its own property, so the type evaluates no other fact. A part of type `any` gives the mark `'any'`
 * and ends the walk there: a union that holds `any` is `any`, so the walk meets each such part.
 */
type SpecFacts<S> = 0 extends 1 & S
    ? { exact: 'any'; stray: never; leaf: never; names: never; list: never }
    : S extends readonly unknown[]
      ? {
            exact: ExactMark<S[number]>
            stray: StrayOf<S[number]>
            leaf: never
            names: StoredName<S[number]>
            list: 'S'
        }
      : S extends { discriminator: infer D; spec: infer Arms }
        ? ArmFacts<NeedsDiscriminator<D>, SpecFacts<Arms[keyof Arms]>>
        : S extends { discriminator: infer D; cases: infer C }
          ? ArmFacts<'cases' | NeedsDiscriminator<D>, SpecFacts<ArmOfCases<C>>>
          : {
                exact: ExactMark<S>
                stray: never
                leaf: string extends S
                    ? never
                    : S extends string
                      ? S
                      : S extends { readonly at: infer A extends PathTuple }
                        ? AtText<A>
                        : never
                names: never
                list: never
            }

type ArmFacts<Mark, F extends Facts> = {
    exact: Mark | F['exact']
    stray: F['stray']
    leaf: F['leaf']
    names: F['names']
    list: F['list']
}

type TupleText<T extends string> = T extends `${infer Head}.${infer Tail}`
    ? `'${Head}', ${TupleText<Tail>}`
    : `'${T}'`

/**
 * A name that holds the separator is refused, because two paths would give one text.
 */
type NoSuchName<_E, N> = N extends PathTuple
    ? ErrorMessage<`'${ShownPath<JoinPath<N>>}' is no name or path of the entity`>
    : N extends `${string}.${string}`
      ? ErrorMessage<`'${N & string}' is no attribute of the entity. A path is a tuple: { at: [${TupleText<N & string>}] }`>
      : ErrorMessage<`'${ShownPath<N & string>}' is no name or path of the entity`>

/**
 * The builder throws at an absent value with no default, so the record needs a default.
 */
type AbsentValue<N, V> = undefined extends V
    ? ErrorMessage<`'${ShownPath<AtText<N> & string>}' can be absent: write a record with a default`>
    : never

/**
 * A `null` does not print without a transform, and a default stands for an absent value only.
 */
type AbsentOrNull<N, V> = [AbsentValue<N, V>] extends [never]
    ? NullValue<N, V>
    : AbsentValue<N, V>

/**
 * A default stands for an absent value only, so a tag with a default meets this refusal.
 */
type NullValue<N, V> = null extends V
    ? ErrorMessage<`'${ShownPath<AtText<N> & string>}' can be null: write a record with a function that reads the null`>
    : never

type NameOfValue<E, N, V> = [V] extends [never]
    ? NoSuchName<E, N>
    : [AbsentOrNull<N, V>] extends [never]
      ? N
      : AbsentOrNull<N, V>

type HasSep<T> = T extends PathTuple
    ? [Extract<T[number], `${string}${Sep}${string}`>] extends [never]
        ? false
        : true
    : T extends `${string}${Sep}${string}`
      ? true
      : false

/**
 * A name that holds the separator gives the text of another path.
 */
type SepName =
    ErrorMessage<'a name holds the character U+001F, which the types use to join the names of a path: the separator must be absent from each name, or two paths give one text'>

type ValidateComponent<E, C> = C extends string
    ? HasSep<C> extends true
        ? SepName
        : NameOfValue<E, C, ValueOfKey<E, C>>
    : C extends { readonly at: infer P extends string | PathTuple }
      ? HasSep<P> extends true
          ? SepName
          : [ValueOfKey<E, P>] extends [never]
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
 * A name that can be absent is accepted on purpose: the key is sparse, and the item is not indexed.
 */
type ValidateSpec<E, S> = S extends string
    ? HasSep<S> extends true
        ? SepName
        : [ValueOfKey<E, S>] extends [never]
          ? NoSuchName<E, S>
          : S
    : S extends readonly unknown[]
      ? { [I in keyof S]: ValidateComponent<E, S[I]> }
      : S extends { readonly at: infer P extends PathTuple }
        ? HasSep<P> extends true
            ? SepName
            : [ValueOfKey<E, P>] extends [never]
              ? NoSuchName<E, P>
              : S
        : S extends {
                discriminator: infer D extends string | PathTuple
                spec: infer Arms
            }
          ? HasSep<D> extends true
              ? { discriminator: D & SepName }
              : ValidateMatchPaths<E, AtText<D>, Arms, D>
          : S extends {
                  discriminator: infer D extends string | PathTuple
                  cases: infer C
              }
            ? HasSep<D> extends true
                ? { discriminator: D & SepName }
                : ValidateCasesMatch<E, AtText<D>, C, D>
            : S

type LacksValueAt<E, D> = E extends unknown
    ? [ValueHeldAt<E, D>] extends [never]
        ? E
        : undefined extends ValueHeldAt<E, D>
          ? E
          : never
    : never

/**
 * The run time throws for an item with no value at the discriminator, so a discriminator that can be absent is refused.
 */
type PresentRaw<E, D, Raw> = [LacksValueAt<E, D>] extends [never]
    ? Raw
    : AbsentDiscriminator<D, Raw>

type AbsentDiscriminator<D, Raw = D> = Raw &
    ErrorMessage<`'${D & string}' can be absent, and a match selects its arm by the value of '${D & string}'`>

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
 * The message sits on the arm. An arm of `null` cannot carry it, so the message sits on the match.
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

type SpecMatch<S> = S extends { discriminator: string; spec: unknown }
    ? S
    : never

type ValidateDeadArms<Schema, E> = [SpecMatch<Schema[keyof Schema]>] extends [
    never,
]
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
 * The arm is a mutable tuple here, because the types of a key read a mutable list of components.
 */
type ExpandSpec<S> = S extends readonly unknown[]
    ? JoinedList<DeepMutable<S>>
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
            Extract<
                SpecFacts<Schema[keyof Schema]>['exact'],
                'cases' | 'tuple'
            >,
        ] extends [never]
      ? Schema
      : {
            [K in keyof Schema]: ExpandSpec<Schema[K]>
        }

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
 * One arm serves each option that the case selects, so each option holds each name the arm reads.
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

type NameOfComponent<C> = C extends string
    ? C
    : C extends { readonly at: infer P extends string | PathTuple }
      ? AtText<P>
      : never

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

type ValidateCasesMatch<E, D extends string, C, Raw = D> = {
    discriminator: [
        Exclude<ValueOfKey<E, D> & PropertyKey, LiteralOfCases<C>>,
    ] extends [never]
        ? PresentRaw<E, D, Raw>
        : ErrorMessage<`'${D}' has the literal '${Exclude<ValueOfKey<E, D> & PropertyKey, LiteralOfCases<C>> & (string | number)}', and no case names it`>
    cases: ValidateCases<E, D, C>
}

type MemberOf<A> = A extends unknown
    ? {
          [M in AttributeName]: [A] extends [{ readonly [K in M]: unknown }]
              ? M
              : never
      }[AttributeName]
    : never

type KeyMember = 'S' | 'N' | 'B'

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
 * `NULL` marks a value that gives no key, so no key takes it.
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
 * The type gives `unknown` below `nullable`, a `ref` and the open rest of the item. `at` walks there
 * at run time, because a `ref` resolves in term frames that the frontier does not hold.
 */
type CodecAtPath<
    F,
    Path extends string,
> = Path extends `${infer Head}${Sep}${infer Tail}`
    ? CodecAtPath<ChildAt<F, Head>, Tail>
    : CodecAt<F, Path>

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
    : Name extends `${string}${Sep}${string}`
      ? CodecMemberAtPath<CodecSpec, Name>
      : [CodecMember<Enc, Name>] extends [never]
        ? NativeMember<ValueOfKey<E, Name>>
        : CodecMember<Enc, Name>

type KeyMembers<E, Enc, CodecSpec, Spec> =
    | SpecFacts<Spec>['list']
    | (SpecFacts<Spec>['leaf'] extends infer N
          ? N extends string
              ? MemberOfName<E, Enc, CodecSpec, N>
              : never
          : never)

/**
 * A key attribute of DynamoDB is `S`, `N` or `B`. One key has one member, so its arms give one member.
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
              : Name extends `${string}${Sep}${string}`
                ? ErrorMessage<NoPathMember<KeyName, Name>>
                : ErrorMessage<NoKeyMember<KeyName, Name>>
        : [Exclude<Own, KeyMember>] extends [never]
          ? IsUnion<Own> extends true
              ? ErrorMessage<`[tableEntry] '${KeyName}' is built from '${ShownPath<Name>}', which is stored as more than one type. A key attribute has one type`>
              : IsUnion<All> extends true
                ? ErrorMessage<`[tableEntry] '${KeyName}' takes '${Name}' as ${Own & string}, and another arm of '${KeyName}' takes another type. A key attribute has one type, so the arms of a key give one member`>
                : Name
          : ErrorMessage<NoKeyMember<KeyName, Name>>
    : never

type NoKeyMember<
    KeyName extends string,
    Name extends string,
> = `[tableEntry] '${KeyName}' is built from '${ShownPath<Name>}', which is stored as none of S, N and B. A key attribute of DynamoDB is S, N or B`

type NoPathCauses =
    'The codec has no field there, or the type does not see below nullable, a ref, a union with a leaf option, or the open rest of the item'

/**
 * The instruction comes first, because the compiler cuts the print of a long type.
 */
type NoPathMember<
    KeyName extends string,
    Name extends string,
> = `[tableEntry] '${KeyName}' is built from '${ShownPath<Name>}', and the type gives no member for that path. Address the attribute itself, or a path that the type enters. ${NoPathCauses}`

type NoPathComponent<Name extends string> =
    `[tableEntry] '${ShownPath<Name>}' is a component, and the codec cannot address that path. Address the attribute itself, or a path that the type enters. ${NoPathCauses}`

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
 * The codec writes no key name: a key is written over a field of that name and removed before a read.
 */
type ValidateKeyNames<Schema, CodecSpec, CodecRest> = [CodecSpec] extends [
    undefined,
]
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
 * Short-circuits to `unknown` when the schema holds no key attribute, so a schema of lists pays nothing.
 */
type ValidateCarriers<Schema, E, CodecSpec, CodecRest> = [
    SpecFacts<Schema[keyof Schema]>['leaf'],
] extends [never]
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
 * The checker evaluates the parameter at each step of inference, where the schema is still the
 * constraint. One test here passes that constraint, in place of one test in each check.
 * Inference reads both branches of each check, and `NoInfer` stops it there, so no check can take
 * the contextual type of a transform. The print of a refusal at the top keeps `NoInfer`, so the
 * refusal of `any` stands outside it.
 */
type ValidateSchema<Schema, E, CodecSpec, CodecRest> =
    string extends keyof Schema
        ? unknown
        : 'any' extends SpecFacts<Schema[keyof Schema]>['exact']
          ? RefuseAny<Schema>
          : NoInfer<
                ValidatePaths<Schema, E> &
                    ValidateRecords<Schema> &
                    ValidateCarriers<Schema, E, CodecSpec, CodecRest> &
                    ValidateKeyNames<Schema, CodecSpec, CodecRest> &
                    ValidateComponents<Schema, E, CodecSpec, CodecRest>
            >

/**
 * A schema with no path reads only the dead arms of its matches with the form `spec`.
 */
type ValidatePaths<Schema, E> = [
    SpecFacts<Schema[keyof Schema]>['exact'],
] extends [never]
    ? ValidateDeadArms<Schema, E>
    : { [K in keyof Schema]: ValidateSpec<E, Schema[K]> }

/**
 * The constraint on `A` matters: a string has a method `at`, so a bare name matches `{ at: unknown }`.
 */
type extractHeadOrPass<T> = T extends {
    readonly at: infer A extends PropertyKey
}
    ? A
    : T

type WholePath = {
    readonly at: PathTuple
    readonly tag?: never
    readonly value?: never
    readonly default?: never
}

/**
 * An entity with a string index signature states no attribute name that `keyof` can find.
 */
type FullKeySpecSimple<Entity> =
    | NonEmptyArray<InputSpec<MergeIntersectionObject<Entity>>>
    | (keyof Entity & string)
    | DottedName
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
 * `Used` holds the discriminators above the match, so an attribute selects one arm only.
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
 * The constraint is shallow: each arm is a loose spec, and ValidatePaths reads the arms.
 */
type PathMatch = {
    discriminator: DottedName
    spec: { [literal: string]: LooseArm }
    cases?: never
}

type PathTupleMatch = {
    discriminator: PathTuple
    spec: { [literal: string]: LooseArm }
    cases?: never
}

/**
 * The constraint is shallow, and ValidatePaths reads the cases.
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
     * `refused` marks a refusal at construction and a broken call. A key refusal is a `CodecError` value.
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

// The runtime uses `as never` casts: the generic types are too complex for TS at the value level.

/**
 * Answers every property with itself, so `infer` can be walked at the type level. Read it through
 * `typeof` and never at runtime. Do not await it:
 * a callable `then` makes the proxy a thenable. Carving out `then` would cost a name mid-walk.
 */
const chainableNoOpProxy: unknown = new Proxy(() => chainableNoOpProxy, {
    get: () => chainableNoOpProxy,
})

/**
 * A path of a key: the names from the top level down. The text of a path is no identity: a name
 * that holds a `.` reads as two names.
 */
type Path = readonly string[]

const isNames = (value: unknown): value is Path =>
    Array.isArray(value) && value.every((name) => typeof name === 'string')

/**
 * The interned paths of the schemas. A path that a caller gives is no entry of this table:
 * `samePath` compares its names.
 */
const heldPaths = new Map<string, Path>()

/**
 * Interns a path of a schema. The JSON text tells two name lists apart. Equal paths share one object,
 * so the `labels` map of a key hits.
 */
const pathOf = (names: Path): Path => {
    const key = JSON.stringify(names)
    const held = heldPaths.get(key)
    if (held !== undefined) return held
    // A copy. A caller that keeps its list cannot change the path in the table.
    const copy = [...names]
    heldPaths.set(key, copy)
    return copy
}

const shown = (path: Path): string => path.join('.')

const shownAt = (at: unknown): string => (isNames(at) ? shown(at) : String(at))

const samePath = (a: Path, b: Path): boolean =>
    a.length === b.length && a.every((name, at) => name === b[at])

/** How a key name reads a value at a carrier: an item reads one way, and the given item of an update reads another. */
type KeyNameReader = (
    attributes: Readonly<Record<string, unknown>>,
    path: Path,
) => unknown

/**
 * The value of a path at an item. Each name reads an own property, and a missing name gives
 * `undefined`.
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

/**
 * A component that prints. A transform prints any value except `undefined`. A plain component also
 * skips `null` and `''`.
 */
type Part = {
    readonly path: Path
    readonly tag: string | false | undefined
    readonly shape: ((value: never) => unknown) | undefined
    readonly value: unknown
}

/** A component of a key spec after `checkComponents`: a record that names its attribute at `at`. */
type Component = {
    readonly at: Path
    readonly tag?: string | false
    readonly value?: (value: never) => unknown
    readonly default?: unknown
}

/**
 * A key spec after `readPaths`, `expandCases` and `checkComponents`. A list holds component records
 * only, so no list item is a bare name.
 */
type Expanded =
    | null
    | undefined
    | { readonly at: Path }
    | readonly Component[]
    | {
          readonly discriminator: Path
          readonly spec: { readonly [literal: string]: Expanded }
      }

const componentOf = (component: unknown): Component | undefined => {
    if (typeof component !== 'object' || component === null) return undefined
    // The checker gives `object` no index (TS2339 on `{}`), so the record is cast.
    const record = component as Record<string, unknown>
    const { at } = record
    // The test narrows `at`, not `record.at`, so the checker rejects the record as a Component (TS2741).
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

const parts = (
    components: readonly unknown[],
    attributes: Record<string, unknown>,
    read: KeyNameReader,
): (Part | undefined)[] =>
    components.map((component) => partOf(component, attributes, read))

const componentName = (component: unknown): string =>
    shownAt(componentOf(component)?.at ?? component)

/**
 * What a key spec gives at the attributes. A literal reads an own property of a match, so a name of
 * the prototype selects no arm.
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

const isWhole = (value: unknown): value is { readonly at: Path } =>
    typeof value === 'object' &&
    value !== null &&
    !Array.isArray(value) &&
    Array.isArray((value as { at?: unknown }).at)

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

/** The case of the label is part of the key text. */
const printedName = (path: Path): string => (path.at(-1) ?? '').toUpperCase()

const isPrefix = (
    above: readonly string[],
    below: readonly string[],
): boolean => above.every((name, at) => name === below[at])

/** A write to a path changes each key that reads a related path. */
const related = (a: Path, b: Path): boolean => {
    const first = a
    const second = b
    return isPrefix(first, second) || isPrefix(second, first)
}

const holdsPath = (path: Path, held: Iterable<Path>): boolean => {
    const names = path
    for (const above of held) if (isPrefix(above, names)) return true
    return false
}

const relatedToAny = (path: Path, names: Iterable<Path>): boolean => {
    for (const name of names) if (related(path, name)) return true
    return false
}

const decidedName = (component: Path): string => component[0] ?? ''

const pathOfName = (name: string): Path => [name]

/** A misspelled property reads at run time as an absent tag or an absent function. */
const componentPropertyNames = ['at', 'tag', 'value', 'default'] as const
const componentProperties: ReadonlySet<string> = new Set(componentPropertyNames)

/**
 * Refuses an invalid key spec once, where the schema is read. A call that reaches this refusal casts
 * around the type. An array is refused: `Array.prototype.at` is a function, and the message would
 * name no cause.
 */
function checkComponents(
    schema: Record<string, unknown>,
    separator: string,
): asserts schema is Record<string, Expanded> {
    const refuse: (key: string, reason: string) => never = (key, reason) => {
        throw new RotoriseError(`'${key}': ${reason}`)
    }
    const list = (key: string, components: readonly unknown[]): void => {
        for (const component of components) {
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
        else if (spec !== null && spec !== undefined && !isWhole(spec))
            refuse(
                key,
                'a key spec is a name, a path, a list of components, null, or a match',
            )
    }
    for (const [key, spec] of Object.entries(schema)) walk(key, spec)
}

const holdsCases = (
    value: unknown,
): value is { discriminator: PropertyKey; cases?: unknown; spec?: unknown } =>
    typeof value === 'object' &&
    value !== null &&
    !Array.isArray(value) &&
    'discriminator' in value &&
    'cases' in value

/**
 * Writes each grouped match as one arm for each literal, at each level. A spec with no group keeps
 * its identity. The refusals name the discriminator and the literal: they are spec text, not item
 * values.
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
        const [literals, arm] =
            Array.isArray(entry) && entry.length === 2 ? entry : []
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

/** The refusal names the key and the place, and never a value of an item. */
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

const pathOfInput = (key: string, place: string, value: unknown): unknown => {
    if (Array.isArray(value)) return pathOfTuple(key, place, value)
    if (typeof value === 'number') return pathOf([String(value)])
    if (typeof value === 'string') {
        if (value === '') {
            throw new RotoriseError(
                `'${key}': ${place} is a name of one character or more`,
            )
        }
        return pathOf([value])
    }
    return value
}

/** A value that is no name and no path stays as it is, and `checkComponents` refuses it. */
const readPaths = (key: string, spec: unknown): unknown => {
    if (Array.isArray(spec)) {
        return spec.map((component) => {
            // `checkComponents` refuses an array as a component.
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

/** A `null` arm, at any depth of a match, gives an item no key. */
const hasNullArm = (spec: unknown): boolean =>
    spec === null ||
    (isMatch(spec) && Object.values(spec.spec).some(hasNullArm))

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
 * A transform can print the empty text at a component, so a full key whose text is empty is
 * refused. The run time refuses an object segment, because a JS value can be an object.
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
        // A default of a type parameter is a type, so the checker takes no literal for `Separator` (TS2322).
        // A call that names a separator fixes `Separator` by that argument.
        separator: Separator = '#' as Separator,
        text?: {
            readonly component: (
                path: Path,
                value: unknown,
                attributes: Record<string, unknown>,
            ) => Result<unknown>
            readonly alone: (
                path: Path,
                value: unknown,
                attributes: Record<string, unknown>,
            ) => Result<unknown>
        },
        reading: KeyNameReader = valueAt,
    ) => {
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
            // A full key is not empty. A partial key can be empty. The error names the key, and no value.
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
                // The error names the discriminator, and no value.
                return keyRefusal(
                    arm.named
                        ? `Discriminator value of ${shown(arm.discriminator)} not found in the spec`
                        : `Discriminator ${shown(arm.discriminator)} not found in the attributes`,
                )
            }
            if (arm.kind === 'null') return undefined
            if (arm.kind === 'attr') {
                const value = reading(attributes, arm.name)
                if (value === null) return undefined
                // A key of one attribute holds the stored form of the attribute, as the row holds it.
                const stored =
                    text === undefined || value === undefined
                        ? value
                        : text.alone(arm.name, value, attributes)
                if (stored instanceof CodecError) return stored
                const empty = nonEmpty(
                    stored,
                    true,
                    `the attribute '${shown(arm.name)}' is empty, so the key is empty. Give '${shown(arm.name)}' a value, or leave it out.`,
                )
                if (empty !== undefined) return empty
                // A typed entry refuses a key attribute that is none of S, N and B (TS2322). The checker
                // does not carry that refusal here, so `stored` is cast. A key attribute of another type passes unchanged.
                return stored as never
            }

            const fullLength = arm.components.length
            let structure = arm.components

            if (config?.depth !== undefined) {
                // A depth that is no non-negative integer prints no key. The error names the key, and no value.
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

            // The text of a component is built where a refusal names it, and not for each print.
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
                        // A present component after the absent one is a hole. The print stops at the
                        // absent component, so it would drop the present one.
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
                // This walk erases the attribute type, so `value` is cast to `never` (TS2345).
                const stored =
                    shape !== undefined
                        ? shape(value as never)
                        : text === undefined
                          ? value
                          : text.component(path, value, attributes)
                if (failed(stored)) return stored
                // `push` refuses an object only. A symbol throws a TypeError at the print, and a function
                // prints its source. A typed entry refuses such an attribute.
                const refusedValue = push(path, undefined, stored as joinable)
                if (refusedValue !== undefined) return refusedValue
                printed++
            }

            // A segment that holds the separator reads back as two. Segments hold only the parts before
            // the first absent part, so a separator in a later part is never read.
            // The refusal names the component, and never the value that it printed.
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

            // A component prints one or two segments, so the count is of components. The trailing
            // separator makes the text end at a segment boundary.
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

type SpecConfig<Spec> = Spec extends string ? never : SpecConfigShape

type NoLiteralSlot<Slot extends string> =
    `[key] ${Slot} is one literal or absent: a wide type or a union does not say which key the call builds`

/**
 * Each reader of a slot reads one value, so a slot holds one literal, `undefined` alone, or nothing.
 * `OfLiteral` is the refusal that one literal can still owe. The refusal lands on the slot.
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
 * A depth that is no non-negative integer keeps no whole number of components. A bigint text holds a
 * whole number only.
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

/** The union covers each arm, because the run time selects the arm by the value. */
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
          // The discriminator is in every call, so its projection is always present.
          | (ProjectPath<Entity, K> &
                ({
                    [V in keyof Arms]: (x: Arms[V]) => void
                }[keyof Arms] extends (x: infer I) => void
                    ? I
                    : never))
    : never

/**
 * An option that holds two literals does not extend the tag of one literal. Each literal reads it.
 * The one literal is tested against the tag, so a tag of two literals matches each literal.
 */
type ExtractVariant<Entity, K, V> = Entity extends unknown
    ? V extends ValueOfKey<Entity, K>
        ? Entity
        : never
    : never

/** The read of an attribute is the cheap case: a path is parsed only where the name holds a `.`. */
type ValueHeldAt<Entity, K> = K extends `${string}${Sep}${string}`
    ? ValueOfKey<Entity, K>
    : K extends keyof Entity
      ? Entity[K]
      : never

type TagVariant<Entity, K extends PropertyKey, V extends PropertyKey> = [
    Entity,
] extends [never]
    ? { [k in K]: V }
    : Entity & { [k in K]: V }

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

type OptimizedAttributes<Entity, Spec, Config extends SpecConfigShape> = show<
    Spec extends DiscriminatedSchemaShape
        ? Spec['discriminator'] extends `${string}${Sep}${string}`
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
 * An empty separator gives `never`. On TypeScript 5.5 and later, the recursion on an empty separator
 * reaches the depth limit before the refusal shows.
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
                  ? // A full key of empty text is refused at run time, so the type drops ''.
                    Exclude<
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
 * A component prints the stored text of its attribute, where the entity holds the caller's value.
 * An `object` attribute prints the view of that object, so a path reads the text of the field below.
 */
type TextView<Entity, CodecSpec, Whole extends boolean = false> = [
    CodecSpec,
] extends [undefined]
    ? Entity
    : { [K in keyof Entity]: TextAt<Entity, K, CodecSpec, Whole> }

/** True keeps a DynamoNumber as the value, for a key of one attribute. */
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

/** A component prints the digits of a `DynamoNumber`. A key of one attribute keeps the value. */
type DigitsOf<Text> = Text extends DynamoNumber ? string : Text

type VariantsOf<CodecSpec> = CodecSpec extends readonly unknown[]
    ? CodecSpec[number]
    : CodecSpec[keyof CodecSpec]

/**
 * The variants that a call names: each variant whose declared attributes admit the value of the call.
 * The type stays the union of all variants when two variants admit the call, as `{ adopted: true }`
 * does where both declare `adopted`, and when no variant admits the call, as `{ kind: 'dog' | 'cat' }`
 * does.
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

/**
 * The entry that `tableEntry` returns. The mapped form makes the alias an object type, so the alias
 * can state the variance of each parameter, and the checker relates two entries by their type
 * arguments. The checker refuses a variance annotation on an alias of an intersection.
 *
 * Each parameter is invariant. An entry writes a row and reads the row back, so an entry with one
 * separator, role or index does not hold another. The annotation also spares the checker the
 * measurement of the variance, which walks each method of the entry at the first compare.
 */
export type TableEntryDefinition<
    in out Entity,
    in out Schema,
    in out Separator extends string,
    in out Roles = undefined,
    in out Indexes = undefined,
> = {
    [K in keyof TableEntryBody<
        Entity,
        Schema,
        Separator,
        Roles,
        Indexes
    >]: TableEntryBody<Entity, Schema, Separator, Roles, Indexes>[K]
}

/**
 * The type of the method `key`. Two generic signatures of `key` do not relate: `Spec` and `Config_`
 * appear in no parameter, so the checker fixes them to their defaults on one side only. An alias makes
 * the checker relate two methods by their type arguments. Each parameter is invariant, as on the entry.
 */
type KeyMethod<
    in out Entity,
    in out Schema,
    in out Separator extends string,
    in out CodecSpec,
> = <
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
) => Result<OptimizedBuiltKey<Attributes, Spec, Separator, Config_, CodecSpec>>

/** The type of the method `unsafeKey`, an alias for the reason of KeyMethod. */
type UnsafeKeyMethod<
    in out Entity,
    in out Schema,
    in out Separator extends string,
    in out CodecSpec,
> = <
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

type TableEntryBody<
    Entity,
    Schema,
    Separator extends string,
    Roles = undefined,
    Indexes = undefined,
> = EntryRows<Entity, Schema, Separator> &
    KeyLayer<Entity, Schema, Separator, undefined, undefined, Roles, Indexes>

/** The row operations of an entry: the entity to the entry, and the entry back to the entity. */
type EntryRows<Entity, Schema, Separator extends string> = {
    /**
     * Converts a raw entity into a table entry with all keys computed.
     *
     * The entry checks no value of the item, so the type refuses a name that the entity does not hold.
     * A variable typed as the entity passes that check. A refusal of a key is a `CodecError` value.
     */
    toEntry: <const ExactEntity extends Entity>(
        item: ExactDeep<Entity, ExactEntity>,
    ) => Result<HeldEntry<ExactEntity, Schema, Separator, undefined, undefined>>

    /** The same, throwing the error that `toEntry` returns. */
    unsafeToEntry: <const ExactEntity extends Entity>(
        item: ExactDeep<Entity, ExactEntity>,
    ) => HeldEntry<ExactEntity, Schema, Separator, undefined, undefined>

    /**
     * Removes the computed keys. A read never reads a key, so a stale key and a missing key give the
     * same entity.
     */
    fromEntry: <
        const Entry extends HeldEntry<
            Entity,
            Schema,
            Separator,
            undefined,
            undefined
        >,
    >(
        entry: Entry,
    ) => DistributiveOmit<Entry, keyof Schema & keyof Entry>
}

/** The key layer that an entry and a table item share. */
type KeyLayer<
    Entity,
    Schema,
    Separator extends string,
    CodecSpec,
    CodecRest,
    Roles,
    Indexes,
> = {
    /**
     * Returns a `CodecError` when a segment of the print holds the separator. The type refuses a key
     * name that the schema does not declare.
     */
    key: KeyMethod<Entity, Schema, Separator, CodecSpec>

    /** The same, throwing the error that `key` returns. */
    unsafeKey: UnsafeKeyMethod<Entity, Schema, Separator, CodecSpec>

    /**
     * The keys a change to these attributes invalidates, rebuilt.
     *
     * Changing an attribute without rewriting the keys built from it leaves an index that points at a
     * value the item no longer has. A change carries every component of each key it touches. A change
     * that touches a table key is refused, because rewriting that key moves the item. A change without
     * a discriminator reads every variant, so it has to carry the discriminator.
     *
     * A key is in `set` or in `remove`, never in both. `set` holds the keys that the item writes after
     * the change. `remove` holds the keys that the item omits.
     *
     * `toEntry` reads a value at a path only, so an attribute whose own name holds a `.` is never read.
     * The given item of this update reads a written name first, then walks into a written object, so a
     * component above a written path reads no value. With a codec, the run time refuses a name that the
     * codec does not write.
     *
     * A refusal of the change is a value: a `CodecError` of the kind `decided`, `rewrite`, `key` or `separator`.
     */
    keyUpdates: <const Changed extends ChangeShape<Entity>>(
        changed: NamesChecked<CodecSpec, ChangeShape<Entity>, Changed> &
            ChangeRefusal<
                ChangeShape<Entity>,
                Schema,
                Roles,
                Changed,
                DecidedValues<CodecSpec>
            >,
    ) => Result<KeyUpdate<AbsentKeyNames<Schema>>>

    /** The same, throwing the error that `keyUpdates` returns. */
    unsafeKeyUpdates: <const Changed extends ChangeShape<Entity>>(
        changed: NamesChecked<CodecSpec, ChangeShape<Entity>, Changed> &
            ChangeRefusal<
                ChangeShape<Entity>,
                Schema,
                Roles,
                Changed,
                DecidedValues<CodecSpec>
            >,
    ) => KeyUpdate<AbsentKeyNames<Schema>>

    /**
     * The named keys, encoded, as the `Key` of a request.
     *
     * A refusal of the attributes is a `CodecError` value. The type refuses a name that the schema does
     * not declare.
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

    /** A type-only member. The run time holds a proxy, so read it with `typeof`. */
    infer: HeldEntry<Entity, Schema, Separator, CodecSpec, CodecRest>

    /**
     * Builds property paths as strings, for UpdateExpressions or ProjectionExpressions.
     *
     * A name that holds other characters than a letter, letters, digits and `_` is refused, such as
     * `'rabies.2024'`. A reserved word of DynamoDB, such as `name`, needs a placeholder of
     * `ExpressionAttributeNames`.
     */
    path: () => PathOf<
        HeldEntry<Entity, Schema, Separator, CodecSpec, CodecRest>
    >
} & ([TableKeys<Roles>] extends [never]
    ? Record<never, never>
    : {
          /**
           * The table's keys, encoded, in role order. Absent unless the entry declares the `key`
           * option, which names the keys that address the table.
           */
          keys(
              attributes: Partial<Entity> & Record<string, unknown>,
          ): Result<AttributeMap>

          /** The same, throwing the error that `keys` returns. */
          unsafeKeys(
              attributes: Partial<Entity> & Record<string, unknown>,
          ): AttributeMap

          /**
           * The condition of a query on the table. A first component with `tag: false` gives no
           * sort condition.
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
              /** The condition of a query on an index that the `indexes` option names. */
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
 * Intersected with the options argument, because the codec arrives there and fixes `CodecSpec`. A
 * check on the schema would run before the codec was known.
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
 * A whole row: the attributes the codec writes, and the keys the schema computes. A composite key is
 * a joined string, so the schema carries each key as `S`. A key that a variant computes as `undefined`
 * is absent from the row.
 */
type EncodedItem<
    Entity,
    Schema,
    CodecSpec,
    CodecRest,
    Separator extends string,
> = [Schema] extends [never]
    ? // An intersection with `never` is `never`, a row that nobody can read.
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

/** The member that the codec stores for key `K`. `toEntry` holds the value that the AWS SDK marshaller writes. */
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

type KeyAttribute<Members> = Carrying<Members & AttributeName>

/**
 * A key the schema names, kept when whether it may be absent matches `Absent`.
 *
 * The `string extends K` guard keeps the result an AttributeMap. The optional half of an index
 * signature is `Attribute<'S'> | undefined`, which no request accepts.
 */
type NamedKey<
    Schema,
    Entry,
    K extends keyof Schema,
    Absent extends boolean,
> = string extends K ? never : KeyWhere<Schema, Entry, K, Absent>

/** A key that can be absent is `undefined` in the entry, and the run time writes no such key. */
type KeyWhere<Schema, Entry, K extends keyof Schema, Absent extends boolean> = (
    undefined extends Entry[K & keyof Entry]
        ? true
        : false
) extends Absent
    ? K
    : never

/** A tagged spec is a map of variants, so the shape is the union of what each variant writes. */
type EncodedAttributes<CodecSpec, CodecRest> =
    IsVariantSpec<CodecSpec> extends true
        ? EncodedVariants<CodecSpec>
        : EncodedBy<CodecSpec, CodecRest>

/** DynamoDB addresses an item by one partition key and at most one sort key, and cannot update either. */
type KeyRoles<Name extends string = string> = {
    readonly partition: Name
    readonly sort?: Name
}

/** The roles are a parameter of the entry, so a spec keeps the type that the caller wrote. */
type TableKeys<Roles> = Roles extends KeyRoles
    ?
          | Roles['partition']
          | (Roles extends { readonly sort: infer Sort extends string }
                ? Sort
                : never)
    : never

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

/**
 * A key of the table exists on every item, because DynamoDB stores no item without its partition key
 * and, where the table has one, its sort key. A `null` arm gives an item no key, so a table role
 * refuses a key with a `null` arm at any depth. An index takes such a key: the item is then not in it.
 */
type TotalRoles<Roles, Schema> = {
    readonly [R in keyof Roles as Roles[R] extends keyof Schema
        ? HasNullArm<Schema[Roles[R]]> extends true
            ? R
            : never
        : never]: ErrorMessage<`[key] '${Roles[R] & string}' has a null arm, and a key of the table exists on every item`>
}

type HasNullArm<Spec> = [Spec] extends [null]
    ? true
    : Spec extends { readonly spec: infer Arms }
      ? true extends { [L in keyof Arms]-?: HasNullArm<Arms[L]> }[keyof Arms]
          ? true
          : false
      : false

type DistinctIndexes<Indexes> = Indexes extends undefined
    ? unknown
    : { readonly [Index in keyof Indexes]: DistinctRoles<Indexes[Index]> }

/** The condition of a query on a sort key. A prefix is a joined string, so `beginsWith` carries `S`. */
type SortCondition<Name extends string = string> =
    | { readonly name: Name; readonly equals: Carrying<KeyMember> }
    | { readonly name: Name; readonly beginsWith: Attribute<'S'> }

/**
 * The condition of a query, as names and encoded values. A query on a table carries no index name.
 * Rotorise builds no expression string.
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

/** Touched: equal to, below, or above a name. */
type TouchedBy<Components, Names> = Components extends string
    ? Names extends string
        ? Components extends Names | `${Names}${Sep}${string}`
            ? Components
            : Names extends `${Components}${Sep}${string}`
              ? Components
              : never
        : never
    : never

/** Held: equal to or below a name. */
type HeldBy<Components, Names> = Components extends string
    ? Names extends string
        ? Components extends Names | `${Names}${Sep}${string}`
            ? Components
            : never
        : never
    : never

/**
 * The table keys a change would move the item out of. Rewriting a table key is a delete and a create,
 * so the change refuses it. The service rejects it too, but its error does not say why.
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
 * Whether a key spec can give no key. A `null` arm can give no key. The type does not read the
 * attribute, so a required attribute is in the set too.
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
 * The attributes a key is built from, at the type level. The check reports a missing attribute while
 * the call is written, not at run time.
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
                    ? AtText<Named> & string
                    : never
          }[number]
        : Spec extends { readonly at: infer Named extends PathTuple }
          ? AtText<Named> & string
          : Spec extends {
                  discriminator: infer Joined extends string
                  spec: infer Variants
              }
            ? // The discriminator selects the list that applies, so it is a component of the key.
              Joined | VariantComponents<Variants, Joined, Given>
            : never

/**
 * The components of the variants that the given discriminant selects, or of every variant. The
 * discriminator can name a path below the top level, as `meta.kind` does. A discriminant that is no
 * literal of a variant selects every variant.
 */
type VariantComponents<Variants, Discriminator extends string, Given> = [
    ValueAt<Given, Discriminator>,
] extends [never]
    ? KeyComponents<Variants[keyof Variants], Given>
    : ValueAt<Given, Discriminator> extends infer Picked extends keyof Variants
      ? KeyComponents<Variants[Picked], Given>
      : KeyComponents<Variants[keyof Variants], Given>

/**
 * The components a change touches but does not carry, across every key it touches. `never` when the
 * change is self-sufficient. A table key that the change touches is refused by `MovesTheItem`.
 *
 * `KeyComponents` is bound once for each key. Asking twice made this the most expensive type in the
 * signature.
 */
type MissingComponents<Schema, Changed, Known = never, Given = Changed> = {
    [K in keyof Schema]: KeyComponents<Schema[K], Given> extends infer Of
        ? [TouchedBy<Of, Exclude<keyof Changed, Known>>] extends [never]
            ? never
            : Exclude<Of, HeldBy<Of, keyof Changed | Known>>
        : never
}[keyof Schema]

/**
 * The attributes that the keys tie to a set of attributes, the set included. Two attributes are tied
 * when a key holds both. The recursion ends because each step only grows a finite union. The refusal
 * reads the block on the failing path only, so a complete change never pays for it.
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

/** The table keys that hold a component of the block. */
type FrozenBy<Schema, Roles, Given, Block> = {
    [K in TableKeys<Roles> & keyof Schema]: [
        TouchedBy<KeyComponents<Schema[K], Given>, Block>,
    ] extends [never]
        ? never
        : K
}[TableKeys<Roles> & keyof Schema]

/**
 * The shape of a change: the entity, partial. No written path is a prefix of another. A nested key
 * component is written through its parent object.
 */
type ChangeShape<Entity> = Partial<Entity>

type ShapeAt<Shape, K> = Shape extends unknown
    ? K extends keyof Shape
        ? Exclude<Shape[K], undefined>
        : never
    : never

/** A leaf is one value that `ExactDeep` does not walk into. */
type Leaf =
    | ((...args: never[]) => unknown)
    | Uint8Array
    | ReadonlySet<unknown>
    | ReadonlyMap<unknown, unknown>
    | Date

/** Compares a list element by element, and keeps the form of the list, a tuple included. */
type ExactAt<Shape, Candidate> = Candidate extends readonly unknown[]
    ? [Shape] extends [readonly (infer Element)[]]
        ? { [I in keyof Candidate]: ExactAt<Element, Candidate[I]> }
        : Candidate
    : Candidate extends object
      ? [Shape] extends [Leaf]
          ? Candidate
          : unknown extends Shape
            ? Candidate
            : ExactDeep<Shape, Candidate>
      : Candidate

/** A name that the shape does not hold is refused at each depth, because the codec refuses the same object. */
type ExactDeep<Shape, Candidate> = ExactIn<Chosen<Shape, Candidate>, Candidate>

/**
 * A codec refuses each name that it does not write, at run time and as a value, so the type checks the
 * names only where no codec exists. The check of a union entity costs a product of its members.
 */
type NamesChecked<CodecSpec, Shape, Candidate> = [CodecSpec] extends [undefined]
    ? ExactDeep<Shape, Candidate>
    : Candidate

type ExactIn<Shape, Candidate> = Candidate & {
    [K in keyof Candidate]: K extends EntityNames<Shape>
        ? ExactAt<ShapeAt<Shape, K>, Candidate[K]>
        : never
}

/**
 * The members of a union of shapes that the candidate can be. A member that shares no literal with
 * the candidate is not the member of the codec, so dropping it never refuses an admitted value.
 *
 * The test is the intersection of the member and the candidate. An intersection of two objects with
 * disjoint unit types at one property reduces to `never`. This rule depends on the compiler version, so each
 * supported version must be tested.
 */
type Chosen<Shape, Candidate> = Shape extends unknown
    ? [Shape & Candidate] extends [never]
        ? never
        : Shape
    : never

/**
 * The one site that distributes over the options of a change: each reader below reads one object type.
 * The refused options are collected first, because `unknown | X` is `unknown` and would delete the
 * refusal.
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

/**
 * A slice refuses a change where one variant of the slice refuses the change. A variant reads the
 * shape that its codec decodes, and the decided values of its codec, which hold the tag. The
 * refusals are collected first, because `unknown | X` is `unknown`.
 */
type SliceRefusal<Schema, Roles, CodecSpec, Literal, Changed> = (
    Literal extends keyof CodecSpec
        ? Refused<
              ChangeRefusal<
                  ChangeShape<ObjectOf<CodecSpec[Literal]>>,
                  Schema,
                  Roles,
                  Changed,
                  DecidedValues<Pick<CodecSpec, Literal>>
              >
          >
        : never
) extends infer Refusal
    ? [Refusal] extends [never]
        ? unknown
        : Refusal
    : never

/**
 * The variants that a pattern keeps, as `extract` keeps them at run time: a variant holds each name
 * that the pattern requires, and its value at each name meets the value of the pattern. A variant
 * with no name that the pattern holds as optional meets the pattern, at the absence. The
 * intersection of two disjoint unit types is `never`, so a tag in the pattern selects by the literal.
 */
type KeptBy<CodecSpec, Shape> = {
    [V in keyof CodecSpec]: Meets<ObjectOf<CodecSpec[V]>, Shape> extends true
        ? V
        : never
}[keyof CodecSpec]

type Meets<Variant, Shape> = [
    Exclude<
        {
            [K in keyof Shape]-?: object extends Pick<Shape, K> ? never : K
        }[keyof Shape],
        keyof Variant
    >,
] extends [never]
    ? [
          {
              [K in keyof Shape & keyof Variant]: [
                  Variant[K] & Shape[K],
              ] extends [never]
                  ? K
                  : never
          }[keyof Shape & keyof Variant],
      ] extends [never]
        ? true
        : false
    : false

/**
 * The names where the pattern narrows a kept variant: the value of the variant is wider than the
 * value of the pattern. A slice keeps whole variants, and `item` refuses such a pattern at run time.
 */
type NarrowedBy<CodecSpec, Kept, Shape> = Kept extends keyof CodecSpec
    ? {
          [K in keyof Shape & keyof ObjectOf<CodecSpec[Kept]>]: [
              ObjectOf<CodecSpec[Kept]>[K],
          ] extends [Shape[K]]
              ? never
              : K
      }[keyof Shape & keyof ObjectOf<CodecSpec[Kept]>]
    : never

type SliceRefused<CodecSpec, Shape> = [KeptBy<CodecSpec, Shape>] extends [never]
    ? ErrorMessage<'[slice] the pattern keeps no variant of the codec'>
    : [NarrowedBy<CodecSpec, KeptBy<CodecSpec, Shape>, Shape>] extends [never]
      ? unknown
      : ErrorMessage<`[slice] a slice keeps whole variants, and the pattern narrows '${NarrowedBy<CodecSpec, KeptBy<CodecSpec, Shape>, Shape> & string}'`>

/** The sugar of `extract`: the pattern is the pattern that `extract` takes. */
type SliceOf<Entity, Schema, Roles, CodecSpec> = <
    const Pattern extends { readonly spec: Record<string, unknown> },
>(
    pattern: Pattern & SliceRefused<CodecSpec, ObjectOf<Pattern['spec']>>,
) => TableSlice<
    Entity,
    Schema,
    Roles,
    CodecSpec,
    KeptBy<CodecSpec, ObjectOf<Pattern['spec']>>
>

/**
 * **A slice of a table item**: a set of variants of its tagged codec. The item holds one variant of
 * the set, and the update does not know which. The type has a name, so the declaration of a
 * consumer names the type and does not expand it.
 */
export type TableSlice<Entity, Schema, Roles, CodecSpec, Literal> = {
    /**
     * The key update that every variant of the slice gives. Where two variants give different
     * updates, the refusal is a value of the kind `slice`.
     */
    keyUpdates: <const Changed extends ChangeShape<Entity>>(
        changed: Changed &
            SliceRefusal<Schema, Roles, CodecSpec, Literal, Changed>,
    ) => Result<KeyUpdate<AbsentKeyNames<Schema>>>
    /** The same, throwing the error that `keyUpdates` returns. */
    unsafeKeyUpdates: <const Changed extends ChangeShape<Entity>>(
        changed: Changed &
            SliceRefusal<Schema, Roles, CodecSpec, Literal, Changed>,
    ) => KeyUpdate<AbsentKeyNames<Schema>>
    /**
     * The guard of the slice: the condition that the item holds a variant of the slice. The patch of
     * `keyUpdates` holds only for such an item, so put the guard in the `ConditionExpression` of the
     * write. The guard is `preconditions` of the extraction at the root by the pattern of the slice, so
     * the guard and the variants of the slice come from one selection.
     */
    readonly preconditions: Result<readonly Precondition[]>
}

type OptionRefusal<Entity, Schema, Roles, Changed, Decided> =
    | UnknownNames<Entity, Changed>
    | Refused<KeyUpdateRefusal<Schema, Roles, Changed, Decided>>

type Refused<R> = unknown extends R ? never : R

type UnknownNames<Entity, Changed> = [
    Exclude<keyof Changed, EntityNames<Partial<Entity>>>,
] extends [never]
    ? never
    : ErrorMessage<`[keyUpdates] the entity holds no attribute '${Exclude<keyof Changed, EntityNames<Partial<Entity>>> & string}'`>

type EntityNames<E> = E extends unknown ? keyof E : never

/** The refusal lands on the parameter. */
type KeyUpdateRefusal<Schema, Roles, Changed, Decided> = KeyRefusal<
    Schema,
    Roles,
    Changed,
    keyof Decided,
    Changed & Decided
>

/** The block is bound once with `infer`, because naming it twice evaluates it twice. */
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

/** The entity can type a decided attribute wider than the codec does, so the entity is not read. */
type DecidedValues<Spec> = {
    [K in ConstantAttributes<Spec>]: IsVariantSpec<Spec> extends true
        ? AcrossVariants<Spec, K> extends readonly [unknown, infer Value]
            ? Value
            : unknown
        : ConstantValue<Spec[K & keyof Spec]>
}

/**
 * The attributes whose codec admits exactly one value. Gated on the codec, not the entity type,
 * because a type is gone at run time and a codec is not. `never` without a codec.
 */
export type ConstantAttributes<Spec> = [Spec] extends [undefined]
    ? never
    : IsVariantSpec<Spec> extends true
      ? AgreedAttributes<Spec>
      : {
            // The type matches `constantOf`: a codec that admits two values decides no constant.
            [K in keyof Spec]: [ConstantPairOf<Spec[K]>] extends [never]
                ? never
                : K
        }[keyof Spec]

/**
 * Structural, because a codec is gone by the time this is asked. An attribute codec reads and writes;
 * a variant's map of codecs does not.
 */
type IsVariantSpec<Spec> = [Spec[keyof Spec]] extends [
    // A codec has a pair, and a field has a mark. A variant has neither.
    { readonly unsafeEncode: unknown; readonly unsafeDecode: unknown } | Field,
]
    ? false
    : true

/**
 * A name that may be absent decides no constant. A fill is always written, so the fill decides.
 */
type ConstantPairOf<C> = C extends {
    readonly mark: 'fill'
    readonly [markedCodec]: infer Marked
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
 * `unknown`, not `never`, because the variants are unioned: `never` vanishes, and `unknown` absorbs.
 */
type ConstantOrAny<C> = [ConstantPairOf<C>] extends [never]
    ? unknown
    : ConstantPairOf<C>

type AcrossVariants<Variants, K> = {
    [V in keyof Variants]: K extends keyof Variants[V]
        ? ConstantOrAny<Variants[V][K]>
        : unknown
}[keyof Variants]

/**
 * `keyof` of a union is the keys that every variant shares, so an attribute one variant lacks is not agreed.
 */
type AgreedAttributes<Variants> = {
    [K in keyof Variants[keyof Variants]]: AcrossVariants<
        Variants,
        K
    > extends infer Said
        ? // bound once: `Said` is read twice, and each read walks every variant
          [Said] extends [readonly [unknown, unknown]]
            ? IsUnion<Said> extends true
                ? never
                : K
            : never
        : never
}[keyof Variants[keyof Variants]]

/**
 * `native` writes the value, so a value that the store refuses is refused here too.
 * An `N` key orders by number, so a number is `N`, not `S`.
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
 * A caller without the type gets keys joined with the default, so the runtime refuses the bare form.
 */
const refuseBareSeparator = (): never => {
    throw new RotoriseError(
        'tableEntry takes the separator in the options: pass { separator }, not a bare string',
    )
}

/**
 * An entry has no codec, so the numeral of a key of `N` is the print of a `number` or of a `bigint`.
 * The AWS SDK marshaller writes an integer past the safe range in full, as a `bigint`.
 */
const heldKey = (
    key: Carrying<KeyMember>,
): string | number | bigint | Uint8Array => {
    if ('S' in key) return key.S
    if ('B' in key) return key.B
    const held = Number(key.N)
    return Math.abs(held) <= Number.MAX_SAFE_INTEGER ? held : BigInt(key.N)
}

/** A key holds one of `S`, `N` and `B`, so two keys are equal where the member and the stored value are equal. */
const sameKey = (one: AttributeValue, other: AttributeValue): boolean => {
    if (one.S !== undefined) return one.S === other.S
    if (one.N !== undefined) return one.N === other.N
    const bytes = other.B
    return (
        one.B !== undefined &&
        bytes !== undefined &&
        one.B.length === bytes.length &&
        one.B.every((byte, at) => byte === bytes[at])
    )
}

/** Two refusals are equal where the kind and the message are equal. Two patches are equal where each key is equal. */
const sameUpdate = (
    one: Result<KeyUpdate<string>>,
    other: Result<KeyUpdate<string>>,
): boolean => {
    if (failed(one) || failed(other))
        return (
            failed(one) &&
            failed(other) &&
            one.kind === other.kind &&
            one.message === other.message
        )
    const names = Object.keys(one.set)
    return (
        names.length === Object.keys(other.set).length &&
        names.every((name) => {
            const value = one.set[name]
            const twin = other.set[name]
            return (
                value !== undefined &&
                twin !== undefined &&
                sameKey(value, twin)
            )
        }) &&
        one.remove.join('\u0000') === other.remove.join('\u0000')
    )
}

/**
 * The variants that a pattern keeps, as a tagged item. A variant is kept whole: `item` refuses a
 * pattern that narrows an attribute of a variant, and a pattern that keeps no variant. The refusal
 * is a refusal at construction.
 */
const keptBy = (codec: TaggedRuntime, pattern: unknown): TaggedRuntime => {
    let kept: unknown
    try {
        kept = item(extract(codec as never, pattern as never) as never)
    } catch (error) {
        if (!(error instanceof CodecError)) throw error
        throw new RotoriseError(
            `a slice keeps whole variants of the codec, so the pattern selects variants by the tag or by a name, and narrows no attribute: ${error.message}`,
        )
    }
    // the slice of a tagged codec keeps the tag, so an untagged slice is a broken invariant
    if (!isTagged(kept))
        throw new RotoriseError('the slice of a tagged codec has no tag')
    return kept
}

/** The kind lets a caller tell a key refusal from a codec refusal. */
const keyRefusal = (
    message: string,
    kind: CodecError['kind'] = 'key',
): CodecError => new CodecError(message, kind)

/** The refusal of a key value that DynamoDB cannot store. It names the key, never the value. */
const notAKey = (name: string): CodecError =>
    keyRefusal(
        `'${name}' is built from a value that DynamoDB cannot store as a key. A key is a non-empty string, a number, or a non-empty Uint8Array.`,
    )

/** The codec refusal holds the value, so this refusal states its own message and no value. */
const codecRefuses = (path: Path, refusal: CodecError): CodecError =>
    keyRefusal(
        `the codec refuses the value at '${shown(path)}', so the key cannot hold the value.`,
        refusal.kind,
    )

/** The first slot that writes the value wins. A refusal is the refusal of the last slot. */
const keyAttribute = (
    slots: readonly Field[],
    value: unknown,
): AttributeValue | CodecError | undefined => {
    let refused: CodecError | undefined
    for (const slot of slots) {
        const written = encodeAny(entryCodec(slot), value)
        if (!(written instanceof CodecError)) return written
        refused = written
    }
    return refused
}

/** DynamoDB refuses an empty `S` or `B` key, so the empty value is refused here too. */
const keyOfAttribute = (
    name: string,
    written: AttributeValue,
): Result<Carrying<KeyMember>> => {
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
    return notAKey(name)
}

/**
 * `keys` is `(keyof T & string)[]`, so a renamed member fails the compile, not the probe.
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

type ItemCodecRuntime = ItemCodec<
    Record<string, unknown>,
    Record<string, ObjectSlot>
>

/**
 * The item mark separates an item codec from an object codec, which writes an attribute and not an item.
 * `rest` separates an item codec from a tagged codec, which has no single set of attributes.
 */
const isItemCodec = (value: unknown): value is ItemCodecRuntime =>
    callable<ItemCodecRuntime>(value, ['unsafeEncode', 'unsafeDecode']) &&
    itemMark in value &&
    'rest' in value

const isCodecLike = (value: unknown): value is AnyCodec =>
    callable<AnyCodec>(value, ['unsafeEncode', 'unsafeDecode'])

/** A tagged codec the library builds always has `variantOf` and `variants`, so the guard asks for them. */
type TaggedRuntime = TaggedCodec<
    Record<string, unknown>,
    Record<string, Record<string, ObjectSlot>>
> & {
    readonly variantOf: (
        item: Record<string, unknown>,
    ) => ItemCodecRuntime | CodecError
    readonly variants: () => readonly ItemCodecRuntime[]
}

/** A codec built by hand may carry no readers, so the result can be `undefined`. */
const carriedReads = (codec: object): PathReads | undefined =>
    // the slot is a symbol that no published type declares
    (codec as { readonly [readSlot]?: PathReads })[readSlot]

/**
 * The readers belong to the codec layer. Each takes the codec as an argument, and the slot only carries them,
 * so a bundle that builds no codec holds no interpreter.
 */
type Accepted = {
    readonly codec: ItemCodecRuntime | TaggedRuntime
    readonly reads: PathReads
}

const isTagged = (value: unknown): value is TaggedRuntime =>
    callable<TaggedRuntime>(value, [
        'unsafeEncode',
        'unsafeDecode',
        'variantOf',
        'variants',
    ]) && typeof value.discriminator === 'string'

/**
 * A decimal is an object, so two decimals are one constant when they print alike.
 * The key is built from that print.
 */
const sameConstant = (written: unknown, constant: unknown): boolean =>
    Object.is(written, constant) ||
    (typeof written === 'object' &&
        written !== null &&
        typeof constant === 'object' &&
        constant !== null &&
        String(written) === String(constant))

/** A throw of the caller's adapter is a bug, so the entry refuses with the cause. */
const decidedBy = (component: string, slot: Field): unknown => {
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

const agreedConstant = (codec: TaggedRuntime, component: string): unknown => {
    let agreed: unknown
    for (const name of Object.keys(codec.spec)) {
        const found = own(codec.spec, name)?.[component]
        const value = found && decidedBy(component, fieldOf(found))
        if (value === undefined) return undefined
        if (agreed === undefined) agreed = value
        else if (!sameConstant(agreed, value)) return undefined
    }
    return agreed
}

/**
 * The runtime mirror of `KeyComponents`. The type decides what a key asks for, and this decides what it needs.
 * `given` narrows a discriminated spec to the chosen variant.
 */
export const keyComponents = (
    spec: unknown,
    given: Record<string, unknown> = {},
): readonly (readonly string[])[] => [
    ...componentsOf(readPaths('the spec', spec), given, valueAt).components,
]

/** `narrows` is false without a discriminator, so the walk runs once at declaration. */
const componentsOf = (
    spec: unknown,
    given: Record<string, unknown>,
    read: KeyNameReader,
): { components: ReadonlySet<Path>; narrows: boolean } => {
    const components = new Set<Path>()
    let narrows = false

    const walk = (value: unknown): void => {
        if (value === null || value === undefined) return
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

        // TS2339: `object` has no `discriminator` or `spec` member, so the value is cast here.
        const { discriminator, spec: variants } = value as {
            discriminator?: unknown
            spec?: Record<string, unknown>
        }
        if (!isNames(discriminator)) return
        components.add(discriminator)
        narrows = true

        // a known discriminant chooses one variant. The others describe another item.
        const chosen = read(given, discriminator)
        if (!isValue(chosen)) {
            for (const variant of Object.values(variants ?? {})) walk(variant)
            return
        }
        // an own property: a prototype name, such as `toString`, names no variant
        if (variants !== undefined && Object.hasOwn(variants, String(chosen)))
            walk(variants[String(chosen)])
    }

    walk(spec)
    return { components, narrows }
}

type PlainComponent = string | number | bigint | boolean | null | undefined

/** A transform prints what its function gives, so it is no stored name. */
type StoredName<C> = C extends string | number
    ? `${C}`
    : C extends { readonly at: infer P extends string | number | PathTuple }
      ? C extends { readonly value: unknown }
          ? never
          : `${AtText<P> & (string | number)}`
      : never

/** A name that stands alone is a key of one attribute, and `ValidateLeaf` checks it, so it is no component here. */
type ComponentNames<Schema> = SpecFacts<Schema[keyof Schema]>['names']

/** A name with the separator is a path, and a number name can find a number key. */
type PathOrNumberName = `${string}${Sep}${string}` | `${number}`

/**
 * Each other name is a key of the variant or reads nothing, so one indexed access reads all of them.
 * A read of each name in each variant costs the product of the two counts.
 */
type ValuesOfNames<E, Names> =
    | (E extends unknown
          ? E[Extract<Exclude<Names, PathOrNumberName>, keyof E>]
          : never)
    | (Extract<Names, PathOrNumberName> extends infer Rest
          ? Rest extends unknown
              ? ValueOfKey<E, Rest>
              : never
          : never)

/** An object prints as its `toString`, so it is refused. `Own` names the kind of entry in the message. */
type RefuseObject<
    E,
    Name extends string,
    Own extends string,
> = unknown extends ValueOfKey<E, Name>
    ? unknown
    : [ValueOfKey<E, Name>] extends [PlainComponent]
      ? unknown
      : ErrorMessage<`[tableEntry] '${ShownPath<Name>}' holds an object, and ${Own} prints its toString. Give the attribute a codec that writes text or a number`>

/** The refusal lands on the wrong component. `Enc` is `never` for an entry with no codec. */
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

/** A key segment is text or a number, so a codec member other than `S` or `N` is refused. */
type RefuseComponent<E, Enc, CodecSpec, Name extends string> = [Enc] extends [
    never,
]
    ? RefuseObject<E, Name, 'an entry with no codec'>
    : Name extends `${string}${Sep}${string}`
      ? // a text that holds the separator is a path, so the codec writes the member at the path
        CodecMemberAtPath<CodecSpec, Name> extends infer M
          ? [M] extends [never]
              ? ErrorMessage<NoPathComponent<Name>>
              : [Exclude<M, 'S' | 'N'>] extends [never]
                ? unknown
                : ErrorMessage<`[tableEntry] '${ShownPath<Name>}' is a component, and the codec writes it as ${Exclude<M, 'S' | 'N'> & string}. A component is text or a number: write the attribute as S or N`>
          : never
      : [Exclude<CodecMember<Enc, Name>, 'S' | 'N'>] extends [never]
        ? unknown
        : ErrorMessage<`[tableEntry] '${ShownPath<Name>}' is a component, and the codec writes it as ${Exclude<CodecMember<Enc, Name>, 'S' | 'N'> & string}. A component is text or a number: write the attribute as S or N`>

/** `unknown` passes, because the check cannot read it. One test of the union of names is the cheap path. */
type ValidateComponents<Schema, E, CodecSpec, CodecRest> = [CodecSpec] extends [
    undefined,
]
    ? [ValuesOfNames<E, ComponentNames<Schema>>] extends [PlainComponent]
        ? unknown
        : {
              [K in keyof Schema]: RefuseComponents<E, never, never, Schema[K]>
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

type RefuseEach<Schema, E, CodecSpec, CodecRest> = {
    [K in keyof Schema]: RefuseComponents<
        TextView<E, CodecSpec>,
        EncodedAttributes<CodecSpec, CodecRest>,
        CodecSpec,
        Schema[K]
    >
}

/**
 * A plain `string` is no literal, so the type cannot count it, and the run time counts it. The type counts UTF-16 units, and the run time counts code points.
 */
type ManyCharacters<S extends string> = string extends S
    ? false
    : S extends `${infer _Head}${infer Rest}`
      ? '' extends Rest
          ? false
          : true
      : false

/** A built codec carries the readers of a path, and a record carries none. */
type BuiltCodecOnly<S> = [S] extends [undefined]
    ? unknown
    : S extends { readonly [itemMark]: true }
      ? unknown
      : ErrorMessage<'[tableEntry] a record of attributes is no codec. Pass a codec that `item` builds, as item(object({ ... }))'>

/**
 * The decode side is covariant. The encode parameters are not compared, because a narrower codec refuses a value at run time.
 * The encode members are `unknown`, not signatures: the comparison of a signature builds the type that the encode returns.
 * The pin of the written attributes is omitted: the codec and the check build the pin from one spec, so the pins are equal.
 */
type NarrowerItemCodec<Entity, Spec, Rest> = Omit<
    ItemCodec<Entity, Spec, Rest>,
    'encode' | 'unsafeEncode' | typeof writesMarker
> & {
    readonly encode: unknown
    readonly unsafeEncode: unknown
}

/**
 * The entry passes the spec without `NoInfer`. `ObjectOf` of a `NoInfer` spec is a second instantiation, and the codec already built `ObjectOf` of the spec.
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

type LackedBy<E, S> = Exclude<keyof S, keyof E>

type MismatchedIn<E, S> = [
    Pick<ObjectOf<S>, keyof S & keyof E & keyof ObjectOf<S>>,
] extends [Pick<E, keyof S & keyof E>]
    ? never
    : MismatchedField<E, S>

type MismatchedField<E, S> = {
    [K in keyof S & keyof E]: [
        Pick<ObjectOf<S>, K & keyof ObjectOf<S>>,
    ] extends [Pick<E, K>]
        ? never
        : K
}[keyof S & keyof E]

/**
 * The compiler reports the first of two failing arguments. The key carriers come first, and an untagged codec gives them no member to read, so they step aside here.
 */
type CodecRefused<Entity, CodecSpec> = IsUnion<Entity> extends true
    ? [CodecSpec] extends [undefined]
        ? false
        : [CodecSpec] extends [{ readonly discriminator: unknown }]
          ? false
          : [CodecSpec] extends [
                  {
                      readonly [itemMark]: true
                      readonly spec: readonly unknown[]
                  },
              ]
            ? true
            : false
    : false

/** The record infers `CodecSpec`, and the error lands on `codec` with its text first. */
type TaggedOrRefused<Entity, CodecSpec> = IsVariantSpec<CodecSpec> extends true
    ? TaggedCodec<Entity, CodecSpec>
    : ErrorMessage<'[tableEntry] an entity that is a union takes a codec `union` built with a discriminator, because a record of codecs states the attributes of one variant'> &
          CodecSpec

/**
 * The run time of a table: the key layer, and the row operations. Without a codec the row operations are
 * those of an entry, and with a codec those of a table item. The run time states none of the type
 * parameters, so each public constructor casts the result.
 */
const buildTable = (
    schema: Record<string, unknown>,
    options: unknown,
): Record<string, unknown> => {
    // TS2339: the type of `options` holds an `ErrorMessage` for a bare separator, which `refuseBareSeparator` throws on.
    const {
        codec: codecSpec,
        separator,
        key: roles,
        indexes,
    } = (
        typeof options === 'string' ? refuseBareSeparator() : (options ?? {})
    ) as {
        codec?: unknown
        separator?: string
        key?: KeyRoles
        indexes?: Readonly<Record<string, KeyRoles>>
    }

    const sep = separator ?? '#'
    // a plain `string` separator is no literal, so the type cannot refuse it
    if (sep === '' || typeof sep !== 'string') {
        throw new RotoriseError('Separator must not be an empty string')
    }
    // a longer separator joins two lists into one key
    if (Array.from(sep).length !== 1) {
        throw new RotoriseError('Separator must be one character')
    }

    const expanded = Object.fromEntries(
        Object.entries(schema).map(([name, spec]) => [
            name,
            expandCases(readPaths(name, spec)),
        ]),
    )

    // construction refuses a role that names no key, or one key twice, as the type does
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
    for (const name of tableKeyNames)
        if (hasNullArm(expanded[name]))
            throw new RotoriseError(
                `the key option names '${name}', and an arm of '${name}' is null. A key of the table exists on every item, because DynamoDB stores no item without it. Give each arm a key, or name '${name}' in an index`,
            )
    for (const [index, given] of Object.entries(indexes ?? {}))
        namesOf(`the index '${index}'`, given)

    const readItem = valueAt
    const readGiven = readItem

    checkComponents(expanded, sep)
    // the type ties `schema` to the caller's literal type. No type ties `expanded`, the record that runs.
    const buildKey = key()(
        expanded as never,
        sep,
        // each reader is declared below, and runs at the first key, after construction
        {
            component: (path, value, given) => storedText(path, value, given),
            alone: (path, value, given) => storedValue(path, value, given),
        },
    )

    /** The codec is probed once, so the reject and the choose cannot disagree about it. */
    const accepted: Accepted | undefined = (() => {
        if (codecSpec === undefined) return undefined
        if (isItemCodec(codecSpec) || isTagged(codecSpec)) {
            const reads = carriedReads(codecSpec)
            if (reads === undefined) {
                throw new RotoriseError(
                    'the codec passed here carries no reader of paths, and a key component is read by path. Build the codec with `item` or `tagged`, and pass that codec',
                )
            }
            return { codec: codecSpec, reads }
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
    const attributes = accepted?.codec

    /** The choice depends on the codec only, so it is made once, not per component. */
    const constantAt =
        attributes === undefined
            ? undefined
            : isTagged(attributes)
              ? (component: Path) =>
                    agreedConstant(attributes, decidedName(component))
              : (component: Path) => {
                    // the spec, not the codec, carries the decided constant.
                    // A component meets a decided attribute through its first name
                    const found = own(attributes.spec, decidedName(component))
                    return found && decidedBy(shown(component), fieldOf(found))
                }

    /** Read only from key components: a constant that no key mentions is no fact about a key. */
    const decided: Record<string, unknown> = {}

    /** A key whose discriminant chooses its components is walked again per update. */
    const keys = Object.keys(expanded).map((name) => {
        const spec = expanded[name]
        const { components, narrows } = componentsOf(spec, {}, valueAt)
        if (constantAt) {
            for (const component of components) {
                const value = constantAt(component)
                if (value !== undefined) decided[decidedName(component)] = value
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

    /**
     * The decided values are a parameter: a member of a slice reads the decided values with the tag
     * at the literal of the member.
     */
    type Decided = Readonly<Record<string, unknown>>

    /** A component meets a decided attribute through its first name. */
    const isDecided = (dec: Decided, component: Path): boolean =>
        Object.hasOwn(dec, decidedName(component))

    /** The one statement of the predicate. The step and the refusal message both read it. */
    const touchedBy = (dec: Decided, changed: Record<string, unknown>) => {
        const written = Object.keys(changed).map(pathOfName)
        return (component: Path) =>
            relatedToAny(component, written) && !isDecided(dec, component)
    }

    /** The walk repeats until no key adds an attribute. A decided component joins no block. */
    const blockOf = (
        dec: Decided,
        changed: Record<string, unknown>,
        given: Record<string, unknown>,
    ): Path[] => {
        const block = Object.keys(changed)
            .filter((name) => !Object.hasOwn(dec, name))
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
                        isDecided(dec, component) ||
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

    const refusal = (
        dec: Decided,
        changed: Record<string, unknown>,
        given: Record<string, unknown>,
        step: {
            key: string
            ofTable: boolean
            components: ReadonlySet<Path>
        },
    ): CodecError => {
        const block = blockOf(dec, changed, given)
        const touched = [...step.components].filter(touchedBy(dec, changed))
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
                key.fixed ?? componentsOf(key.spec, given, readGiven).components
            const held = [...components].filter((c) => relatedToAny(c, block))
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

    /** `NULL` gives no key, so the set drops it. */
    const storedAt = (slot: Field): Set<AttributeName> => {
        const walk = (t: Term): Set<AttributeName> => {
            if (t.kind === 'union')
                return new Set(t.options.flatMap((o) => [...walk(o)]))
            if (t.kind === 'held' || t.kind === 'refine' || t.kind === 'legacy')
                return walk(t.inner)
            const stored = member(t)
            return new Set(stored === undefined ? [] : [stored])
        }
        const found = walk(slot.def)
        found.delete('NULL')
        return found
    }

    const slotsAt = (field: string): Field[] => {
        if (attributes === undefined) return []
        if (!isTagged(attributes)) {
            const slot = own(attributes.spec, field)
            return slot === undefined ? [] : [fieldOf(slot)]
        }
        return Object.values(attributes.spec)
            .map((variant) => own(variant, field))
            .filter((slot) => slot !== undefined)
            .map(fieldOf)
    }

    const pathSlots = new Map<Path, Field>()
    const pathRefusal = (path: Path, error: CodecError): CodecError =>
        keyRefusal(
            `'${shown(path)}' is a component of a key, and the codec cannot address that path, so the key cannot print the stored text. ${error.message}`,
        )
    const pathAt = (path: Path): Field | CodecError | undefined => {
        // an entry without a codec states no slot
        if (accepted === undefined) return undefined
        if (pathSlots.has(path)) return pathSlots.get(path)
        const refused = (error: CodecError) => pathRefusal(path, error)
        const segments = path
        // the type of `at` reads the codec, so the casts pass the arguments as `never`
        const found = accepted.reads.atResult(
            accepted.codec as never,
            segments as never,
        )
        if (found instanceof CodecError) return refused(found)
        // an unaddressable path is a `never` term whose `encode` refuses every value.
        // The refusal moves to the schema.
        const address =
            found.def.kind === 'never' ? encodeAny(found, undefined) : undefined
        if (address instanceof CodecError) return refused(address)
        const slot = fieldOf(found)
        pathSlots.set(path, slot)
        return slot
    }

    /** A rest writes each attribute the fields lack, so a key reads it through the rest. */
    const fieldSlots = (
        field: string,
        item?: Record<string, unknown>,
    ): Field[] => {
        if (attributes === undefined) return []
        if (isTagged(attributes)) {
            // a tag under a caller's adapter selects by the stored literal, as `encode` reads it.
            // An item without a tag reads every variant.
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
                if (declared !== undefined) return [fieldOf(declared)]
                return variant.rest === undefined ? [] : [fieldOf(variant.rest)]
            })
        }
        const declared = slotsAt(field)
        if (declared.length > 0) return declared
        // the erased item codec types its rest as `undefined`, and the run time holds a codec there
        const rest = attributes.rest
        return rest === undefined ? [] : [fieldOf(rest)]
    }

    const componentSlots = (
        name: Path,
        item?: Record<string, unknown>,
    ): readonly Field[] => {
        // slots depend on the item only through a tagged codec, so the other slots are memoized
        const ofSchema =
            item === undefined ||
            attributes === undefined ||
            !isTagged(attributes)
        const held = ofSchema ? slotMemo.get(name) : undefined
        if (held !== undefined) return held
        const slots = slotsOf(name, item)
        if (ofSchema) slotMemo.set(name, slots)
        return slots
    }
    const slotMemo = new Map<Path, readonly Field[]>()
    const slotsOf = (
        name: Path,
        item?: Record<string, unknown>,
    ): readonly Field[] => {
        const [field, ...below] = name
        if (field !== undefined && below.length === 0)
            return fieldSlots(field, item)
        if (attributes === undefined) return []
        // construction refused each unaddressable path, so a path here has its slot
        const slot = pathSlots.get(name)
        if (slot === undefined)
            throw new Error(
                `the key layer holds no slot for the path '${shown(name)}': construction missed the path`,
            )
        return [slot]
    }

    /** The run time returns an error value for each item of such a key, so the refusal moves to construction. */
    const slotsAtConstruction = (name: Path): readonly Field[] => {
        const [field, ...below] = name
        if (field === undefined || below.length > 0) {
            const slot = pathAt(name)
            if (failed(slot)) throw new RotoriseError(slot.message)
        }
        const slots = componentSlots(name)
        if (attributes !== undefined && slots.length === 0)
            throw new RotoriseError(
                `'${shown(name)}' is a component of a key, and the codec declares no attribute of that name, so the key cannot print the stored text`,
            )
        return slots
    }

    /** Under a caller's adapter, the key holds the stored payload, not the value. */
    const storedValue = (
        path: Path,
        value: unknown,
        item: Record<string, unknown>,
    ): Result<unknown> => {
        if (attributes === undefined) return value
        const slots = componentSlots(path, item)
        if (slots.length === 0) return value
        const written = keyAttribute(slots, value)
        if (written instanceof CodecError) return codecRefuses(path, written)
        if (!slots.some((slot) => isCallerPin(storedPin(slot.def))))
            return value
        if (written === undefined) return value
        // the codec wrote `written`, so it carries one member and the read needs no parse
        if (typeof written.S === 'string') return written.S
        if (typeof written.N === 'string') return written.N
        if (written.B instanceof Uint8Array) return written.B
        return value
    }

    /** A key follows its attribute on every route that writes a row. */
    const storedText = (
        path: Path,
        value: unknown,
        item: Record<string, unknown>,
    ): Result<unknown> => {
        if (attributes === undefined) return value
        const slots = componentSlots(path, item)
        if (slots.length === 0) return value
        const written = keyAttribute(slots, value)
        if (written instanceof CodecError) return codecRefuses(path, written)
        if (written !== undefined) {
            if (typeof written.S === 'string') return written.S
            if (typeof written.N === 'string') return written.N
        }
        return keyRefusal(
            `'${shown(path)}' is a component of a key, and the codec writes no text or number for the value, so the key cannot print it.`,
        )
    }

    /**
     * No value exists at construction, so the test compares the terms. The discriminator is exempt: each variant states its own literal.
     */
    const oneCodec = (
        name: string,
        field: Path,
        slots: readonly Field[],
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
            otherSlots.some((other) => !sameTerm(firstSlot.def, other.def))
        ) {
            throw new RotoriseError(
                `'${name}' is built from '${shown(field)}', which two variants write with two codecs. A key attribute has one codec, so every variant writes the key one way.`,
            )
        }
    }

    /**
     * A `legacy` reads two stored forms as one value, so one key would split across two items.
     * A type twin costs more checker work than the attest baselines allow, so the refusal runs at construction only.
     */
    const noLegacy = (
        name: string,
        field: Path,
        slots: readonly Field[],
    ): void => {
        if (slots.some((slot) => widensRead(slot.def)))
            throw new RotoriseError(
                `'${name}' is built from '${shown(field)}', which reads a \`legacy\`. A key addresses one item, and a \`legacy\` reads two stored forms as one value, so one identity splits across two items. A lookup by the current form misses the item that holds the older form. Migrate the attribute first, or key on a field that does not change.`,
            )
    }

    /** An entry without a codec has no member here, so the run time reads the member of each value. */
    const memberOfKey = (
        name: string,
        spec: Expanded,
    ): AttributeName | undefined => {
        const found = new Map<AttributeName, string>()
        const arm = (value: Expanded): void => {
            if (isMatch(value)) {
                for (const next of Object.values(value.spec)) arm(next)
            } else if (Array.isArray(value)) {
                found.set('S', 'a list of components')
                // a component without a transform prints the text that the codec writes
                for (const { at: field, value: transform } of value) {
                    const slots = slotsAtConstruction(field)
                    noLegacy(name, field, slots)
                    if (typeof transform === 'function') continue
                    oneCodec(name, field, slots)
                    for (const slot of slots) {
                        const stored = storedAt(slot)
                        if (![...stored].every((m) => m === 'S' || m === 'N'))
                            throw new RotoriseError(
                                `'${name}' prints '${shown(field)}' as a component, and the codec writes it as ${[...stored].join(' and ')}. A component is text or a number: write the attribute as S or N.`,
                            )
                    }
                }
            } else if (isWhole(value)) {
                // a second slot of the field is another variant.
                const field = value.at
                const written = slotsAtConstruction(field)
                oneCodec(name, field, written)
                noLegacy(name, field, written)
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

    /** `toItem` writes the key over a field of the same name, so the codec may not write one. */
    for (const { name } of keys) {
        if (slotsAt(name).length > 0) {
            throw new RotoriseError(
                `'${name}' is a key of the schema and a field of the codec. The codec writes no key name, because the item holds each key name once. Rename the key or the field.`,
            )
        }
    }

    const keyMembers = new Map(
        keys.map((key) => [key.name, memberOfKey(key.name, key.spec)]),
    )

    /** With a codec, the codec writes the member of the key: a decimal that it writes as `N` is an `N` key. */
    const carried = (
        name: string,
        item: Record<string, unknown>,
        value: unknown,
        written?: AttributeMap,
        read: KeyNameReader = readItem,
    ): Result<Carrying<KeyMember>> => {
        const selected = select(expanded[name], item, read)
        // a list of components and a `null` arm read no attribute of the codec
        if (selected.kind !== 'attr') return asKey(name, value)
        const field = selected.name
        // a path of more than one name is no attribute, so `written` does not hold it
        const [top] = field
        let encoded: AttributeValue | CodecError | undefined =
            top === undefined || field.length > 1 ? undefined : written?.[top]
        if (encoded === undefined) {
            const slots = componentSlots(field, item)
            encoded = keyAttribute(slots, read(item, field))
        }
        if (encoded === undefined) return asKey(name, value)
        // the key builder refuses a value that the codec refuses, so no refusal reaches here
        if (encoded instanceof CodecError)
            throw new Error(
                `the key '${name}' holds a value that the codec refuses: the builder of the key missed the refusal`,
            )
        const stored = keyMembers.get(name)
        // the member is decided at construction, so a write at another member is no key
        if (stored !== undefined && memberOf(encoded) !== stored)
            return notAKey(name)
        return keyOfAttribute(name, encoded)
    }

    /** The codec admits one value for a decided attribute. The message names the constant, never the given value. */
    const overDecided = (
        dec: Decided,
        given: Record<string, unknown>,
    ): Result<Record<string, unknown>> => {
        for (const name of Object.keys(dec)) {
            if (
                Object.hasOwn(given, name) &&
                !sameConstant(given[name], dec[name])
            ) {
                return keyRefusal(
                    `'${name}' is decided by the codec as '${String(dec[name])}', and this change writes another value. The codec admits one value, so write '${String(dec[name])}' or leave '${name}' out.`,
                    'decided',
                )
            }
        }
        return { ...dec, ...given }
    }

    /** A tagged codec reads only the variant that the change names, when the change holds the discriminator. */
    const landedBy = (
        dec: Decided,
        changed: Record<string, unknown>,
    ):
        | readonly (readonly [string, readonly Segment[], Reached])[]
        | CodecError => {
        if (accepted === undefined) return []
        const { codec, reads } = accepted
        const root =
            isTagged(codec) &&
            (Object.hasOwn(changed, codec.discriminator) ||
                Object.hasOwn(dec, codec.discriminator))
                ? codec.variantOf({ ...dec, ...changed })
                : codec
        if (root instanceof CodecError) return root
        return landedAt(reads, root, changed)
    }

    const landedAt = (
        reads: PathReads,
        root: ItemCodecRuntime | TaggedRuntime,
        changed: Record<string, unknown>,
    ):
        | readonly (readonly [string, readonly Segment[], Reached])[]
        | CodecError => {
        const landed: (readonly [string, readonly Segment[], Reached])[] = []
        for (const name of Object.keys(changed)) {
            const read: readonly [Segment, ...Segment[]] = [name]
            // the erased TaggedRuntime states no `def`, so the cast passes the codec as `never`
            const reached = reads.reachAt(root as never, read, name)
            if (reached instanceof CodecError) return reached
            landed.push([name, read, reached])
        }
        return landed
    }

    /**
     * With no tag, each name reaches the variants together, so the names of two variants each pass.
     * The item holds one variant, so one variant must admit the whole change.
     */
    const heldByNoVariant = (
        dec: Decided,
        changed: Record<string, unknown>,
    ): CodecError | undefined => {
        if (accepted === undefined) return undefined
        const { codec, reads } = accepted
        if (
            !isTagged(codec) ||
            Object.hasOwn(changed, codec.discriminator) ||
            Object.hasOwn(dec, codec.discriminator)
        )
            return undefined
        const holds = codec.variants().some((variant) => {
            const landed = landedAt(reads, variant, changed)
            return (
                !(landed instanceof CodecError) &&
                valueRefusal(changed, landed) === undefined
            )
        })
        if (holds) return undefined
        return keyRefusal(
            `no variant of the codec admits every name and value of this change, so the change writes an item that no variant decodes. Write the names of one variant, or write '${codec.discriminator}'.`,
            'vacant',
        )
    }

    /**
     * A frontier of codecs refuses only where every codec refuses. A write of `undefined` is a removal, and holds no value to check.
     */
    const valueRefusal = (
        changed: Record<string, unknown>,
        landed: readonly (readonly [string, readonly Segment[], Reached])[],
    ): CodecError | undefined => {
        for (const [name, segments, reached] of landed) {
            const given = changed[name]
            if (given === undefined) continue
            const refusals = reached.frontier.map((codec) =>
                encodeAny(codec, given),
            )
            const [first] = refusals
            if (
                first instanceof CodecError &&
                refusals.every((one) => one instanceof CodecError)
            ) {
                // the refusal names the path of the change, as `toItem` names it
                return segments.reduceRight<CodecError>(
                    (error, segment) => error.under(segment),
                    first,
                )
            }
        }
        return undefined
    }

    /** A built key is carried at the member of the key, so the patch holds the attribute that `toItem` writes. */
    const updateKeys = (
        changed: Record<string, unknown>,
        dec: Decided = decided,
    ): Result<KeyUpdate<string>> => {
        const landed = landedBy(dec, changed)
        if (landed instanceof CodecError) return landed
        const unheld = heldByNoVariant(dec, changed)
        if (unheld !== undefined) return unheld
        // `setOwn`, so a key named `__proto__` is an own attribute of the result
        const set: Record<string, AttributeValue> = {}
        const remove: string[] = []
        const given = overDecided(dec, changed)
        if (failed(given)) return given
        const touched = touchedBy(dec, changed)

        for (const key of keys) {
            const components =
                key.fixed ?? componentsOf(key.spec, given, readGiven).components

            // A decided component is held, not touched, so it does not lack.
            let touches = false
            let lacks = false
            for (const component of components) {
                if (touched(component)) touches = true
                else if (!isDecided(dec, component)) lacks = true
            }
            if (!touches) continue

            if (key.ofTable || lacks) {
                return refusal(dec, changed, given, {
                    key: key.name,
                    ofTable: key.ofTable,
                    components,
                })
            }

            // the step keeps the kind of the refusal, from the builder or the carrier
            const stepRefusal = (error: CodecError) =>
                keyRefusal(
                    `'${key.name}' cannot be rebuilt from this change: ${error.message}`,
                    error.kind,
                )
            const built = buildKey(key.name, given)
            if (failed(built)) return stepRefusal(built)
            if (built === undefined) {
                // a key that builds no value leaves no entry, as a sparse key has no value
                remove.push(key.name)
                continue
            }
            const value = carried(key.name, given, built, undefined, readGiven)
            if (failed(value)) return stepRefusal(value)
            setOwn(set, key.name, value)
        }

        const wrong = valueRefusal(changed, landed)
        if (wrong !== undefined) return wrong
        return { set, remove }
    }

    const keyNames = keys.map((key) => key.name)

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
     * A leading part gives `beginsWith` with the boundary, so the prefix does not match a component that only starts with the last value.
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
     * The carrier is the one difference between the routes, so each route passes its own `carry`.
     * `Object.fromEntries` makes a key named `__proto__` an own attribute.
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

    /** A key that builds no value leaves no value in the row, even where the row holds `undefined` at the name. */
    const joinRow = <V>(
        row: Record<string, V>,
        part: Record<string, V>,
    ): Record<string, V> => ({ ...dropKeys(row), ...part })

    /** `toItem` writes the key over an attribute of a key name, and `fromItem` removes it, so the row may not hold one. */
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
                andThen(carried(name, item, value), heldKey),
            ),
            (part) => joinRow(item, part),
        )
        return entry
    }

    /** A call that the type refuses is a broken call, so it throws. Every other refusal is a value. */
    const keysOf = (
        first: readonly string[] | Record<string, unknown>,
        second?: Record<string, unknown>,
    ): Result<AttributeMap> => {
        const noItem = (): never => {
            throw new RotoriseError(
                'the call names keys and gives no item, so each component of a key has no attributes to be read from. The second argument is the item',
            )
        }
        // `Array.isArray` does not narrow `readonly string[]` in the false branch (TS2345), so the cast stays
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
        // a decided component is refused only when the caller passes another value
        const attributes = overDecided(decided, given)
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

    /** An undeclared index, or a missing `key` option, is a broken call, so it throws. */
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
        // a decided component is refused only when the caller passes another value
        const attributes = overDecided(decided, passed)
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

    /** A name the schema does not declare, or a bad depth, is a broken call, so it throws. */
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
        // one argument: the decided values of a member come only from `slice`
        keyUpdates: (changed: Record<string, unknown>) => updateKeys(changed),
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
        key: keyValue,
        unsafeKey: (
            name: string,
            attributes: Record<string, unknown>,
            config?: object,
        ) => orThrow(keyValue(name, attributes, config)),
        // `infer` is read through `typeof` only, so the runtime object keeps the proxy as a member
        infer: chainableNoOpProxy,
        path: () => pathBuilder(),
    }

    if (attributes === undefined)
        return {
            ...definition,
            toEntry: buildEntry,
            unsafeToEntry: (item: Record<string, unknown>) =>
                orThrow(buildEntry(item)),
            fromEntry: dropKeys,
        }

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
     * A closed codec refuses a key attribute it does not declare, so the read unsets each key. A decode
     * reads an `undefined` attribute as absent. A `delete` moves the copy to the slow dictionary form.
     */
    const fromItem = (item: AttributeMap) => {
        const read: Record<string, AttributeValue | undefined> = { ...item }
        for (const name in expanded)
            if (Object.hasOwn(read, name)) read[name] = undefined
        return attributes.decode(read)
    }

    /**
     * A slice is the sugar of `extract`: the table over `item(extract(codec, pattern))`. The item
     * holds one variant of the slice, and the update does not know which. A variant reads the
     * decided values with the tag at its literal. The update of the slice is the update that every
     * variant gives, and a refusal where two variants disagree.
     */
    const slice = (pattern: unknown) => {
        if (!isTagged(attributes))
            throw new RotoriseError(
                'a slice is a set of variants, so the codec of the slice is a tagged codec. This codec has no tag',
            )
        const tag = attributes.discriminator
        const literals = Object.keys(keptBy(attributes, pattern).spec)
        const [head, ...tail] = literals.map(
            (literal): Decided => ({ ...decided, [tag]: literal }),
        )
        // `item` refuses a slice that keeps no variant, so an empty slice is a broken invariant
        if (head === undefined)
            throw new RotoriseError('the slice keeps no variant of the codec')
        const sliceKeyUpdates = (
            changed: Record<string, unknown>,
        ): Result<KeyUpdate<string>> => {
            if (
                Object.hasOwn(changed, tag) &&
                !literals.some((literal) => sameConstant(changed[tag], literal))
            )
                return keyRefusal(
                    `'${tag}' is decided by the slice as one of ${literals.map((v) => `'${v}'`).join(', ')}, and this change writes another value.`,
                    'decided',
                )
            const first = updateKeys(changed, head)
            const differs = tail.findIndex(
                (dec) => !sameUpdate(first, updateKeys(changed, dec)),
            )
            if (differs === -1) return first
            return keyRefusal(
                `the variants '${literals[0]}' and '${literals[differs + 1]}' of the slice give different key updates for this change. The update of a slice is the update that every variant gives, so slice to the variants that agree.`,
                'slice',
            )
        }
        return {
            keyUpdates: sliceKeyUpdates,
            unsafeKeyUpdates: (changed: Record<string, unknown>) =>
                orThrow(sliceKeyUpdates(changed)),
            // one selection gives the variants of the update and the guard
            preconditions: preconditions(
                extract(at(attributes as never, [] as never), pattern as never),
            ),
        }
    }

    return {
        ...definition,
        slice,
        codec: attributes,
        encode: toItem,
        decode: fromItem,
        unsafeEncode: (item: Record<string, unknown>) => orThrow(toItem(item)),
        unsafeDecode: (item: AttributeMap) => orThrow(fromItem(item)),
    }
}

/**
 * The double call is required, because TypeScript cannot infer `Entity` and the schema in one call.
 */
export const tableEntry =
    <
        const Entity extends Record<string, unknown>,
        /**
         * The whole row, the attributes and the keys. A shape of the attributes alone misses a key that changes name.
         */
        Pinned = never,
        /**
         * Names the closed part of an entity with a string index signature. Without it, `keyof` collapses
         * the attribute names into `string`, and a key built from a missing attribute passes.
         */
        const KeyedBy extends Record<string, unknown> = Entity,
    >() =>
    <
        const Schema extends Record<string, FullKeySpec<KeyedBy>>,
        Separator extends string = '#',
        const Roles extends
            | KeyRoles<keyof Schema & string>
            | undefined = undefined,
        const Indexes extends
            | Readonly<Record<string, KeyRoles<keyof Schema & string>>>
            | undefined = undefined,
    >(
        schema: Schema & ValidateSchema<Schema, KeyedBy, undefined, undefined>,
        ...[options]: [Separator] extends ['']
            ? [ErrorMessage<'Separator must not be an empty string'>]
            : ManyCharacters<Separator> extends true
              ? [ErrorMessage<'Separator must be one character'>]
              : [
                    /**
                     * A bare `Separator` in a union with the options object infers `string`. The named slot keeps the default `'#'`.
                     */
                    options?: {
                        readonly separator?: Separator
                        /**
                         * The partition key and the sort key. `keyUpdates` refuses a change to either, because DynamoDB cannot update a key attribute.
                         */
                        readonly key?: Roles &
                            DistinctRoles<Roles> &
                            TotalRoles<Roles, ExpandCases<Schema>>
                        readonly indexes?: Indexes & DistinctIndexes<Indexes>
                    } & WritesRow<
                        Pinned,
                        Entity,
                        ExpandCases<Schema>,
                        undefined,
                        undefined,
                        Separator
                    >,
                ]
    ): TableEntryDefinition<
        Entity,
        ExpandCases<Schema>,
        Separator,
        Roles,
        Indexes
    > => {
        // a caller in plain JavaScript can pass a codec, which the type refuses
        if (
            typeof options === 'object' &&
            options !== null &&
            'codec' in options &&
            options.codec !== undefined
        ) {
            throw new RotoriseError(
                'an entry holds no codec: an entry is the entity with its keys, in host values. The codec of a whole row is `tableItem`',
            )
        }
        // the run time object states none of the type parameters, so the return casts to `never`
        return buildTable(schema, options) as never
    }

/**
 * A table item is the codec of a whole row: the entity to the item with its keys, and the item back to the entity.
 */
export type TableItemDefinition<
    in out Entity,
    in out Schema,
    in out Separator extends string,
    in out CodecSpec,
    in out CodecRest = undefined,
    in out Roles = undefined,
    in out Indexes = undefined,
> = {
    [K in keyof ItemBody<
        Entity,
        Schema,
        Separator,
        CodecSpec,
        CodecRest,
        Roles,
        Indexes
    >]: ItemBody<
        Entity,
        Schema,
        Separator,
        CodecSpec,
        CodecRest,
        Roles,
        Indexes
    >[K]
}

type ItemBody<
    Entity,
    Schema,
    Separator extends string,
    CodecSpec,
    CodecRest,
    Roles,
    Indexes,
> = KeyLayer<
    Entity,
    Schema,
    Separator,
    CodecSpec,
    CodecRest,
    Roles,
    Indexes
> & {
    /** The attribute codecs. A union entity takes a tagged codec. */
    codec: IsVariantSpec<CodecSpec> extends true
        ? TaggedCodec<Entity, CodecSpec>
        : ItemCodec<Entity, CodecSpec>
    /** Entity to a complete item, keys included. A refusal of the codec and a refusal of a key are both values. */
    encode: (
        entity: Entity,
    ) => Result<EncodedItem<Entity, Schema, CodecSpec, CodecRest, Separator>>
    /** The same, throwing. */
    unsafeEncode: (
        entity: Entity,
    ) => EncodedItem<Entity, Schema, CodecSpec, CodecRest, Separator>
    /** Item back to the entity. The keys are not decoded, because they are not the entity. */
    decode: (item: StoredItem) => Result<Entity>
    /** The same, throwing. */
    unsafeDecode: (item: StoredItem) => Entity
} & (IsVariantSpec<CodecSpec> extends true
        ? {
              /**
               * A set of variants: the item holds one variant of the set, and the update does not
               * know which. A refusal at construction names a literal that is no variant.
               */
              slice: SliceOf<Entity, Schema, Roles, CodecSpec>
          }
        : unknown)

/**
 * **A table item**: the codec of a whole row. `encode` writes the item with its keys, and `decode` reads
 * the entity back. The codec is required. An entry with no codec is {@link tableEntry}, the step for a
 * caller that turns an entry into an item with the SDK.
 *
 * The double call is required, because TypeScript cannot infer `Entity` and the schema in one call.
 */
export const tableItem =
    <
        const Entity extends Record<string, unknown>,
        /**
         * The whole row, the attributes and the keys. A shape of the attributes alone misses a key that changes name.
         */
        Pinned = never,
        /**
         * Names the closed part of an entity with a string index signature. Without it, `keyof` collapses
         * the attribute names into `string`, and a key built from a missing attribute passes.
         */
        const KeyedBy extends Record<string, unknown> = Entity,
    >() =>
    <
        const Schema extends Record<string, FullKeySpec<KeyedBy>>,
        const CodecSpec extends Record<string, unknown>,
        const CodecRest = undefined,
        Separator extends string = '#',
        const Roles extends
            | KeyRoles<keyof Schema & string>
            | undefined = undefined,
        const Indexes extends
            | Readonly<Record<string, KeyRoles<keyof Schema & string>>>
            | undefined = undefined,
    >(
        schema: Schema & ValidateSchema<Schema, KeyedBy, CodecSpec, CodecRest>,
        ...[options]: [Separator] extends ['']
            ? [ErrorMessage<'Separator must not be an empty string'>]
            : ManyCharacters<Separator> extends true
              ? [ErrorMessage<'Separator must be one character'>]
              : [
                    options: {
                        /**
                         * A record of attributes is no codec, so the item refuses it. On a union, the codec is a `union` with a discriminator.
                         */
                        readonly codec: IsUnion<Entity> extends true
                            ? TaggedOrRefused<Entity, CodecSpec>
                            :
                                  | (CodecSpec &
                                        BuiltCodecOnly<NoInfer<CodecSpec>>)
                                  | (FieldsCheck<Entity, CodecSpec> &
                                        NarrowerItemCodec<
                                            Entity,
                                            CodecSpec,
                                            CodecRest
                                        > &
                                        Closed)
                        readonly separator?: Separator
                        /**
                         * The partition key and the sort key. `keyUpdates` refuses a change to either, because DynamoDB cannot update a key attribute.
                         */
                        readonly key?: Roles &
                            DistinctRoles<Roles> &
                            TotalRoles<Roles, ExpandCases<Schema>>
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
    ): TableItemDefinition<
        Entity,
        ExpandCases<Schema>,
        Separator,
        CodecSpec,
        CodecRest,
        Roles,
        Indexes
    > => {
        // a caller in plain JavaScript can omit the codec, which the type requires
        const given: unknown = options
        if (
            typeof given !== 'string' &&
            (typeof given !== 'object' ||
                given === null ||
                !('codec' in given) ||
                given.codec === undefined)
        ) {
            throw new RotoriseError(
                'a table item needs a codec: pass a codec that `item` builds as the option `codec`. An entry with no codec is `tableEntry`',
            )
        }
        // the run time object states none of the type parameters, so the return casts to `never`
        return buildTable(schema, options) as never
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
 * A star re-export would publish `codecOfTerm`, `termOf` and `valueKinds`, which are not API.
 * A type missing here makes the emitter of a consumer refuse `export const Pet = object({ ... })`.
 */
export type {
    AnyCodec,
    AnyObjectCodec,
    AnySpread,
    ArrayOver,
    AttributeCodec,
    AttributeOf,
    BaseT,
    BinaryCodec,
    BooleanCodec,
    Closed,
    ConstantOf,
    DecimalCodec,
    Decoded,
    DecodeObject,
    DerivedUnion,
    ElementMark,
    Encoded,
    EncodedVariants,
    EntryOptionSpecs,
    EntrySpec,
    EveryButNumberT,
    Free,
    HeldT,
    IsUnion,
    ItemCodec,
    ListCodec,
    LiteralBase,
    LiteralValue,
    LitT,
    Marks,
    MissingCodec,
    Nestable,
    NumberCodec,
    ObjectCodec,
    ObjectOf,
    ObjectSlot,
    ObjectTermOf,
    OptionalCodec,
    OptionsMark,
    PathOf,
    PathTerminal,
    Precondition,
    Refinement,
    Result,
    Rng,
    ScopeTerms,
    Segment,
    SetSlot,
    Shape,
    SpecsOf,
    StringCodec,
    TaggedCodec,
    TermMark,
    UndefinableCodec,
    UnionCodec,
    UnionItemCodec,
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
    drop,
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
    partial,
    path,
    pathBuilder,
    pick,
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
