import type { AttributeValue } from './attribute'
import type { AttributeCodec, Decoded } from './codec'

type Primitive = string | number | boolean | bigint | symbol | null | undefined
type Mark<T, K extends keyof T> = Record<never, never> extends Pick<T, K>
    ? '?'
    : ''
type IsTuple<T extends readonly unknown[]> = number extends T['length']
    ? false
    : true

type Leaf =
    | Primitive
    | ((...a: never[]) => unknown)
    | ReadonlySet<unknown>
    | ReadonlyMap<unknown, unknown>

type Labels<T> = T extends Leaf
    ? never
    : T extends readonly unknown[]
      ? IsTuple<T> extends true
          ? `[${keyof T & `${number}`}]` | `#${T['length']}`
          : '[]'
      : {
            [K in keyof T & (string | number)]-?: string extends K
                ? '.[string]'
                : `.${K}${Mark<T, K>}`
        }[keyof T & (string | number)]

type Edges<T> = T extends Leaf
    ? never
    : T extends readonly unknown[]
      ? IsTuple<T> extends true
          ? { [I in keyof T & `${number}` as `[${I}]`]: T[I] }
          : { '[]': T[number] }
      : {
            [K in keyof T & (string | number) as string extends K
                ? '.[string]'
                : `.${K}`]-?: string extends K ? T[K] : NonNullable<T[K]>
        }

type EdgeNames<E> = E extends unknown ? keyof E & string : never
type Below<E, N> = E extends unknown
    ? N extends keyof E
        ? E[N]
        : never
    : never

type Identical<X, Y> = (<G>() => G extends X ? 1 : 2) extends <
    G,
>() => G extends Y ? 1 : 2
    ? true
    : false
type Entered<Seen, A, T> = Seen extends readonly [
    infer S,
    ...infer Rest extends readonly unknown[],
]
    ? Identical<S, [A, T]> extends true
        ? true
        : Entered<Rest, A, T>
    : false

/*
 * The walk visits the decoded type and the model side by side. A regular recursive type gives a
 * finite set of pairs, so the walk ends with no depth limit. A pair on `Seen` adds no path, because
 * the walk is a greatest fixed point. `+` marks a path of the codec only, and `-` a path of the model only.
 */
type Differ<A, T, P extends string, Seen extends readonly unknown[]> = Entered<
    Seen,
    A,
    T
> extends true
    ? never
    : [Labels<A>, Labels<T>, Edges<A>, Edges<T>] extends [
            infer LA extends string,
            infer LT extends string,
            infer EA,
            infer ET,
        ]
      ?
            | `+${P}${Exclude<LA, LT>}`
            | `-${P}${Exclude<LT, LA>}`
            | {
                  [N in EdgeNames<EA> & EdgeNames<ET>]: Differ<
                      Below<EA, N>,
                      Below<ET, N>,
                      `${P}${N}`,
                      [[A, T], ...Seen]
                  >
              }[EdgeNames<EA> & EdgeNames<ET>]
      : never

type PinCheck<A, T> = Differ<A, T, '', []> extends infer D
    ? [D] extends [never]
        ? unknown
        : {
              readonly '[pin] key paths that differ': {
                  readonly codecOnly: D extends `+${infer Path}` ? Path : never
                  readonly modelOnly: D extends `-${infer Path}` ? Path : never
              }
          }
    : never

/**
 * Pins a codec to a model: the decoded type and `T` are assignable both ways, and have the same key paths.
 * The outer call fixes `T`. The inner call infers the codec `C`.
 *
 * `satisfies AttributeCodec<T>` checks mutual assignability only, and cannot see an optional key.
 * So the pin also compares the key paths, each with its optional mark, at each depth and in each union member.
 *
 * The TypeScript equality idiom compares the spelling of a type, not its meaning. So the pin uses it
 * only to find a pair that the walk entered before, where a pair that the idiom misses only delays the stop.
 *
 * Assignability ignores a `readonly` property modifier, but not a readonly array.
 */
export const pin =
    <T, A extends AttributeValue = AttributeValue>() =>
    <C extends AttributeCodec<T, A>>(codec: C & PinCheck<Decoded<C>, T>): C =>
        codec
