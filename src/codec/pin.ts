import type { AttributeValue } from './attribute'
import type { AttributeCodec, Decoded } from './codec'

type Primitive = string | number | boolean | bigint | symbol | null | undefined
type Mark<T, K extends keyof T> = Record<never, never> extends Pick<T, K>
    ? '?'
    : ''
type IsTuple<T extends readonly unknown[]> = number extends T['length']
    ? false
    : true

// Bounds the recursion of a recursive type at 12 levels.
type KeyPaths<
    T,
    P extends string = '',
    D extends unknown[] = [],
> = D['length'] extends 12
    ? never
    : T extends
            | Primitive
            | ((...a: never[]) => unknown)
            | ReadonlySet<unknown>
            | ReadonlyMap<unknown, unknown>
      ? never
      : T extends readonly unknown[]
        ? IsTuple<T> extends true
            ?
                  | {
                        [I in keyof T & `${number}`]:
                            | `${P}[${I}]`
                            | KeyPaths<T[I], `${P}[${I}]`, [...D, 0]>
                    }[keyof T & `${number}`]
                  | `${P}#${T['length']}`
            : `${P}[]` | KeyPaths<T[number], `${P}[]`, [...D, 0]>
        : {
              [K in keyof T & (string | number)]-?: string extends K
                  ? `${P}.[string]` | KeyPaths<T[K], `${P}.[string]`, [...D, 0]>
                  :
                        | `${P}.${K}${Mark<T, K>}`
                        | KeyPaths<NonNullable<T[K]>, `${P}.${K}`, [...D, 0]>
          }[keyof T & (string | number)]

type PinCheck<A, T> = [
    Exclude<KeyPaths<A>, KeyPaths<T>>,
    Exclude<KeyPaths<T>, KeyPaths<A>>,
] extends [infer Plus extends string, infer Minus extends string]
    ? [Plus | Minus] extends [never]
        ? unknown
        : {
              readonly '[pin] key paths that differ': {
                  readonly codecOnly: Plus
                  readonly modelOnly: Minus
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
 * The TypeScript equality idiom compares the spelling of a type, not its meaning, so the pin does not use it.
 *
 * Assignability ignores a `readonly` property modifier, but not a readonly array.
 */
export const pin =
    <T, A extends AttributeValue = AttributeValue>() =>
    <C extends AttributeCodec<T, A>>(codec: C & PinCheck<Decoded<C>, T>): C =>
        codec
