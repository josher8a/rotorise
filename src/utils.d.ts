export type ValueOf<
    ObjectType,
    ValueType = keyof ObjectType,
> = ValueType extends keyof ObjectType ? ObjectType[ValueType] : never

/**
 * Force an operation like `{ a: 0 } & { b: 1 }` to be computed so that it displays `{ a: 0; b: 1 }`.
 * This version is distributive, meaning it will preserve union types while flattening each member.
 */
export type show<T> = T extends unknown
    ? { [K in keyof T]: T[K] } & unknown
    : never

/**
 * The pick distributes over `T` only. `K` is one name at the one caller. Where the checker computes the
 * constraint of a generic spec, `K` holds the union of the names, and a distribution over `K` builds one
 * record for each name of each variant.
 */
export type DistributivePick<T, K> = T extends unknown
    ? [K] extends [keyof T]
        ? Pick<T, K>
        : never
    : never

export type DistributiveOmit<T, K extends keyof T> = T extends unknown
    ? Omit<T, K>
    : never

export type SliceFromStart<
    T,
    End extends number,
    Acc extends unknown[] = [],
> = End extends 0
    ? []
    : End extends 1
      ? T extends [infer Head, ...unknown[]]
          ? [Head]
          : []
      : T extends unknown[]
        ? Acc['length'] extends End
            ? Acc
            : T extends [infer Head, ...infer Tail]
              ? SliceFromStart<Tail, End, [...Acc, Head]>
              : Acc
        : never

export type MergeIntersectionObject<T, Keys extends keyof T = keyof T> = {
    [K in Keys]: T[K]
}

export type NonEmptyArray<T> = [T, ...T[]]

export type Replace<T, U, V> = T extends U ? V : T

/**
 * Represents a type-level error message. Used to provide helpful feedback in the IDE.
 *
 * The message sits in a tuple. A property that holds a unit type makes two different messages at one
 * slot meet to `never`, and the head of the error then names no reason. A property that holds a tuple
 * keeps the intersection, so the head names each message.
 */
export declare const errorMessage: unique symbol
export type ErrorMessage<T extends string> = {
    readonly [errorMessage]: [T]
}
