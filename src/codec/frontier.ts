import type { AttributeName, AttributeValue } from './attribute'
import type { AnyCodec, Decoded } from './build'
import { codec } from './build'
import type { Clause } from './clause'
import type {
    DecodeFrame,
    EncodedFrame,
    FirstFrame,
    KindOfFrames,
} from './pathModel'
import type { CodecError } from './result'
import type { MarkedField, Term } from './term'
import { nodeOf, sameTerm } from './term'

/**
 * The map gives each entry of the flat scope its number. It holds every entry, not only the entry on
 * the stack of the walk. An entry read before its cycle closes is a reference in the print. A read of
 * the stack alone gives a member there instead.
 */
export type Cycles = ReadonlyMap<Term, number>

export const including = (
    frontier: readonly AnyCodec[],
    codec: AnyCodec,
): readonly AnyCodec[] =>
    frontier.some((one) => sameTerm(one.def, codec.def))
        ? frontier
        : [...frontier, codec]

/**
 * A codec that admits no value at a path. Its term is `never`. A declared `never` and the codec
 * `absent` share one term, so the test reads the term, not the identity of `absent`. An identity test made the
 * verdict depend on the order of the options.
 *
 * The test reads through each `ref`. A `ref` whose target is `never` admits no value.
 */
export const admitsNothing = (codec: AnyCodec): boolean =>
    nodeOf(codec.def).kind === 'never'

/**
 * The codec at a path whose walk refused. Both halves return the refusal, so no value is written and
 * no attribute is read.
 */
export const refusedAt = (refusal: CodecError): AnyCodec => {
    const refused = () => refusal
    return codec<never, AttributeValue>({
        def: { kind: 'never' },
        encode: refused,
        decode: refused,
    })
}

/**
 * The frontier of a path, where the path type knows the codecs: one record per member. `unknown`
 * absorbs every union, so one unknown member makes the frontier unknown. A list, an adapter and a
 * `ref` carry no child codec in their types, so the frontier below one is unknown.
 */
export type Member = Spoken & {
    readonly t: unknown
}

export type Spoken = {
    readonly spec: unknown
    readonly rest: unknown
}

export type ItemFrontier<T, Spec, Rest> = {
    readonly spec: Spec
    readonly rest: Rest
    readonly t: T
}

/**
 * Every key of every member, not only the shared keys. A path to a key that one member lacks is
 * well formed, because a write to that path asks whether the member holds the key.
 */
export type UnionKeys<T> = T extends unknown ? keyof T : never

export type ValueAt<T, K extends PropertyKey> = T extends unknown
    ? K extends keyof T
        ? T[K]
        : never
    : never

/** The keys that a write must supply. A key that admits undefined may be omitted. */
export type WrittenMembers<A> = A extends unknown
    ? {
          [K in keyof A]-?: undefined extends A[K] ? never : K
      }[keyof A]
    : never

/** The text of a literal type. A widened primitive has no text, so the result is never. */
export type StoredText<D> = D extends string | number | boolean
    ? string extends D
        ? never
        : number extends D
          ? never
          : boolean extends D
            ? never
            : `${D}`
    : never

/**
 * A member is dropped when a clause key separates it. A clause key that admits the absent row
 * (`optional`, `undefinable`) meets each member that may lack the key, so it separates a member only
 * where the member holds the key on every value and the two types share no value.
 */
export type Narrowed<T, C> = T extends unknown
    ? true extends SeparatedAt<T, C>[keyof C]
        ? never
        : T
    : never

type SeparatedAt<T, C> = {
    [K in keyof C]: C[K] extends MarkedField<
        'optional' | 'undefinable',
        infer Inner
    >
        ? K extends keyof T
            ? Record<never, never> extends Pick<T, K>
                ? false
                : undefined extends T[K]
                  ? false
                  : [T[K] & Decoded<Inner>] extends [never]
                    ? true
                    : false
            : false
        : K extends keyof T
          ? [T[K] & Decoded<C[K]>] extends [never]
              ? true
              : false
          : true
}

declare const pathValue: unique symbol

/**
 * The optional phantom lets `ItemCodec.at` infer the type of a path from the return of a selector. It
 * costs nothing at runtime.
 */
export type PathTerminal<T> = {
    toString(): string
    readonly [pathValue]?: T
}

/** `'resolved'` means that the frames of the place agree on one codec. */
export type TermPathValue<Fs> = KindOfFrames<Fs> extends 'resolved'
    ? DecodeFrame<FirstFrame<Fs>>
    : never
export type TermPathEncoded<Fs> = KindOfFrames<Fs> extends 'resolved'
    ? EncodedFrame<FirstFrame<Fs>>
    : never
export type ElementOf<T> = T extends readonly unknown[] ? T[number] : never
export type DecodeFrames<Fs> = Fs extends unknown[]
    ? { [I in keyof Fs]: DecodeFrame<Fs[I]> }[number]
    : never

/**
 * A string is an attribute name, even one in digits. A number is a list position.
 */
export type Segment = string | number

export type Refused = 'refused'

/**
 * A path built in a loop has wide segments. The type does not check those segments.
 */
export type Wide = 'wide'

export type Reached = {
    readonly frontier: readonly AnyCodec[]
    readonly cycles: Cycles
}

export const asIndex = /^\d+$/

/**
 * A selection keeps the parts of each codec of the frontier that `extract`, `exclude` or `drop`
 * keeps. `scopeSlice.ts` builds `slice`, because the slice rule lives there.
 */
export type Selection = {
    readonly kind: 'slice'
    readonly name: 'extract' | 'exclude' | 'drop'
    /** The opened term of the pattern, which the guard of the selection reads. */
    readonly pattern: Term
    readonly slice: (codec: AnyCodec) => AnyCodec
}

/**
 * A restriction meets each codec of the frontier with the other factors of a `meet`. `meet.ts` builds
 * `meet`, because the meet rule lives there.
 */
export type Restriction = {
    readonly kind: 'meet'
    /** The terms of the other factors, which the guard reads at the place. */
    readonly factors: readonly Term[]
    readonly meet: (codec: AnyCodec) => AnyCodec | CodecError
}

/**
 * A clause, a selection and a restriction add no segment, and narrow the frontier that the walk
 * carries. A clause is the opened term of a pattern of `narrow`, of any kind.
 */
export type Step = string | number | Term | Selection | Restriction

/** The value at the place lies in each factor: the guard of a restriction. */
export type Within = {
    readonly kind: 'within'
    readonly factors: readonly Term[]
}

/**
 * A formula of the guard over the clauses and the restrictions at the place: the Boolean algebra
 * that a condition expression evaluates. `and` of nothing holds on each item, and `or` of nothing
 * holds on no item.
 */
export type Formula =
    | Clause
    | Within
    | { readonly kind: 'and'; readonly of: readonly Formula[] }
    | { readonly kind: 'or'; readonly of: readonly Formula[] }
    | { readonly kind: 'not'; readonly of: Formula }
    | { readonly kind: 'at'; readonly name: string; readonly of: Formula }
    | { readonly kind: 'type'; readonly type: AttributeName }

/**
 * A step of the guard: a selection becomes the formula that states the items of its kept options, and
 * a restriction states its factors at the place.
 */
export type GuardStep = string | number | Formula

export const segmentsIn = (
    steps: readonly Step[],
): readonly (string | number)[] =>
    steps.flatMap((step) => (typeof step === 'object' ? [] : [step]))

/** A shared Proxy target. Every `get` is trapped, so the target serves only as an identity. */
export const nothing = {}
