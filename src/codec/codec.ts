export type { MissingCodec } from './adapters'
export { held, legacy } from './adapters'
/**
 * Files that this file re-exports declare these types. This file names them for the entries.
 */
export type {
    AnyCodec,
    AnySpread,
    AttributeCodec,
    AttributeOf,
    Attributes,
    Closed,
    Decoded,
    Encoded,
    EncodedPatch,
    EncodedVariants,
    Free,
    Marks,
    Nestable,
    ObjectOf,
    ObjectSlot,
    SetOf,
    Writes,
} from './build'
export { encodeAny } from './build'
export { codecOfTerm } from './capabilities'
export { termOf, valueKinds } from './denote'
export type {
    AnyObjectCodec,
    DerivedUnion,
    IsUnion,
    ObjectEntry,
    SpecsOf,
    VariantOf,
} from './derivedItem'
export type { PathTerminal, Segment } from './frontier'
export { meet } from './meet'
export { object, optional, partial, pick, undefinable } from './objects'
export { opaque } from './opaque'
export type { DecodeObject } from './pathModel'
export type {
    BinaryCodec,
    BooleanCodec,
    ConstantOf,
    DecimalCodec,
    EveryButNumberT,
    FloatT,
    NumberCodec,
    SetBase,
    StringCodec,
} from './prisms'
export {
    binary,
    boolean,
    decimal,
    fill,
    never,
    nullValue,
    number,
    refine,
    string,
} from './prisms'
export type {
    ArrayOver,
    ListCodec,
    ListOf,
    ListWrites,
    SetOver,
    SpreadCodec,
    SpreadOnce,
} from './products'
export { array, list, set, spread } from './products'
// a caller reads each direction as a `Result`
export {
    andThen,
    CodecError,
    every,
    everyEntry,
    failed,
    orThrow,
    type Result,
} from './result'
export type {
    AllObjects,
    EntryOptionSpecs,
    EntrySpec,
    ItemCodec,
    ItemSpec,
    ObjectCodec,
    OptionalCodec,
    UndefinableCodec,
    UnionCodec,
    UnionItemCodec,
    WrittenBy,
} from './scope'
export { ref, scope } from './scope'
export type { Precondition } from './scoped'
export type { LocatedCodec, PathOf } from './scopePath'
export { at, narrow, path, pathBuilder, preconditions } from './scopePath'
export { exclude, extract } from './scopeSlice'
export type { TaggedCodec } from './sums'
export { discriminatedUnion, item, nullable, union } from './sums'
export type {
    BaseT,
    ElementMark,
    HeldT,
    LiteralBase,
    LiteralValue,
    LitT,
    ObjectTermOf,
    OptionsMark,
    Refinement,
    Rng,
    ScopeTerms,
    TermMark,
} from './term'
export type { SetSlot, Shape } from './value'
