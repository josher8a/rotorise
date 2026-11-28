/**
 * The helper that the two halves of the meet read: the definition of a codec.
 */
import type { AnyCodec } from '../../codec'

/** The definition of a codec, read through `AnyCodec` because a meet at `never` has the type `never`. */
export const defOf = (codec: AnyCodec) => codec.def
