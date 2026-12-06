import type { AnyCodec } from '../../build'
import { termOf } from '../../denote'
import { codecOfMeet, meetOfTwo } from '../../meet'
import { andThen, orThrow } from '../../result'
import { asOrdered, walkAt } from '../../separation'

/**
 * The option `o` fits the pattern `p` exactly where the meet of the option and the pattern is `o`,
 * up to a refinement or an older reading, whose functions the host cannot read. `o` overlaps `p`
 * exactly where this meet holds a value.
 * A pattern has no decode, so the walk reads the `value` order.
 */
export const meetOrdered = (option: AnyCodec, pattern: AnyCodec): AnyCodec =>
    orThrow(
        andThen(
            meetOfTwo(
                termOf(option),
                termOf(pattern),
                walkAt(asOrdered, 'value'),
            ),
            (met) => codecOfMeet([option, pattern], met),
        ),
    )
