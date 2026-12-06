import type { AnyCodec } from '../../build'
import { termOf } from '../../denote'
import { codecOfMeet, meetOfTwo } from '../../meet'
import { andThen, orThrow } from '../../result'
import { asOrdered, walkAt } from '../../separation'

/**
 * **The meet that reads the option as written and the pattern open.** The option `o` lies below the
 * pattern `p` (`fits`) exactly where this meet is `o`, up to a refinement and an older
 * reading, whose functions the host cannot read, and `o` overlaps `p` exactly where this meet holds
 * a value. A pattern has no decode of its own, so the walk reads the `value` order.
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
