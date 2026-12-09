import { isDeepStrictEqual } from 'node:util'
import { afterEach } from 'vitest'
import type { Shadow } from '../compile'
import { setShadow } from '../compile'
import { failed } from '../result'

/**
 * Each read of an item runs the compiled read and the read of `denote`, and answers the read of
 * `denote`. So each test of a read also tests the law of the compiled read. The hook fails the test
 * after the test, so a test that expects a throw cannot hide a disagreement.
 */
const disagreements: string[] = []
export const compareReads: Shadow = (compiled, read) => {
    if (compiled === undefined) return
    if (failed(read))
        disagreements.push(
            `the compiled read answers a value, and the read of denote refuses: ${read.message}`,
        )
    else if (!isDeepStrictEqual(compiled.value, read))
        disagreements.push(
            'the compiled read and the read of denote answer two values',
        )
}
setShadow(compareReads)
afterEach(() => {
    const found = disagreements.splice(0)
    if (found.length > 0) throw new Error(found.join('\n'))
})
