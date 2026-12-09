import { isDeepStrictEqual } from 'node:util'
import { afterEach } from 'vitest'
import type { Shadow } from '../compile'
import { setShadow } from '../compile'
import { failed } from '../result'

/**
 * Each read and each write of an item runs the compiled code and `denote`, and answers `denote`. So
 * each test of a read or a write also tests the law of the compiled code. The hook fails the test
 * after the test, so a test that expects a throw cannot hide a disagreement.
 */
const disagreements: string[] = []
export const compareReads: Shadow = (compiled, read) => {
    if (compiled === undefined) return
    const answer = compiled.value
    if (failed(answer)) {
        if (
            !failed(read) ||
            answer.message !== read.message ||
            !isDeepStrictEqual(answer.path, read.path) ||
            answer.constructor !== read.constructor
        )
            disagreements.push(
                `the compiled code refuses with ${answer.message}, and denote answers another result`,
            )
    } else if (failed(read))
        disagreements.push(
            `the compiled code answers a value, and denote refuses: ${read.message}`,
        )
    else if (!isDeepStrictEqual(answer, read))
        disagreements.push('the compiled code and denote answer two values')
}
setShadow(compareReads)
afterEach(() => {
    const found = disagreements.splice(0)
    if (found.length > 0) throw new Error(found.join('\n'))
})
