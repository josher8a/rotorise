import { caller, getBenchAssertionsAtPosition } from '@ark/attest'

/** attest checks the rise. This limit checks the fall. */
export const PIN_LIMIT = 0.1

export const fallen = (count: number, pin: number): boolean =>
    (pin - count) / pin > PIN_LIMIT

/**
 * attest passes each fall, so a block that measures no call stays green. The call of attest stays on
 * one line, directly above the call of `floor`, because `floor` reads the line above.
 */
export const floor = (pin: number): void => {
    const at = caller()
    const entry = getBenchAssertionsAtPosition({ ...at, line: at.line - 1 })[0]
    if (entry === undefined) {
        throw new Error('attest holds no count at the call of floor')
    }
    const count = entry[1].count
    if (fallen(count, pin)) {
        throw new Error(
            `The block measures ${count} instantiations, more than ${PIN_LIMIT * 100} percent under the pin of ${pin}. The block may measure no call. Refresh the pin where the cost fell.`,
        )
    }
}
