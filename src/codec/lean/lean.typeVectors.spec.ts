/**
 * **A clause that holds a recursive `ref` is a refusal, not a stack overflow.**
 *
 * A clause is read as a pattern and holds no scope, so the printer of a clause prints the target of
 * a `ref`. At a `ref` that closes a cycle the target reaches the `ref` again, and the print never
 * ends. The printer refuses at the binder. The pool builds no clause with a binder, so only a
 * direct call reaches the refusal.
 */
import { expect, it } from 'vitest'
import { array, object, optional, ref, scope, string } from '../codec'
import { printerOf, shared, TypeUnemittable } from '../typeVectors'

const { Tree } = scope({
    Tree: object({ kids: array(ref('Tree')), name: optional(string) }),
})
const printer = printerOf(shared([object({ t: Tree }).def]), 'x', 'at')

it('the type-vector printer refuses a clause that holds a recursive ref, and gives the refusal', () => {
    for (const clause of [Tree, object({ a: Tree })]) {
        const run = () => printer.clause(clause)
        expect(run).toThrow(TypeUnemittable)
        expect(run).toThrow(
            'cannot emit TypeScript for at: a binder in a clause',
        )
    }
})
