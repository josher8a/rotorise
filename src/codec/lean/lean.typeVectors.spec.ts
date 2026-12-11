/**
 * **A clause that holds a recursive `ref` is a refusal, not a stack overflow.**
 *
 * A clause is read as a pattern and holds no scope, so the printer of a clause prints the target of
 * a `ref`. At a `ref` that closes a cycle the target reaches the `ref` again, and the print never
 * ends. The printer refuses at the binder. The pool builds no clause with a binder, so only a
 * direct call reaches the refusal.
 */
import { expect, it } from 'vitest'
import type { AnyCodec } from '../codec'
import {
    array,
    discriminatedUnion,
    number,
    object,
    optional,
    ref,
    scope,
    string,
} from '../codec'
import {
    printerOf,
    shared,
    TypeUnemittable,
    typeVectorFiles,
} from './typeVectors'

/** The emitter takes the erased codec; the constructors return precise ones. */
const erase = (codec: unknown): AnyCodec => codec as AnyCodec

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

// A clause that keeps no option gives the bottom, a codec that admits no value: the type accepts the
// call, and the host vector reads the bottom as no codec. The row expects the type to accept
it('a path row of a clause that keeps no option expects the type to accept the call', () => {
    const codec = erase(
        discriminatedUnion('k', [
            object({ k: string('A'), x: string }),
            object({ k: string('B'), x: number }),
        ]),
    )
    const files = typeVectorFiles({
        slices: [],
        paths: [
            {
                name: 'x',
                codec,
                paths: [[{ narrow: object({ k: string('Z') }) }]],
            },
        ],
        meets: [],
        foreign: [],
        clauses: [],
    })
    const text = files.map(([, body]) => body).join('\n')
    expect(text).toMatch(/path\|accept\|[^|]*\|at\(narrow\(/)
    expect(text).not.toMatch(/path\|refuse\|[^|]*\|at\(narrow\(/)
})
