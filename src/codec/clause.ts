import { termOf } from './denote'
import { setOwn } from './result'
import type { Field, Term, TermNode } from './term'
import { mapChildren, throughRefs, withDef } from './term'

export type Clause = TermNode<'object'>

/** A pattern names only the keys that it constrains. The opening makes each undeclared key `opaque`, at every object. */
// 'wire' skips the outer view of a term, so the opening reads the wire side only.
export const opened = throughRefs((t, opened): Term => {
    switch (t.kind) {
        case 'object': {
            const fields: Record<string, Field> = {}
            for (const [name, field] of Object.entries(t.body.fields))
                setOwn(fields, name, withDef(field, opened(field.def)))
            const { rest } = t.body
            return {
                kind: 'object',
                body: {
                    fields,
                    rest: rest === undefined ? { kind: 'opaq' } : opened(rest),
                },
            }
        }
        case 'set':
        case 'refine':
            return t
        default:
            return mapChildren(t, opened, 'wire')
    }
})

/**
 * `narrowResult` calls this once and stores the term in the path, so the term is built once per
 * pattern. A pattern is any codec, as a pattern of `extract` is.
 */
export const clauseOf = (pattern: { readonly def: Term }): Term =>
    opened(termOf(pattern))
