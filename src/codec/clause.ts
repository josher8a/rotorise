import { termOf } from './denote'
import { setOwn } from './result'
import type { Field, Term, TermNode } from './term'
import { mapChildren, openBlock, reaches, throughRefs, withDef } from './term'

export type Clause = TermNode<'object'>

/** A pattern names only the keys that it constrains. The opening makes each undeclared key `opaque`, at every object. */
// The default row reads the wire side, and the row of `held` decides on the caller side.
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
                    rest: rest === undefined ? openBlock : opened(rest),
                },
            }
        }
        case 'set':
            return t
        // An undeclared name goes from the row to the value as it is, so the two sides open together.
        // The name needs a map on the row, so the caller side stays closed over a row with no object.
        case 'held':
            return {
                ...t,
                inner: opened(t.inner),
                outer: reaches(t.inner, ['object']) ? opened(t.outer) : t.outer,
            }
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
