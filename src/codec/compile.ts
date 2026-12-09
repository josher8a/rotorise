import type { AttributeValue } from './attribute'
import { DynamoNumber } from './attribute'
import type { ItemPair } from './denote'
import { pairOf } from './denote'
import type { Result } from './result'
import { CodecError, failed } from './result'
import type { Body, Field, Term } from './term'
import { asRecord } from './value'

/** The answer of a compiled check that failed. The item then goes to the read of `denote`. */
const FAIL: unique symbol = Symbol('a compiled check failed')

type Item = Readonly<Record<string, AttributeValue>>
type CompiledRead = (item: Item) => Record<string, unknown> | typeof FAIL

/** The comparison that a test installs: each read runs both reads, and the test compares them. */
export type Shadow = (
    compiled: { readonly value: unknown } | undefined,
    read: Result<unknown>,
) => void
let shadow: Shadow | undefined
export const setShadow = (next: Shadow | undefined): void => {
    shadow = next
}

/** DynamoDB stores at most 32 levels of list and map. A deeper node keeps the read of `denote`. */
const MAX_DEPTH = 32

const isRecord = (value: unknown): boolean => asRecord(value) !== undefined

/** The stored form is the normal spelling, so a stored numeral normalises to itself. */
const storedNumber = (text: string): DynamoNumber | typeof FAIL => {
    const read = DynamoNumber.from(text)
    return failed(read) || read.digits !== text ? FAIL : read
}

/**
 * A body keeps the read of `denote` where a node runs caller code, because the second read would run
 * that code again, and where a node is a `ref`, because the walk follows no reference. A `held` node
 * runs caller code where the caller gave the adapter, and where `native` reads with the caller's reader.
 */
const keepsDenote = (t: Term, seen: Set<Term> = new Set()): boolean => {
    if (seen.has(t)) return false
    seen.add(t)
    switch (t.kind) {
        case 'prim':
        case 'opaq':
        case 'never':
            return false
        case 'held':
            return (
                t.adapt !== undefined ||
                t.via === 'native' ||
                keepsDenote(t.inner, seen)
            )
        case 'refine':
        case 'legacy':
        case 'ref':
            return true
        case 'set':
            return keepsDenote(t.elem, seen)
        case 'list':
            return [...t.pre, ...(t.spread ? [t.spread] : []), ...t.suf].some(
                (one) => keepsDenote(one, seen),
            )
        case 'union':
            return t.options.some((one) => keepsDenote(one, seen))
        case 'object':
            return (
                (t.body.rest !== undefined && keepsDenote(t.body.rest, seen)) ||
                Object.values(t.body.fields).some((field) =>
                    keepsDenote(field.def, seen),
                )
            )
    }
}

/** A body with an open rest, a `fill` field, or a field named `__proto__` keeps the read of `denote`. */
const writtenBody = (body: Body): boolean =>
    body.rest === undefined &&
    Object.entries(body.fields).every(
        ([name, field]: [string, Field]) =>
            name !== '__proto__' && field.mark !== 'fill',
    )

const emit = (body: Body): CompiledRead => {
    const values: unknown[] = []
    const names: string[] = []
    const constant = (value: unknown): string => {
        values.push(value)
        names.push(`k${values.length - 1}`)
        return `k${values.length - 1}`
    }
    let next = 0
    const fresh = (prefix: string): string => `${prefix}${next++}`

    /** Pushes the statements that read `source` into the returned variable, or return `FAIL`. */
    const node = (
        t: Term,
        source: string,
        depth: number,
        out: string[],
    ): string => {
        const value = fresh('v')
        switch (t.kind) {
            case 'prim': {
                const member =
                    t.v !== undefined
                        ? undefined
                        : t.base === 'string'
                          ? 'S'
                          : t.base === 'boolean'
                            ? 'BOOL'
                            : t.base === 'number'
                              ? 'N'
                              : undefined
                if (member === undefined) break
                const test = member === 'BOOL' ? 'boolean' : 'string'
                out.push(
                    `if (!isRecord(${source}) || typeof ${source}.${member} !== '${test}') return FAIL;`,
                    member === 'N'
                        ? `const ${value} = storedNumber(${source}.N); if (${value} === FAIL) return FAIL;`
                        : `const ${value} = ${source}.${member};`,
                )
                return value
            }
            case 'held': {
                const inner = node(t.inner, source, depth, out)
                out.push(
                    `let ${value}; try { ${value} = ${constant(t.g)}(${inner}) } catch { return FAIL }`,
                    `if (${value} instanceof CodecError) return FAIL;`,
                )
                return value
            }
            case 'list': {
                if (
                    t.pre.length > 0 ||
                    t.suf.length > 0 ||
                    t.spread === undefined ||
                    depth >= MAX_DEPTH
                )
                    break
                const list = fresh('l')
                const index = fresh('i')
                const element = fresh('e')
                const each: string[] = []
                const read = node(t.spread, element, depth + 1, each)
                out.push(
                    `if (!isRecord(${source}) || !Array.isArray(${source}.L)) return FAIL;`,
                    `const ${list} = ${source}.L; const ${value} = new Array(${list}.length);`,
                    `for (let ${index} = 0; ${index} < ${list}.length; ${index}++) { const ${element} = ${list}[${index}]; ${each.join(' ')} ${value}[${index}] = ${read} }`,
                )
                return value
            }
            case 'object': {
                if (depth >= MAX_DEPTH || !writtenBody(t.body)) break
                const map = fresh('m')
                out.push(
                    `if (!isRecord(${source}) || !isRecord(${source}.M)) return FAIL;`,
                    `const ${map} = ${source}.M;`,
                )
                return fields(t.body, map, depth + 1, out)
            }
            case 'set':
            case 'union':
            case 'ref':
            case 'opaq':
            case 'never':
            case 'refine':
            case 'legacy':
                break
        }
        out.push(
            `const ${value} = ${constant(pairOf(t))}.decode(${source}, ${depth}); if (${value} instanceof CodecError) return FAIL;`,
        )
        return value
    }

    /** The order of `denote`: each declared field in the order of the body, then a refusal of each other name. */
    const fields = (
        body: Body,
        source: string,
        depth: number,
        out: string[],
    ): string => {
        const result = fresh('o')
        out.push(`const ${result} = {};`)
        for (const name in body.fields) {
            const field = body.fields[name]
            if (field === undefined) continue
            const attribute = fresh('a')
            const key = JSON.stringify(name)
            const present: string[] = []
            const read = node(field.def, attribute, depth, present)
            const absent =
                field.mark === 'req'
                    ? 'return FAIL;'
                    : field.mark === 'undefinable'
                      ? `${result}[${key}] = undefined;`
                      : ''
            out.push(
                `const ${attribute} = Object.hasOwn(${source}, ${key}) ? ${source}[${key}] : undefined;`,
                `if (${attribute} === undefined) { ${absent} } else { ${present.join(' ')} ${result}[${key}] = ${read} }`,
            )
        }
        out.push(
            `for (const name in ${source}) if (!Object.hasOwn(${constant(body.fields)}, name) && ${source}[name] !== undefined) return FAIL;`,
        )
        return result
    }

    const out: string[] = []
    const result = fields(body, 'item', 0, out)
    const source = `return (item) => { ${out.join('\n')}\nreturn ${result} }`
    // The one cast from generated code: the checker cannot read the text of `source`. The text reads the
    // item as `denote` reads it, and the shadow run of the suite compares the two reads.
    return new Function(
        'isRecord',
        'storedNumber',
        'FAIL',
        'CodecError',
        ...names,
        source,
    )(isRecord, storedNumber, FAIL, CodecError, ...values) as CompiledRead
}

/**
 * The read of an item body: compiled where the body allows it, and the read of `denote` elsewhere.
 *
 * `denote` owns what a read means. The compiled read writes the same read as straight-line code for
 * one body, so a read makes no call per node and builds its result in one object shape.
 *
 * The law: where the compiled read answers a value, the read of `denote` answers an equal value. A
 * compiled check that fails answers no refusal: the item goes to the read of `denote`, which states
 * each refusal once. That second read is not observable only where the body runs no caller code, so a
 * body that holds caller code is not compiled.
 *
 * A kind that the compiler does not write calls the pair of `denote` for that node. A host that refuses
 * `new Function`, as under a Content-Security-Policy, keeps the read of `denote`.
 */
export const compiledRead = (
    term: Term,
    body: Body,
    pair: ItemPair,
): ItemPair['decode'] => {
    let compiled: CompiledRead | null | undefined
    return (item) => {
        if (compiled === undefined) {
            try {
                compiled =
                    writtenBody(body) && !keepsDenote(term) ? emit(body) : null
            } catch {
                // a host that refuses `new Function` keeps the read of `denote`
                compiled = null
            }
        }
        if (compiled === null) return pair.decode(item)
        const read = compiled(item)
        if (shadow !== undefined) {
            const reference = pair.decode(item)
            shadow(read === FAIL ? undefined : { value: read }, reference)
            return reference
        }
        return read === FAIL ? pair.decode(item) : read
    }
}
