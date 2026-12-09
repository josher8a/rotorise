import type { AttributeValue } from './attribute'
import { DynamoNumber } from './attribute'
import type { ItemPair } from './denote'
import { firstOption, pairOf, quiet, readThrough, wireSet } from './denote'
import type { Result } from './result'
import { CodecError, failed, isEmptyName } from './result'
import type { Body, Term } from './term'
import { alwaysWritten, member as memberOf, setMember } from './term'
import { asRecord, faultOfSet, fillRead } from './value'

/** The answer of a compiled check that failed. The item then goes to the read of `denote`. */
const FAIL: unique symbol = Symbol('a compiled check failed')

type Item = Readonly<Record<string, AttributeValue>>
/** A compiled read or write: the answer, or `FAIL` where a compiled check failed. */
type Compiled<I, O> = (input: I) => Result<O> | typeof FAIL

/** The comparison that a test installs: each read and each write runs both tiers, and the test compares them. */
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

/** A `held` node whose adapter is caller code: the caller gave the adapter, or `native` reads with the caller's reader. */
const callsCaller = (t: Term & { readonly kind: 'held' }): boolean =>
    t.adapt !== undefined || t.via === 'native'

/**
 * A node that may run caller code: an adapter or a reader of the caller, a predicate, an older reader,
 * or a `ref`, because the walk follows no reference. The compiled code hands such a node to `denote`
 * in the late step, after every check of the item, so the code runs once.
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
            return callsCaller(t) || keepsDenote(t.inner, seen)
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

/**
 * A body with a field named `__proto__` keeps `denote`, because the compiled code assigns a field by
 * name, and that assignment sets the prototype. An open key named `__proto__` fails a compiled check.
 */
const writtenBody = (body: Body): boolean =>
    !Object.hasOwn(body.fields, '__proto__')

/**
 * Whether a term holds an open rest at any depth. A compiled check refuses an open key named
 * `__proto__` that `denote` admits, so the write of a union over such a term cannot take a compiled
 * refusal as the refusal of an option, and keeps the pair of `denote`. The read chooses no option.
 */
const holdsRest = (t: Term): boolean => {
    switch (t.kind) {
        case 'object':
            return (
                t.body.rest !== undefined ||
                Object.values(t.body.fields).some((field) =>
                    holdsRest(field.def),
                )
            )
        case 'list':
            return [...t.pre, ...(t.spread ? [t.spread] : []), ...t.suf].some(
                holdsRest,
            )
        case 'set':
            return holdsRest(t.elem)
        case 'union':
            return t.options.some(holdsRest)
        case 'held':
            return holdsRest(t.inner)
        default:
            return false
    }
}

/** The stored family of a set whose element writes `S`, `N` or `B`, or none. */
const familyOf = (
    t: Term & { readonly kind: 'set' },
):
    | { readonly member: 'S' | 'N' | 'B'; readonly family: 'SS' | 'NS' | 'BS' }
    | undefined => {
    const member = memberOf(t.elem)
    return member === 'S' || member === 'N' || member === 'B'
        ? { member, family: setMember[member] }
        : undefined
}

/** A refusal of the compiled write of a set is discarded, so its texts are never read. */
const unread = { empty: '', repeated: '' }

/**
 * The read of a union with no caller code: the option that `denote` tries first reads the attribute
 * through its compiled read. A failed read hands the item to `denote`, which attempts each option.
 */
const unionRead = (
    t: Term & { readonly kind: 'union' },
    depth: number,
): ((attribute: AttributeValue) => unknown) => {
    const first = firstOption(t.options)
    const reads = t.options.map((option) => emitOne(option, depth))
    return (attribute) => {
        if (!isRecord(attribute)) return FAIL
        const read = reads[first(attribute)]?.(attribute)
        return read === undefined || failed(read) ? FAIL : read
    }
}

/**
 * The write of a union with no caller code: the first option whose compiled write answers writes the
 * value, as `denote` writes through the first option that admits it. Each compiled refusal is a
 * refusal of `denote`, because no option holds an open rest.
 */
const unionWrite = (
    t: Term & { readonly kind: 'union' },
    depth: number,
): ((value: unknown) => unknown) => {
    const writes = t.options.map((option) => emitWriteOne(option, depth))
    // a refused option is discarded, and a refused union goes to `denote`, which builds the refusal
    return (value) =>
        quiet(() => {
            for (const write of writes) {
                const written = write(value)
                if (written !== FAIL && !failed(written)) return written
            }
            return FAIL
        })
}

/** The read of one term with no caller code, as an option of a union reads: the value, or `FAIL`. */
const emitOne = (t: Term, depth: number): Compiled<AttributeValue, unknown> =>
    emit({ fields: {} }, depth, t)

/** The write of one term with no caller code: the attribute, or `FAIL`. */
const emitWriteOne = (
    t: Term,
    depth: number,
): Compiled<unknown, AttributeValue> => emitWrite({ fields: {} }, depth, t)

/** A slot that holds its input until the late step runs the steps of the slot. */
interface Late {
    readonly into: Record<string | number, unknown>
    readonly key: string | number
    readonly step: (value: never) => Result<unknown>
    readonly path: readonly (string | number)[]
}

/** The late step of a node that `denote` reads or writes: the whole node, at its depth. */
const readLater =
    (t: Term, depth: number) =>
    (attribute: never): Result<unknown> =>
        pairOf(t).decode(attribute, depth)
const writeLater =
    (t: Term, depth: number) =>
    (value: never): Result<unknown> =>
        pairOf(t).encode(value, depth)

/**
 * Runs the late steps in the order of `denote`, after every check of the item passed. So the first
 * refusal here is the refusal of `denote`, with the same path.
 */
const late = (
    queue: readonly Late[],
    result: Record<string, unknown>,
): Result<Record<string, unknown>> => {
    for (const { into, key, step, path } of queue) {
        const adapted = step(into[key] as never)
        if (failed(adapted))
            return path.reduceRight<CodecError>(
                (refusal, segment) => refusal.under(segment),
                adapted,
            )
        into[key] = adapted
    }
    return result
}

const emit = <I, O>(body: Body, base = 0, one?: Term): Compiled<I, O> => {
    const values: unknown[] = []
    const names: string[] = []
    const constant = (value: unknown): string => {
        values.push(value)
        names.push(`k${values.length - 1}`)
        return `k${values.length - 1}`
    }
    let next = 0
    const fresh = (prefix: string): string => `${prefix}${next++}`

    /**
     * Pushes the statements that read `source` into the returned variable, or return `FAIL`. `late`
     * names the adapters that the container runs on the variable after every check.
     */
    const node = (
        t: Term,
        source: string,
        depth: number,
        out: string[],
        path: readonly string[],
    ): { readonly value: string; readonly late: readonly string[] } => {
        const value = fresh('v')
        switch (t.kind) {
            case 'prim': {
                // a literal of a ground kind is the ground read and one `===`, as `literalPair` reads it
                if (
                    t.v !== undefined &&
                    (t.base === 'string' || t.base === 'boolean')
                ) {
                    const member = t.base === 'string' ? 'S' : 'BOOL'
                    const literal = constant(t.v)
                    out.push(
                        `if (!isRecord(${source}) || ${source}.${member} !== ${literal}) return FAIL;`,
                        `const ${value} = ${literal};`,
                    )
                    return { value, late: [] }
                }
                // the digits of a number literal are the normal spelling, and the store returns the
                // normal spelling, so the stored numeral of the literal is its digits
                if (t.v !== undefined && t.base === 'number') {
                    out.push(
                        `if (!isRecord(${source}) || ${source}.N !== ${constant(t.v.digits)}) return FAIL;`,
                        `const ${value} = ${constant(t.v)};`,
                    )
                    return { value, late: [] }
                }
                // the payload of a stored `NULL` is `true`, as `nullPair` reads it
                if (t.base === 'null') {
                    out.push(
                        `if (!isRecord(${source}) || ${source}.NULL !== true) return FAIL;`,
                        `const ${value} = null;`,
                    )
                    return { value, late: [] }
                }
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
                return { value, late: [] }
            }
            case 'held': {
                const inner = node(t.inner, source, depth, out, path)
                if (callsCaller(t) || inner.late.length > 0)
                    return {
                        value: inner.value,
                        late: [...inner.late, constant(readThrough(t.g))],
                    }
                out.push(
                    `let ${value}; try { ${value} = ${constant(t.g)}(${inner.value}) } catch { return FAIL }`,
                    `if (${value} instanceof CodecError) return FAIL;`,
                )
                return { value, late: [] }
            }
            case 'list': {
                if (depth >= MAX_DEPTH) break
                // a list with no spread has one length, and its elements are the prefix, then the
                // suffix, as `listPair` aligns them
                if (t.spread === undefined) {
                    const elements = [...t.pre, ...t.suf]
                    const list = fresh('l')
                    out.push(
                        `if (!isRecord(${source}) || !Array.isArray(${source}.L) || ${source}.L.length !== ${elements.length}) return FAIL;`,
                        `const ${list} = ${source}.L; const ${value} = new Array(${elements.length});`,
                    )
                    elements.forEach((element, at) => {
                        const one = fresh('e')
                        out.push(`const ${one} = ${list}[${at}];`)
                        const read = node(element, one, depth + 1, out, [
                            ...path,
                            `${at}`,
                        ])
                        out.push(
                            `${value}[${at}] = ${read.value};`,
                            defer(value, `${at}`, read.late, [
                                ...path,
                                `${at}`,
                            ]),
                        )
                    })
                    return { value, late: [] }
                }
                if (t.pre.length > 0 || t.suf.length > 0) break
                const list = fresh('l')
                const index = fresh('i')
                const element = fresh('e')
                const each: string[] = []
                const read = node(t.spread, element, depth + 1, each, [
                    ...path,
                    index,
                ])
                out.push(
                    `if (!isRecord(${source}) || !Array.isArray(${source}.L)) return FAIL;`,
                    `const ${list} = ${source}.L; const ${value} = new Array(${list}.length);`,
                    `for (let ${index} = 0; ${index} < ${list}.length; ${index}++) { const ${element} = ${list}[${index}]; ${each.join(' ')} ${value}[${index}] = ${read.value}; ${defer(value, index, read.late, [...path, index])} }`,
                )
                return { value, late: [] }
            }
            case 'object': {
                if (depth >= MAX_DEPTH || !writtenBody(t.body)) break
                const map = fresh('m')
                out.push(
                    `if (!isRecord(${source}) || !isRecord(${source}.M)) return FAIL;`,
                    `const ${map} = ${source}.M;`,
                )
                return {
                    value: fields(t.body, map, depth + 1, out, path),
                    late: [],
                }
            }
            case 'union': {
                if (keepsDenote(t)) break
                out.push(
                    `const ${value} = ${constant(unionRead(t, depth))}(${source}); if (${value} === FAIL) return FAIL;`,
                )
                return { value, late: [] }
            }
            case 'set': {
                const stored = familyOf(t)
                if (keepsDenote(t) || stored === undefined) break
                // the rule of a stored set, then each member as the element reads it, then no two
                // members that read to one value, as `setPair` reads a set
                const members = fresh('s')
                const index = fresh('i')
                const element = fresh('e')
                const each: string[] = []
                const read = node(t.elem, element, depth, each, path)
                out.push(
                    `if (!isRecord(${source}) || !Array.isArray(${source}.${stored.family})) return FAIL;`,
                    `const ${members} = ${source}.${stored.family}; if (${constant(faultOfSet)}('${stored.family}', ${members}) !== undefined) return FAIL;`,
                    `const ${value} = new Set(); for (let ${index} = 0; ${index} < ${members}.length; ${index}++) { const ${element} = { ${stored.member}: ${members}[${index}] }; ${each.join(' ')} ${value}.add(${read.value}) }`,
                    `if (${value}.size !== ${members}.length) return FAIL;`,
                )
                return { value, late: [] }
            }
            case 'ref':
            case 'opaq':
            case 'never':
            case 'refine':
            case 'legacy':
                break
        }
        if (keepsDenote(t))
            return { value: source, late: [constant(readLater(t, depth))] }
        out.push(
            `const ${value} = ${constant(pairOf(t))}.decode(${source}, ${depth}); if (${value} instanceof CodecError) return FAIL;`,
        )
        return { value, late: [] }
    }

    /** Queues each adapter of one slot, in the order of `denote`. */
    let deferred = false
    const defer = (
        into: string,
        key: string,
        reads: readonly string[],
        path: readonly string[],
    ): string => {
        if (reads.length > 0) deferred = true
        return reads
            .map(
                (read) =>
                    `q.push({ into: ${into}, key: ${key}, step: ${read}, path: [${path.join(', ')}] });`,
            )
            .join(' ')
    }

    /** The order of `denote`: each declared field in the order of the body, then a refusal of each other name. */
    const fields = (
        body: Body,
        source: string,
        depth: number,
        out: string[],
        path: readonly string[],
    ): string => {
        const result = fresh('o')
        out.push(`const ${result} = {};`)
        for (const name in body.fields) {
            const field = body.fields[name]
            if (field === undefined) continue
            const attribute = fresh('a')
            const key = JSON.stringify(name)
            const present: string[] = []
            const read = node(field.def, attribute, depth, present, [
                ...path,
                key,
            ])
            const absent =
                field.mark === 'req'
                    ? 'return FAIL;'
                    : field.mark === 'undefinable'
                      ? `${result}[${key}] = undefined;`
                      : field.mark === 'fill'
                        ? `${result}[${key}] = ${constant(fillRead(field.v))}();`
                        : ''
            out.push(
                `const ${attribute} = Object.hasOwn(${source}, ${key}) ? ${source}[${key}] : undefined;`,
                `if (${attribute} === undefined) { ${absent} } else { ${present.join(' ')} ${result}[${key}] = ${read.value}; ${defer(result, key, read.late, [...path, key])} }`,
            )
        }
        out.push(rest(body, source, result, depth, path, () => ''))
        return result
    }

    /**
     * The names that the body does not declare, in the order of the item: a refusal of each in a closed
     * body, and a read of each by the rest in an open body.
     */
    const rest = (
        body: Body,
        source: string,
        result: string,
        depth: number,
        path: readonly string[],
        refused: (name: string) => string,
    ): string => {
        const name = fresh('n')
        const skip = `if (Object.hasOwn(${constant(body.fields)}, ${name}) || ${source}[${name}] === undefined) continue;`
        if (body.rest === undefined)
            return `for (const ${name} in ${source}) { ${skip} return FAIL; }`
        const value = fresh('r')
        const each: string[] = []
        const one = node(body.rest, value, depth, each, [...path, name])
        return `for (const ${name} in ${source}) { ${skip} if (${name} === '__proto__'${refused(name)}) return FAIL; const ${value} = ${source}[${name}]; ${each.join(' ')} ${result}[${name}] = ${one.value}; ${defer(result, name, one.late, [...path, name])} }`
    }

    const out: string[] = []
    // a term alone holds no caller code, so it has no late step
    const result =
        one === undefined
            ? fields(body, 'item', base, out, [])
            : node(one, 'item', base, out, []).value
    const source = deferred
        ? `return (item) => { const q = [];\n${out.join('\n')}\nreturn late(q, ${result}) }`
        : `return (item) => { ${out.join('\n')}\nreturn ${result} }`
    // The one cast from generated code: the checker cannot read the text of `source`. The text reads the
    // item as `denote` reads it, and the shadow run of the suite compares the two reads.
    return new Function(
        'isRecord',
        'storedNumber',
        'late',
        'FAIL',
        'CodecError',
        ...names,
        source,
    )(isRecord, storedNumber, late, FAIL, CodecError, ...values) as Compiled<
        I,
        O
    >
}

/** The write of `denote` for one body, as `emit` writes the read: the same kinds, the same order of checks. */
const emitWrite = <I, O>(body: Body, base = 0, one?: Term): Compiled<I, O> => {
    const values: unknown[] = []
    const names: string[] = []
    const constant = (value: unknown): string => {
        values.push(value)
        names.push(`k${values.length - 1}`)
        return `k${values.length - 1}`
    }
    let next = 0
    const fresh = (prefix: string): string => `${prefix}${next++}`

    /**
     * Pushes the statements that write `source` into the returned variable, or return `FAIL`. `late`
     * names the steps that the container runs on the variable after every check.
     */
    const node = (
        t: Term,
        source: string,
        depth: number,
        out: string[],
        path: readonly string[],
    ): { readonly value: string; readonly late: readonly string[] } => {
        const written = fresh('w')
        switch (t.kind) {
            case 'prim': {
                if (
                    t.v !== undefined &&
                    (t.base === 'string' || t.base === 'boolean')
                ) {
                    const member = t.base === 'string' ? 'S' : 'BOOL'
                    out.push(
                        `if (${source} !== ${constant(t.v)}) return FAIL;`,
                        `const ${written} = { ${member}: ${source} };`,
                    )
                    return { value: written, late: [] }
                }
                if (t.v !== undefined && t.base === 'number') {
                    const digits = constant(t.v.digits)
                    out.push(
                        `if (!(${source} instanceof DynamoNumber) || ${source}.digits !== ${digits}) return FAIL;`,
                        `const ${written} = { N: ${digits} };`,
                    )
                    return { value: written, late: [] }
                }
                if (t.base === 'null') {
                    out.push(
                        `if (${source} !== null) return FAIL;`,
                        `const ${written} = { NULL: true };`,
                    )
                    return { value: written, late: [] }
                }
                if (t.v !== undefined) break
                if (t.base === 'string' || t.base === 'boolean') {
                    const member = t.base === 'string' ? 'S' : 'BOOL'
                    out.push(
                        `if (typeof ${source} !== '${t.base}') return FAIL;`,
                        `const ${written} = { ${member}: ${source} };`,
                    )
                    return { value: written, late: [] }
                }
                if (t.base === 'number') {
                    out.push(
                        `if (!(${source} instanceof DynamoNumber)) return FAIL;`,
                        `const ${written} = { N: ${source}.digits };`,
                    )
                    return { value: written, late: [] }
                }
                break
            }
            case 'held': {
                // the adapter writes before the checks of its output, so the late step writes the whole node
                if (callsCaller(t))
                    return {
                        value: source,
                        late: [constant(writeLater(t, depth))],
                    }
                const held = fresh('h')
                out.push(
                    `let ${held}; try { ${held} = ${constant(t.f)}(${source}) } catch { return FAIL }`,
                    `if (${held} instanceof CodecError) return FAIL;`,
                )
                return node(t.inner, held, depth, out, path)
            }
            case 'list': {
                if (depth >= MAX_DEPTH) break
                if (t.spread === undefined) {
                    const elements = [...t.pre, ...t.suf]
                    const list = fresh('l')
                    out.push(
                        `if (!Array.isArray(${source}) || ${source}.length !== ${elements.length}) return FAIL;`,
                        `const ${list} = new Array(${elements.length});`,
                    )
                    elements.forEach((element, at) => {
                        const each = fresh('e')
                        out.push(`const ${each} = ${source}[${at}];`)
                        const one = node(element, each, depth + 1, out, [
                            ...path,
                            `${at}`,
                        ])
                        out.push(
                            `${list}[${at}] = ${one.value};`,
                            defer(list, `${at}`, one.late, [...path, `${at}`]),
                        )
                    })
                    out.push(`const ${written} = { L: ${list} };`)
                    return { value: written, late: [] }
                }
                if (t.pre.length > 0 || t.suf.length > 0) break
                const list = fresh('l')
                const index = fresh('i')
                const each: string[] = []
                const element = fresh('e')
                const one = node(t.spread, element, depth + 1, each, [
                    ...path,
                    index,
                ])
                out.push(
                    `if (!Array.isArray(${source})) return FAIL;`,
                    `const ${list} = new Array(${source}.length);`,
                    `for (let ${index} = 0; ${index} < ${source}.length; ${index}++) { const ${element} = ${source}[${index}]; ${each.join(' ')} ${list}[${index}] = ${one.value}; ${defer(list, index, one.late, [...path, index])} }`,
                    `const ${written} = { L: ${list} };`,
                )
                return { value: written, late: [] }
            }
            case 'object': {
                if (depth >= MAX_DEPTH || !writtenBody(t.body)) break
                out.push(`if (!isRecord(${source})) return FAIL;`)
                const map = fields(t.body, source, depth + 1, out, path)
                out.push(`const ${written} = { M: ${map} };`)
                return { value: written, late: [] }
            }
            case 'union': {
                if (keepsDenote(t) || holdsRest(t)) break
                out.push(
                    `const ${written} = ${constant(unionWrite(t, depth))}(${source}); if (${written} === FAIL) return FAIL;`,
                )
                return { value: written, late: [] }
            }
            case 'set': {
                const stored = familyOf(t)
                if (keepsDenote(t) || stored === undefined) break
                const members = fresh('s')
                const element = fresh('e')
                const each: string[] = []
                const one = node(t.elem, element, depth, each, path)
                out.push(
                    `if (!(${source} instanceof Set)) return FAIL;`,
                    `const ${members} = []; for (const ${element} of ${source}) { ${each.join(' ')} ${members}.push(${one.value}.${stored.member}) }`,
                    `const ${written} = ${constant(wireSet)}('${stored.family}', ${members}, ${constant(unread)}); if (${written} instanceof CodecError) return FAIL;`,
                )
                return { value: written, late: [] }
            }
            case 'ref':
            case 'opaq':
            case 'never':
            case 'refine':
            case 'legacy':
                break
        }
        if (keepsDenote(t))
            return { value: source, late: [constant(writeLater(t, depth))] }
        out.push(
            `const ${written} = ${constant(pairOf(t))}.encode(${source}, ${depth}); if (${written} instanceof CodecError) return FAIL;`,
        )
        return { value: written, late: [] }
    }

    /** Queues each late step of one slot, in the order of `denote`. */
    let deferred = false
    const defer = (
        into: string,
        key: string,
        steps: readonly string[],
        path: readonly string[],
    ): string => {
        if (steps.length > 0) deferred = true
        return steps
            .map(
                (step) =>
                    `q.push({ into: ${into}, key: ${key}, step: ${step}, path: [${path.join(', ')}] });`,
            )
            .join(' ')
    }

    /** The order of `denote`: each declared field in the order of the body, then a refusal of each other name. */
    const fields = (
        body: Body,
        source: string,
        depth: number,
        out: string[],
        path: readonly string[],
    ): string => {
        const result = fresh('o')
        out.push(`const ${result} = {};`)
        for (const name in body.fields) {
            const field = body.fields[name]
            if (field === undefined) continue
            const value = fresh('a')
            const key = JSON.stringify(name)
            const present: string[] = []
            const one = node(field.def, value, depth, present, [...path, key])
            out.push(
                `const ${value} = Object.hasOwn(${source}, ${key}) ? ${source}[${key}] : undefined;`,
                `if (${value} === undefined) { ${alwaysWritten(field) ? 'return FAIL;' : ''} } else { ${present.join(' ')} ${result}[${key}] = ${one.value}; ${defer(result, key, one.late, [...path, key])} }`,
            )
        }
        out.push(
            rest(
                body,
                source,
                result,
                depth,
                path,
                (name) => ` || ${constant(isEmptyName)}(${name})`,
            ),
        )
        return result
    }

    /**
     * The names that the body does not declare, in the order of the item: a refusal of each in a closed
     * body, and a read of each by the rest in an open body.
     */
    const rest = (
        body: Body,
        source: string,
        result: string,
        depth: number,
        path: readonly string[],
        refused: (name: string) => string,
    ): string => {
        const name = fresh('n')
        const skip = `if (Object.hasOwn(${constant(body.fields)}, ${name}) || ${source}[${name}] === undefined) continue;`
        if (body.rest === undefined)
            return `for (const ${name} in ${source}) { ${skip} return FAIL; }`
        const value = fresh('r')
        const each: string[] = []
        const one = node(body.rest, value, depth, each, [...path, name])
        return `for (const ${name} in ${source}) { ${skip} if (${name} === '__proto__'${refused(name)}) return FAIL; const ${value} = ${source}[${name}]; ${each.join(' ')} ${result}[${name}] = ${one.value}; ${defer(result, name, one.late, [...path, name])} }`
    }

    const out: string[] = []
    const result =
        one === undefined
            ? fields(body, 'held', base, out, [])
            : node(one, 'held', base, out, []).value
    const source = deferred
        ? `return (held) => { const q = [];\n${out.join('\n')}\nreturn late(q, ${result}) }`
        : `return (held) => { ${out.join('\n')}\nreturn ${result} }`
    // The one cast from generated code, as in `emit`.
    return new Function(
        'isRecord',
        'DynamoNumber',
        'late',
        'FAIL',
        'CodecError',
        ...names,
        source,
    )(isRecord, DynamoNumber, late, FAIL, CodecError, ...values) as Compiled<
        I,
        O
    >
}

/**
 * One tier over the other: the compiled code where the body allows it, and `denote` elsewhere. The
 * body compiles at its first use, so a codec that never reads costs no compile.
 *
 * In the shadow run, a body with caller code answers through the compiled code alone, because a
 * second run of caller code is observable. The assertions of each test then test the compiled code.
 */
const tiered = <I, O>(
    compile: () => ((input: I) => Result<O> | typeof FAIL) | null,
    interpret: (input: I) => Result<O>,
    callerCode = false,
): ((input: I) => Result<O>) => {
    let compiled: ((input: I) => Result<O> | typeof FAIL) | null | undefined
    return (input) => {
        if (compiled === undefined) {
            try {
                compiled = compile()
            } catch {
                // a host that refuses `new Function` keeps `denote`
                compiled = null
            }
        }
        if (compiled === null) return interpret(input)
        const answer = compiled(input)
        if (shadow !== undefined && !callerCode) {
            const reference = interpret(input)
            shadow(answer === FAIL ? undefined : { value: answer }, reference)
            return reference
        }
        return answer === FAIL ? interpret(input) : answer
    }
}

/**
 * The read of an item body: compiled where the body allows it, and the read of `denote` elsewhere.
 *
 * `denote` owns what a read means. The compiled read writes the same read as straight-line code for
 * one body, so a read makes no call per node and builds its result in one object shape.
 *
 * The law: where the compiled read answers, the read of `denote` answers the same. A compiled check
 * that fails answers no refusal: the item goes to the read of `denote`, which states each refusal
 * once. That second read is not observable only where the compiled read ran no caller code, so the
 * compiled read runs caller code in a late step, after every check of the item: each adapter of the
 * caller, and each node that may run caller code, through the pair of `denote` for that node. A late
 * step that refuses then gives the refusal of `denote`: the first in the order of `denote`, at the
 * same path.
 *
 * A kind that the compiler does not write calls the pair of `denote` for that node. A body with a
 * field named `__proto__` keeps the read of `denote`. A host that refuses `new Function`, as under a
 * Content-Security-Policy, keeps the read of `denote` too.
 */
export const compiledRead = (
    term: Term,
    body: Body,
    pair: ItemPair,
): ((item: Item) => Result<Record<string, unknown>>) =>
    tiered(
        () =>
            writtenBody(body)
                ? emit<Item, Record<string, unknown>>(body)
                : null,
        (item: Item) => pair.decode(item),
        keepsDenote(term),
    )

/** The write of an item body, under the rules of {@link compiledRead}. */
export const compiledWrite = (
    term: Term,
    body: Body,
    pair: ItemPair,
): ((
    held: Record<string, unknown>,
) => Result<Record<string, AttributeValue>>) =>
    tiered(
        () =>
            writtenBody(body)
                ? emitWrite<
                      Record<string, unknown>,
                      Record<string, AttributeValue>
                  >(body)
                : null,
        (held: Record<string, unknown>) => pair.encode(held),
        keepsDenote(term),
    )
