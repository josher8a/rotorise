// The type of a selection against the run time of the selection, on random codecs.
//
//   node scripts/selection-check.mjs <work dir> [--cases N] [--seed S] [--nested]
//
// A case is a `union` or a `discriminatedUnion` of two or three tagged objects, with the names `x` and
// `y` absent, required, `optional` or `undefinable`, and a pattern that is an object or a union of two
// objects. With `--nested`, the name `y` holds an object or a union of two objects, with the inner names `u`
// and `w`, in place of a scalar. Each selection of the case encodes each value of a fixed set at run time. The compiler then
// reads the decoded type of the selection at each value.
//
// The base codec is the control. A TypeScript object type is open, and `undefined` meets `optional`
// otherwise than at run time, so the base type and the base run time disagree at some values. A
// selection owns a disagreement only where the base agrees:
//   unsound     the type of the selection admits a value that the base admits at both sides, and the
//               run time of the selection refuses the value
//   incomplete  the run time of the selection admits a value, the base type admits the value, and
//               the type of the selection refuses the value
//   wide        the type of the selection is not inside the base type
//   call        the type accepts a call that the run time refuses, or refuses a call that it accepts
// The assignment of a value to the type of a selection is not transitive through the base type, so
// the check reads a value of the selection only where the base type admits the value.
// Exit 1 on each disagreement, and 2 where the check cannot start.
import { spawnSync } from 'node:child_process'
import { readFileSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'

const ROOT = resolve(import.meta.dirname, '..')
const [work, ...rest] = process.argv.slice(2)
if (work === undefined) {
    console.error('usage: selection-check.mjs <work dir> [--cases N] [--seed S]')
    process.exit(2)
}
const option = (name, fallback) => {
    const at = rest.indexOf(name)
    return at < 0 ? fallback : Number(rest[at + 1])
}
const CASES = option('--cases', 300)
const SEED = option('--seed', 11)
const NESTED = rest.includes('--nested')

// mulberry32: one seed gives one sequence on each platform
const rng = (() => {
    let a = SEED >>> 0
    return () => {
        a = (a + 0x6d2b79f5) >>> 0
        let t = a
        t = Math.imul(t ^ (t >>> 15), t | 1)
        t ^= t + Math.imul(t ^ (t >>> 7), t | 61)
        return ((t ^ (t >>> 14)) >>> 0) / 4294967296
    }
})()
const pick = (xs) => xs[Math.floor(rng() * xs.length)]

const LEAF = { str: 'string', p: "string('p')", q: "string('q')", pq: "string('p', 'q')", num: 'number' }
const slot = (k) =>
    k.startsWith('opt_') ? `optional(${LEAF[k.slice(4)]})` : k.startsWith('und_') ? `undefinable(${LEAF[k.slice(4)]})` : LEAF[k]
const MEMBER = ['absent', 'str', 'p', 'q', 'pq', 'num', 'opt_str', 'opt_p', 'und_str', 'und_p']
const PATTERN = ['absent', 'p', 'pq', 'str', 'num', 'opt_p', 'opt_str', 'und_p', 'und_str']
const TAGS = ['A', 'B', 'C']
const NAMES = ['x', 'y']

const SAMPLES = ['ABSENT', 'undefined', "'p'", "'q'", "'r'", '1']
const INNER = ['ABSENT', 'undefined', '{}', "{ u: 'p' }", "{ u: 'q' }", '{ u: undefined }', "{ w: 'p' }", "{ u: 'p', w: 'q' }"]
const values = TAGS.flatMap((tag) =>
    SAMPLES.flatMap((x) =>
        (NESTED ? INNER : SAMPLES).map((y) => {
            const fields = [`kind: '${tag}'`]
            for (const [name, v] of [['x', x], ['y', y]]) if (v !== 'ABSENT') fields.push(`${name}: ${v}`)
            return `{ ${fields.join(', ')} }`
        }),
    ),
)

// a nested field: an object with one inner name, or a union of two objects, wrapped as a field. The
// decoded type of `object({})` is `{}`, which TypeScript holds open, so no inner object is empty
const inner = (kinds) => {
    const one = (name) => `object({ ${name}: ${slot(pick(kinds.filter((k) => k !== 'absent')))} })`
    const def = rng() < 0.6 ? one('u') : `union([${one('u')}, ${one('w')}])`
    return { req: def, opt: `optional(${def})`, und: `undefinable(${def})` }[pick(['req', 'opt', 'und'])]
}
const field = (name, kinds) => {
    if (NESTED && name === 'y') return pick([0, 1, 2, 3]) === 0 ? 'absent' : inner(kinds)
    const k = pick(kinds)
    return k === 'absent' ? 'absent' : slot(k)
}
const pattern = () => {
    const fields = []
    const tag = pick(['absent', 'A', 'AB', 'str'])
    if (tag !== 'absent') fields.push(`kind: ${{ A: "string('A')", AB: "string('A', 'B')", str: 'string' }[tag]}`)
    for (const name of NAMES) {
        const f = field(name, PATTERN)
        if (f !== 'absent') fields.push(`${name}: ${f}`)
    }
    return `object({ ${fields.join(', ')} })`
}
const cases = Array.from({ length: CASES }, () => {
    const tags = TAGS.slice(0, pick([2, 3]))
    const members = tags.map((tag) => {
        const fields = [`kind: string('${tag}')`]
        for (const name of NAMES) {
            const f = field(name, MEMBER)
            if (f !== 'absent') fields.push(`${name}: ${f}`)
        }
        return `object({ ${fields.join(', ')} })`
    })
    const codec = pick(['union', 'dissection']) === 'union'
        ? `union([${members.join(', ')}])`
        : `discriminatedUnion('kind', [${members.join(', ')}])`
    return { codec, pattern: rng() < 0.8 ? pattern() : `union([${pattern()}, ${pattern()}])` }
})

// The first step of a chain: a narrow that keeps the tags A and B, and a drop of the tag C.
const NARROW = "object({ kind: string('A', 'B') })"
const DROP = "object({ kind: string('C') })"
// The type of each operation, as an instantiation expression, and the arguments of its call.
const OPS = {
    extract: { run: 'extract(c, p)', fn: 'typeof extract<typeof c{i}, typeof p{i}>', args: '[typeof c{i}, typeof p{i}]' },
    exclude: { run: 'exclude(c, p)', fn: 'typeof exclude<typeof c{i}, typeof p{i}>', args: '[typeof c{i}, typeof p{i}]' },
    narrow: { run: 'narrow(l, p)', fn: 'typeof narrow<typeof l{i}, typeof p{i}>', args: '[typeof l{i}, typeof p{i}]' },
    extractAt: { run: 'extract(l, p)', fn: 'typeof extract<typeof l{i}, typeof p{i}>', args: '[typeof l{i}, typeof p{i}]' },
    excludeAt: { run: 'exclude(l, p)', fn: 'typeof exclude<typeof l{i}, typeof p{i}>', args: '[typeof l{i}, typeof p{i}]' },
    // a selection after a narrow or a drop reads the members that the first step keeps
    extractAfterNarrow: { run: `extract(narrow(l, ${NARROW}), p)`, fn: 'typeof extract<typeof n{i}, typeof p{i}>', args: '[typeof n{i}, typeof p{i}]' },
    excludeAfterNarrow: { run: `exclude(narrow(l, ${NARROW}), p)`, fn: 'typeof exclude<typeof n{i}, typeof p{i}>', args: '[typeof n{i}, typeof p{i}]' },
    extractAfterDrop: { run: `extract(drop(l, ${DROP}), p)`, fn: 'typeof extract<typeof d{i}, typeof p{i}>', args: '[typeof d{i}, typeof p{i}]' },
    excludeAfterDrop: { run: `exclude(drop(l, ${DROP}), p)`, fn: 'typeof exclude<typeof d{i}, typeof p{i}>', args: '[typeof d{i}, typeof p{i}]' },
    drop: { run: 'drop(l, p)', fn: 'typeof drop<typeof l{i}, typeof p{i}>', args: '[typeof l{i}, typeof p{i}]' },
    // a codec type with no term (hand-typed) takes the path route, and the decoded types decide. The docstrings
    // of `NarrowedBy`, `Selected` and `drop` state that this route is coarser, so a value that the type keeps and the run
    // time drops is no fault there (`coarse`)
    dropHand: { run: 'drop(m, p)', fn: 'typeof drop<typeof m{i}, typeof p{i}>', args: '[typeof m{i}, typeof p{i}]', coarse: true },
    extractHand: { run: 'extract(m, p)', fn: 'typeof extract<typeof m{i}, typeof p{i}>', args: '[typeof m{i}, typeof p{i}]', coarse: true },
    excludeHand: { run: 'exclude(m, p)', fn: 'typeof exclude<typeof m{i}, typeof p{i}>', args: '[typeof m{i}, typeof p{i}]', coarse: true },
    narrowHand: { run: 'narrow(m, p)', fn: 'typeof narrow<typeof m{i}, typeof p{i}>', args: '[typeof m{i}, typeof p{i}]', coarse: true },
}
const codecs = join(ROOT, 'src/codec/codec')
const head = [
    `import { at, discriminatedUnion, drop, exclude, extract, narrow, number, object, optional, string, undefinable, union } from '${codecs}'`,
    `import type { AttributeCodec, AttributeOf, Decoded } from '${codecs}'`,
    `export const vals = [${values.join(', ')}] as const`,
    ...cases.flatMap((c, i) => [
        `export const c${i} = ${c.codec}`,
        `export const p${i} = ${c.pattern}`,
        `export const l${i} = at(c${i}, [])`,
        `export const n${i} = narrow(l${i}, ${NARROW})`,
        `export const d${i} = drop(l${i}, ${DROP})`,
        `export const m${i} = at(c${i} as unknown as AttributeCodec<Decoded<typeof c${i}>, AttributeOf<typeof c${i}>>, [])`,
    ]),
]

// The run time: each operation of each case, and the verdict of `encode` on each value.
const verdicts = join(work, 'run.json')
const spec = [
    "import { writeFileSync } from 'node:fs'",
    "import { it } from 'vitest'",
    `import { CodecError } from '${join(ROOT, 'src/codec/result')}'`,
    ...head,
    `const all = [${cases.map((_, i) => `[c${i}, p${i}, l${i}, m${i}]`).join(', ')}] as const`,
    `const ops: Record<string, (c: never, p: never, l: never, m: never) => unknown> = { base: (c) => c, ${Object.entries(OPS)
        .map(([name, op]) => `${name}: (c, p, l, m) => ${op.run}`)
        .join(', ')} }`,
    "it('selection-check', () => {",
    '    const out = all.map(([c, p, l, m]) => Object.fromEntries(Object.entries(ops).map(([name, op]) => {',
    "        let r: { encode: (v: unknown) => unknown }",
    "        try { r = op(c as never, p as never, l as never, m as never) as typeof r } catch { return [name, 'refused'] }",
    "        return [name, vals.map((v) => { try { return r.encode(v) instanceof CodecError ? '0' : '1' } catch { return '0' } }).join('')]",
    '    })))',
    `    writeFileSync(${JSON.stringify(verdicts)}, JSON.stringify(out))`,
    '})',
]
writeFileSync(join(work, 'run.spec.ts'), `${spec.join('\n')}\n`)
writeFileSync(
    join(work, 'vitest.config.mjs'),
    `export default { test: { include: ['run.spec.ts'], setupFiles: [${JSON.stringify(join(ROOT, 'src/codec/spec/shadow.setup.ts'))}] } }\n`,
)
const vitest = spawnSync(join(ROOT, 'node_modules/.bin/vitest'), ['--run', '--root', work], { encoding: 'utf8' })
if (vitest.status !== 0) {
    console.error(`selection-check: the run time failed\n${vitest.stdout}${vitest.stderr}`)
    process.exit(2)
}
const run = JSON.parse(readFileSync(verdicts, 'utf8'))

// The types: for each value that the run time decides, the verdict that the type must give.
const lines = [
    ...head,
    'type Vals = typeof vals',
    "type Shown<X> = [X] extends [never] ? 'ok' : `bad:${X & number}`",
    'type Unsound<D, B, Ks extends number> = { [K in Ks]: Vals[K] extends D ? (Vals[K] extends B ? K : never) : never }[Ks]',
    'type Incomplete<D, B, Ks extends number> = { [K in Ks]: Vals[K] extends D ? never : Vals[K] extends B ? K : never }[Ks]',
]
const tags = []
const at = (bits, want) => [...bits].flatMap((b, k) => (b === want ? [k] : []))
const union = (ks) => (ks.length === 0 ? 'never' : ks.join(' | '))
run.forEach((ops, i) => {
    lines.push(`type B${i} = Decoded<typeof c${i}>`)
    for (const [name, op] of Object.entries(OPS)) {
        const t = `${name}${i}`
        const fill = (s) => s.replaceAll('{i}', String(i))
        lines.push(`type F_${t} = ${fill(op.fn)}`)
        const call = ops[name] === 'refused' ? 'refuses' : 'accepts'
        tags.push(`call ${i} ${name}`)
        lines.push(`export const call_${t}: '${call}' = null as unknown as (${fill(op.args)} extends Parameters<F_${t}> ? 'accepts' : 'refuses')`)
        if (call === 'refuses') continue
        lines.push(`type D_${t} = Decoded<ReturnType<F_${t}>>`)
        // a value that the base run time refuses lies outside every type of the case
        const refused = at(ops[name], '0').filter((k) => ops.base[k] === '1')
        tags.push(`wide ${i} ${name}`)
        lines.push(`export const wide_${t}: 'ok' = null as unknown as ([D_${t}] extends [B${i}] ? 'ok' : 'wide')`)
        if (!op.coarse) {
            tags.push(`unsound ${i} ${name}`)
            lines.push(`export const uns_${t}: 'ok' = null as unknown as Shown<Unsound<D_${t}, B${i}, ${union(refused)}>>`)
        }
        tags.push(`incomplete ${i} ${name}`)
        lines.push(`export const inc_${t}: 'ok' = null as unknown as Shown<Incomplete<D_${t}, B${i}, ${union(at(ops[name], '1'))}>>`)
    }
})
const tagged = lines.map((line) => (line.startsWith('export const call_') || line.startsWith('export const wide_') || line.startsWith('export const uns_') || line.startsWith('export const inc_') ? `${line} // ${tags.shift()}` : line))
if (tags.length !== 0) throw new Error('selection-check: a verdict has no tag')
writeFileSync(join(work, 'types.ts'), `${tagged.join('\n')}\n`)
writeFileSync(
    join(work, 'tsconfig.json'),
    JSON.stringify({
        extends: join(ROOT, 'tsconfig.json'),
        compilerOptions: { noEmit: true, noUnusedLocals: false, noErrorTruncation: true, rootDir: '/', incremental: false, composite: false },
        files: ['types.ts'],
        include: [],
    }),
)
const tsc = spawnSync('node', [join(ROOT, 'node_modules/typescript-7/bin/tsc'), '-p', join(work, 'tsconfig.json')], { encoding: 'utf8' })
const found = []
for (const line of tsc.stdout.split('\n')) {
    const m = /^.*types\.ts\((\d+),\d+\): error (TS\d+): (.*)$/.exec(line)
    if (m === null) continue
    const tag = /\/\/ (\w+) (\d+) (\w+)$/.exec(tagged[Number(m[1]) - 1])
    if (tag === null || m[2] !== 'TS2322') {
        console.error(`selection-check: the types do not compile: ${line}`)
        process.exit(2)
    }
    const [, kind, i, name] = tag
    const ks = [...m[3].matchAll(/"bad:(\d+)"/g)].map((x) => Number(x[1]))
    found.push({ kind, i: Number(i), name, values: ks.map((k) => values[k]) })
}
if (tsc.status !== 0 && found.length === 0) {
    console.error(`selection-check: tsc failed with no verdict\n${tsc.stdout}${tsc.stderr}`)
    process.exit(2)
}
for (const f of found) {
    const c = cases[f.i]
    console.log(`FAIL  ${f.kind} ${f.name} case ${f.i}: ${c.codec} by ${c.pattern}${f.values.length > 0 ? ` at ${f.values.slice(0, 3).join(', ')}` : ''}`)
}
const ran = run.length * Object.keys(OPS).length
console.log(`SELECTION cases=${CASES} seed=${SEED}${NESTED ? ' nested' : ''} values=${values.length} calls=${ran} disagreements=${found.length}`)
process.exit(found.length === 0 ? 0 : 1)
