// The types of a program as text, so two trees compare by `diff`. A strip that keeps each printed type
// changes no type that the program reaches.
//
//   node scripts/prof/semdump.mjs <project dir> <out file> [Alias,Alias]
//
// TypeScript 7 opens the project. The dump prints the type of each variable declaration and each
// `attest(x)` argument under `src/`, and each concrete reference to a named alias. A key is
// `file:name#ordinal`, so a key holds across trees where the file keeps its declarations. The dump
// skips the declaration files and `lean.pool`. A reference whose type is instantiable prints the
// alias body, which changes with each edit of the body, so the dump drops that reference.
// The dump cannot see a type that no listed node reaches, and a change that keeps the printed text.
import fs from 'node:fs'
import { resolve } from 'node:path'
import { API } from 'typescript-7/sync'
import { SyntaxKind } from 'typescript-7/ast'
const [dirArg, out, aliasArg = ''] = process.argv.slice(2)
const dir = resolve(dirArg)
const aliases = new Set(aliasArg.split(',').filter(Boolean))
const api = new API({ cwd: dir })
const snap = api.createSnapshot({ openProjects: [dir + '/tsconfig.json'] })
const { program, checker } = snap.getProjects()[0]
const FLAGS = 1 | 8388608 // NoTruncation | InTypeAlias
const lines = []
const t0 = Date.now()
for (const fileName of program.getSourceFileNames()) {
    if (!fileName.startsWith(dir + '/src/') || fileName.endsWith('.d.ts') || fileName.includes('lean.pool')) continue
    const sf = program.getSourceFile(fileName)
    const rel = fileName.slice(dir.length + 1)
    const nodes = [], keys = [], refs = [], refKeys = [], seen = new Map()
    const ord = (k) => { const n = seen.get(k) ?? 0; seen.set(k, n + 1); return `${k}#${n}` }
    const visit = (node) => {
        if (node.kind === SyntaxKind.VariableDeclaration && node.name.kind === SyntaxKind.Identifier) {
            nodes.push(node.name); keys.push(`${rel}:${ord(node.name.text)}`)
        } else if (node.kind === SyntaxKind.CallExpression && node.expression.kind === SyntaxKind.Identifier && node.expression.text === 'attest' && node.arguments.length) {
            // attest(x) checks the type of an expression that no variable holds
            nodes.push(node.arguments[0]); keys.push(`${rel}:attest#${ord('attest').split('#')[1]}`)
        } else if (aliases.size && node.kind === SyntaxKind.TypeReference && node.typeName.kind === SyntaxKind.Identifier && aliases.has(node.typeName.text) ) {
            refs.push(node); refKeys.push(`${rel}:@${ord(node.getText(sf).replace(/\s+/g, ' '))}`)
        }
        node.forEachChild(visit)
    }
    sf.forEachChild(visit)
    const types = nodes.length ? checker.getTypeAtLocation(nodes) : []
    types.forEach((t, i) => lines.push(`${keys[i]}\t${checker.typeToString(t, undefined, FLAGS)}`))
    // a deferred reference (a conditional over a type parameter) prints the alias body: a change of the body is no change of a type
    const INSTANTIABLE = 132644864
    refs.forEach((r, i) => { const t = checker.getTypeFromTypeNode(r); if (!(t.flags & INSTANTIABLE)) lines.push(`${refKeys[i]}\t${checker.typeToString(t, undefined, FLAGS)}`) })
}
fs.writeFileSync(out, lines.sort().join('\n') + '\n')
console.error(`SEMDUMP entries=${lines.length} ms=${Date.now() - t0}`)
api.close?.()
process.exit(0)
