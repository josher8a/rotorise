#!/usr/bin/env bash
# The cost of one block of user code: a probe file against an empty program that imports the library.
#
#   scripts/prof/block.sh <probe.ts>
#
# The probe imports the library as a file of `src/` does, for example `from './Rotorise'`. The script
# copies the probe to `src/__prof_probe.ts`, writes `tsconfig.__prof_probe.json`, and deletes the two
# files on exit. Each of the two programs prints the instantiation count and the check time of
# TypeScript 7. Then a trace of TypeScript 6 counts the types of each alias, and the script prints the
# 40 aliases that the probe adds the most types to. The project sets `declaration` false: with the
# option on, TypeScript 6 also builds the declaration of each export, and that cost is not the check.
# The empty program holds the cost of the import, so the difference is the cost of the block.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT" || exit 2
[ $# -eq 1 ] && [ -f "$1" ] || { echo 'usage: block.sh <probe.ts>' >&2; exit 2; }
PROBE="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
WORK="$(mktemp -d)"
COPY=src/__prof_probe.ts
# The project file sits at the root, so `types` resolves `@types/node` as the root project does.
CONFIG=tsconfig.__prof_probe.json
trap 'rm -f "$ROOT/$COPY" "$ROOT/$CONFIG"; rm -rf "$WORK"' EXIT

printf "import { tableEntry } from './Rotorise'\ntableEntry\n" > "$WORK/empty.ts"
printf '{"extends":"./tsconfig.json","compilerOptions":{"composite":false,"incremental":false,"declaration":false,"declarationMap":false,"noEmit":true},"files":["%s"],"include":[]}' \
  "$COPY" > "$CONFIG"
for v in empty probe; do
  if [ "$v" = empty ]; then cp "$WORK/empty.ts" "$COPY"; else cp "$PROBE" "$COPY"; fi
  node ./node_modules/typescript-7/bin/tsc -p "$CONFIG" --extendedDiagnostics --singleThreaded > "$WORK/d.$v" 2>&1
  echo "$v tsc7=$? instantiations=$(awk '/^Instantiations:/{print $2}' "$WORK/d.$v") check=$(awk '/^Check time/{print $3}' "$WORK/d.$v")"
  grep 'error TS' "$WORK/d.$v" | head -3 | cut -c1-200
  npx tsc -p "$CONFIG" --generateTrace "$WORK/tr.$v" > /dev/null 2>&1
done
node -e '
const fs = require("fs")
const [work, root] = process.argv.slice(1)
const count = (v) => {
  const by = {}, t = JSON.parse(fs.readFileSync(work + "/tr." + v + "/types.json"))
  for (const x of t) {
    const k = (x.symbolName || "?") + "@" + (x.firstDeclaration ? x.firstDeclaration.path.replace(root + "/", "") : "-")
    by[k] = (by[k] || 0) + 1
  }
  return [t.length, by]
}
const [n0, a] = count("empty"), [n1, b] = count("probe")
console.log("TYPES empty", n0, "probe", n1, "delta", n1 - n0)
for (const [k, v] of Object.keys(b).map((k) => [k, b[k] - (a[k] || 0)]).sort((x, y) => y[1] - x[1]).slice(0, 40)) console.log(v, k)
' "$WORK" "$ROOT"
