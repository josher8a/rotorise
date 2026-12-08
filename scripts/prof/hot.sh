#!/usr/bin/env bash
# The place of the check time: a trace of TypeScript 6, read by `analyze-trace`, and the check time
# of each source file.
#
#   scripts/prof/hot.sh            print the hot stacks, then the time of each file
#   HOT_FORCE_MS=<n> scripts/prof/hot.sh   print each stack above n ms (default 100)
#
# `analyze-trace` fails in the hot stacks of a trace of TypeScript 7, so the trace comes from
# TypeScript 6. The two compilers check the same program, and a hot spot of one is usually a hot
# spot of the other. Confirm a fix with `scripts/prof/time.sh`, which runs TypeScript 7.
# The table splits the files into the library and the specs: a consumer pays only for the library.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT" || exit 2
TRACE="$(mktemp -d)"
trap 'rm -rf "$TRACE"' EXIT

rm -f ./*.tsbuildinfo
npx tsc -p . --noEmit --generateTrace "$TRACE" > /dev/null 2>&1
[ -f "$TRACE/trace.json" ] || { echo 'hot.sh: TypeScript 6 wrote no trace' >&2; exit 2; }
npx --no-install analyze-trace "$TRACE" --forceMillis "${HOT_FORCE_MS:-100}" --skipMillis 50 2>&1 |
  sed 's/\x1b\[[0-9;]*m//g' | grep -E '^(├|└)─|^│  (├|└)─ |^│  │  (├|└)─ ' | cut -c1-200 | head -60
node -e '
const fs = require("fs")
const [trace, root] = process.argv.slice(1)
// TypeScript 6 writes the check of a file as a pair of events: B opens it, and E closes it.
const by = {}, open = []
for (const e of JSON.parse(fs.readFileSync(trace + "/trace.json"))) {
  if (e.name !== "checkSourceFile") continue
  if (e.ph === "B") open.push(e)
  else if (e.ph === "E") { const b = open.pop(); by[b.args.path.replace(root + "/", "")] = (e.ts - b.ts) / 1000 }
}
const spec = (k) => /\.(spec|test)\.ts$/.test(k)
const sum = (xs) => Math.round(xs.reduce((a, [, v]) => a + v, 0))
const all = Object.entries(by)
console.log("CHECK_MS", sum(all), "LIB_MS", sum(all.filter(([k]) => !spec(k))), "SPEC_MS", sum(all.filter(([k]) => spec(k))))
for (const [k, v] of all.sort((a, b) => b[1] - a[1]).slice(0, 15)) console.log(Math.round(v), k)
' "$TRACE" "$ROOT"
