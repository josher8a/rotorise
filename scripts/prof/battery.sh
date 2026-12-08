#!/usr/bin/env bash
# The checks that a pass of the cost arc runs before a commit, in one run. Each check prints one line
# `NAME=<exit>`, and the script prints `BATTERY=<n failed>` at the end.
#
#   scripts/prof/battery.sh                         each check but the mutant rows of a file
#   scripts/prof/battery.sh --mutants <file,file>   also the rows of `scripts/mutants.tsv` for the files
#
# The checks are the checks of the table in `CLAUDE.md`, but the Lean gate: the formatter, the type
# checker, the `infer` guard, the suite, the no-op mode of the mutant table, the published name set,
# the README samples, the declaration emit, and the consumer matrix. The suite line also prints each
# attest pin that measures above or below its limit. The mutant table runs on a copy without `.git`,
# which `scripts/mutants.sh` requires.
# The `--build` checks run `npm run build`, which writes `dist/`.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT" || exit 2
export NPM_CONFIG_UPDATE_NOTIFIER=false
MUT_FILES=''
case "${1:-}" in
  --mutants) MUT_FILES="${2:?usage: battery.sh [--mutants <file,file>]}" ;;
  '') ;;
  *) echo 'usage: battery.sh [--mutants <file,file>]' >&2; exit 2 ;;
esac
OUT="$(mktemp -d)"
trap 'rm -f "$OUT/mt/node_modules"; rm -rf "$OUT"' EXIT
failed=0
run() { # $1 = name, then the command
  local name=$1; shift
  "$@" > "$OUT/$name.txt" 2>&1
  local ec=$?
  echo "$name=$ec"
  [ "$ec" -eq 0 ] || { failed=$((failed + 1)); grep -E 'error|FAIL|SURVIV|WRONG|NOOP|INVALID' "$OUT/$name.txt" | head -5 | cut -c1-200; }
}

run FORMAT_CI npx biome ci --error-on-warnings ./src
rm -f ./*.tsbuildinfo
run TSC node ./node_modules/typescript-7/bin/tsc --noEmit
run SHADOW node scripts/infer-shadow.mjs
run VITEST npx vitest --run
grep -E 'Tests ' "$OUT/VITEST.txt" | head -2
grep -aE 'measures (more|less)|under the pin' "$OUT/VITEST.txt" | head -3
mkdir "$OUT/mt"
tar c --exclude=./node_modules --exclude=./.git --exclude=./formal/.lake . | (cd "$OUT/mt" && tar x)
ln -s "$ROOT/node_modules" "$OUT/mt/node_modules"
run MUT_NOOP bash scripts/mutants.sh "$OUT/mt" --noop-only
if [ -n "$MUT_FILES" ]; then
  run MUTANTS bash scripts/mutants.sh "$OUT/mt" --files "$MUT_FILES" --jobs 3
  grep -E '^MUTANTS' "$OUT/MUTANTS.txt"
fi
run SURFACE bash scripts/surface-names.sh --build
run README bash scripts/readme-check.sh --build
run EMIT bash scripts/emit-check.sh --build
run MATRIX bash scripts/tsc-matrix.sh --build
grep -E '^(PASS|FAIL)  typescript' "$OUT/MATRIX.txt"
echo "BATTERY=$failed"
[ "$failed" -eq 0 ]
