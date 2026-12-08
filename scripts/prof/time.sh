#!/usr/bin/env bash
# The cost of one check of the project on TypeScript 7: the check time and the instantiation count.
#
#   scripts/prof/time.sh                  the project of the root `tsconfig.json`
#   scripts/prof/time.sh <tsconfig.json>  another project
#
# The run is cold: the script deletes each `*.tsbuildinfo` of the root first. The root project is
# composite, so a warm run checks only the changed files, and its count is partial. The run is
# single threaded, so the check time of two runs compares. The count is a weak proxy of the time:
# measure the time before you rank a change by the count.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT" || exit 2
PROJECT="${1:-tsconfig.json}"
OUT="$(mktemp)"
trap 'rm -f "$OUT"' EXIT

rm -f ./*.tsbuildinfo
node ./node_modules/typescript-7/bin/tsc -p "$PROJECT" --noEmit --extendedDiagnostics --singleThreaded > "$OUT" 2>&1
ec=$?
printf 'tsc7=%s instantiations=%s types=%s check=%s total=%s\n' "$ec" \
  "$(awk '/^Instantiations:/{print $2}' "$OUT")" "$(awk '/^Types:/{print $2}' "$OUT")" \
  "$(awk '/^Check time/{print $3}' "$OUT")" "$(awk '/^Total time/{print $3}' "$OUT")"
grep 'error TS' "$OUT" | head -3 | cut -c1-200
exit "$ec"
