#!/usr/bin/env bash
# The cost that a consumer pays: the project of `scripts/consumer` against the packed tarball, on
# TypeScript 7, with `skipLibCheck` false and then true.
#
#   scripts/prof/consumer.sh            read `dist/` as it stands
#   scripts/prof/consumer.sh --build    run `npm run build` first
#
# The project and the tarball go to a directory outside the repository, as in `scripts/tsc-matrix.sh`.
# With `skipLibCheck` false the consumer also checks the published declaration files.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT" || exit 2
. scripts/packed.sh || exit 2
case "${1:-}" in
  --build) npm run build > /dev/null 2>&1 || { echo 'consumer.sh: the build failed' >&2; exit 2; } ;;
  '') ;;
  *) echo 'usage: consumer.sh [--build]' >&2; exit 2 ;;
esac
[ -f dist/Rotorise.d.ts ] || { echo 'consumer.sh: dist/ is absent; run with --build' >&2; exit 2; }

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
pack_into "$WORK" > /dev/null 2>&1 || { echo 'consumer.sh: npm pack failed' >&2; exit 2; }
cp -R scripts/consumer "$WORK/consumer"
cd "$WORK/consumer" || exit 2
ec=0
for s in false true; do
  sed "s/\"skipLibCheck\": false/\"skipLibCheck\": $s/" "$ROOT/scripts/consumer/tsconfig.json" > tsconfig.json
  node "$ROOT/node_modules/typescript-7/bin/tsc" -p . --extendedDiagnostics --singleThreaded > "$WORK/out.txt" 2>&1 || ec=1
  echo "skipLibCheck=$s instantiations=$(awk '/^Instantiations:/{print $2}' "$WORK/out.txt") check=$(awk '/^Check time/{print $3}' "$WORK/out.txt") files=$(awk '/^Files:/{print $2}' "$WORK/out.txt")"
  grep 'error TS' "$WORK/out.txt" | head -3 | cut -c1-200
done
exit "$ec"
