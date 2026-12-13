#!/usr/bin/env bash
# The type of a selection against the run time of the selection, on random codecs.
#
#   scripts/selection-check.sh                       300 cases of seed 11
#   scripts/selection-check.sh --cases N --seed S    another sample
#
# `scripts/selection-check.mjs` says what a case holds and what the check refuses. The check reads
# `src/` as it stands, so it needs no build. Exit 1 on each disagreement, and 2 where the check cannot start.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT" || exit 2

case "${1:-}" in
  -h|--help) sed -n '2,8p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit 0 ;;
esac

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
# A file of the work directory imports `vitest` and `src/` by the packages of the repository.
ln -s "$ROOT/node_modules" "$WORK/node_modules"
node scripts/selection-check.mjs "$WORK" "$@"
