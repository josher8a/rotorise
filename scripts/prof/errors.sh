#!/usr/bin/env bash
# The text of each refusal that the specs pin: TypeScript 7 checks a copy of the tree where each
# `@ts-expect-error` line is deleted, and the script prints each error line.
#
#   scripts/prof/errors.sh [<tree>] > out.txt     the tree defaults to this repository
#
# Run the script on two trees and compare the outputs with `diff`. A change that keeps each refusal and
# each message prints the same text. The normal check sees only that a refusal occurs, not its text.
# The copy goes to a directory outside the tree, so the script edits no file of the tree.
set -uo pipefail

TREE="$(cd "${1:-$(dirname "${BASH_SOURCE[0]}")/../..}" && pwd)" || exit 2
COPY="$(mktemp -d)"
trap 'rm -f "$COPY/node_modules"; rm -rf "$COPY"' EXIT
(cd "$TREE" && tar c --exclude=./node_modules --exclude=./.git --exclude=./formal --exclude='./*.tsbuildinfo' .) | (cd "$COPY" && tar x)
ln -s "$TREE/node_modules" "$COPY/node_modules"
cd "$COPY" || exit 2
find src \( -name '*.spec.ts' -o -name '*.test.ts' \) ! -name lean.pool.spec.ts -print0 | xargs -0 sed -i.bak '/@ts-expect-error/d'
find src -name '*.bak' -delete
node ./node_modules/typescript-7/bin/tsc --noEmit 2>&1 | grep -v '^$'
exit 0
