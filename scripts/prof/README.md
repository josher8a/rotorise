# The cost of the type layer

These scripts measure what a check of the types costs, and where the cost sits. Run each script from
any directory. Run the scripts in the CI container on a copy of the tree, so two figures compare.

| question | command | oracle |
| --- | --- | --- |
| What does one check of the project cost? | `scripts/prof/time.sh [tsconfig.json]` | TypeScript 7, cold, single threaded: check time and instantiations |
| Which file, and which stack, takes the time? | `scripts/prof/hot.sh` | a trace of TypeScript 6, read by `analyze-trace` |
| What does one block of user code cost? | `scripts/prof/block.sh <probe.ts>` | TypeScript 7 on the probe against an empty program, and the types of each alias from a trace of TypeScript 6 |
| What does a consumer of the tarball pay? | `scripts/prof/consumer.sh --build` | TypeScript 7 on `scripts/consumer`, with `skipLibCheck` false and true |
| Does a change keep each type? | `node scripts/prof/semdump.mjs <tree> <out> [Alias,...]` on two trees, then `diff` | the printed types of TypeScript 7 |
| Does a change keep the text of each refusal? | `scripts/prof/errors.sh [<tree>]` on two trees, then `diff` | TypeScript 7 with each `@ts-expect-error` deleted |
| Does the pass hold each check of the table in `CLAUDE.md`? | `scripts/prof/battery.sh [--mutants <file,file>]` | each check but the Lean gate |

## Laws of the measurement

- The count is not the time. A change that removes few instantiations can remove most of the check
  time. Rank a change by the check time of `time.sh`, and use the count as a second figure.
- Measure cold. The root project is composite, and a warm run checks only the changed files, so the
  count of a warm run is partial. `time.sh` deletes each `*.tsbuildinfo` first.
- `analyze-trace` fails in the hot stacks of a trace of TypeScript 7. `hot.sh` traces TypeScript 6,
  and `time.sh` confirms a fix on TypeScript 7.
- A consumer pays for the library files and the declaration files, not for the specs. `hot.sh`
  prints the library time and the spec time apart.

## Blind spots

- `semdump.mjs` sees the type of a variable declaration, of an `attest(x)` argument, and of a
  concrete reference to a named alias. A type that none of these reaches, and a change that keeps the
  printed text, are invisible to the dump.
- A strip that keeps each type and each refusal text can still delete a rule that no input of the
  program reaches. Delete a part only with an argument from the structure of the type, or with a
  probe input built to reach the branch.
