#!/usr/bin/env bash
# The contract of `scripts/mutants.sh`, on a small tree that this script writes: each outcome of a
# row prints its word and gives its exit, a selection of no row is an error, and a directory with a
# `.git` is refused. Exit 0 where each probe holds.
set -uo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RUNNER="$HERE/mutants.sh"

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/tree"
printf 'alpha\n' > "$WORK/tree/a.txt"
printf 'beta\n' > "$WORK/tree/b.txt"

# One row of a table: the id, the file, the expression, the check, the text, separated by a tab.
CHECK='grep -q alpha a.txt || { echo "alpha is gone"; exit 1; }'
row() { printf '%s\t%s\t%s\t%s\t%s\n' "$@"; }
row died   a.txt 's/alpha/gamma/' "$CHECK" 'alpha is gone'  > "$WORK/died.tsv"
row noop   a.txt 's/zzz/yyy/'     "$CHECK" 'alpha is gone'  > "$WORK/noop.tsv"
row wrong  a.txt 's/alpha/gamma/' "$CHECK" 'other words'    > "$WORK/wrong.tsv"
row alive  a.txt 's/alpha/gamma/' 'true'   'alpha is gone'  > "$WORK/alive.tsv"
{ row died a.txt 's/alpha/gamma/' "$CHECK" 'alpha is gone'
  row other b.txt 's/beta/gamma/' 'grep -q beta b.txt || { echo "beta is gone"; exit 1; }' 'beta is gone'
} > "$WORK/two.tsv"

failed=0
# probe <name> <the exit that the run must give> <a word that the output must hold> <arguments of the runner>
probe() {
  local name="$1" want="$2" word="$3"
  shift 3
  local out ec
  out=$("$RUNNER" "$@" 2>&1)
  ec=$?
  if [ "$ec" -eq "$want" ] && printf '%s\n' "$out" | grep -qF -- "$word"; then
    printf 'PASS  %s\n' "$name"
  else
    printf 'FAIL  %s\n' "$name"
    printf '      | exit %s, want %s, and the word `%s`\n' "$ec" "$want" "$word"
    printf '%s\n' "$out" | sed 's/^/      | /' | head -8
    failed=1
  fi
}

probe 'a row that dies gives DIED and exit 0'                  0 'DIED' "$WORK/tree" --table "$WORK/died.tsv"
probe 'a row that changes nothing gives NOOP, and the run fails' 1 'NOOP' "$WORK/tree" --table "$WORK/noop.tsv"
probe 'a wrong text gives WRONG_DEATH, and the run fails'       1 'WRONG_DEATH' "$WORK/tree" --table "$WORK/wrong.tsv"
probe 'a check that passes gives SURVIVED, and the run fails'   1 'SURVIVED' "$WORK/tree" --table "$WORK/alive.tsv"
probe 'a selection of no row is an error'                       2 'holds no row' "$WORK/tree" --table "$WORK/died.tsv" --files nothing.txt
probe 'a selection by file runs that row only'                  0 'selected=1 ' "$WORK/tree" --table "$WORK/two.tsv" --files b.txt
# The seeded table: one row of each outcome, a failing control, and a slow first row, so that the rows
# finish in another order than the table. The output of N workers must equal the output of one.
printf 'gamma\n' > "$WORK/tree/c.txt"
SLOW='sleep 1; grep -q alpha a.txt || { echo "alpha is gone"; exit 1; }'
BETA='grep -q beta b.txt || { echo "beta is gone"; exit 1; }'
GAMMA='grep -q gamma c.txt || { echo "gamma is gone"; exit 1; }'
FAILING='echo "control output"; grep -q nothere a.txt'
{ row slow_died a.txt 's/alpha/zzz/' "$SLOW" 'alpha is gone'
  row fast_died b.txt 's/beta/zzz/' "$BETA" 'beta is gone'
  row survived c.txt 's/gamma/zzz/' 'true' 'gamma is gone'
  row noop c.txt 's/nomatch/x/' "$GAMMA" 'gamma is gone'
  row wrong_death c.txt 's/gamma/zzz/' "$GAMMA" 'other words'
  row invalid_no_file nofile.txt 's/a/b/' "$GAMMA" 'gamma is gone'
  row invalid_bad_expression c.txt 's/(/x/' "$GAMMA" 'gamma is gone'
  row invalid_failing_control c.txt 's/gamma/zzz/' "$FAILING" 'x'
  row invalid_failing_control_again b.txt 's/beta/zzz/' "$FAILING" 'x'
  row died_after b.txt 's/beta/yyy/' "$BETA" 'beta is gone'
} > "$WORK/seeded.tsv"
seeded() { "$RUNNER" "$WORK/tree" --table "$WORK/seeded.tsv" "$@" 2>&1; echo "exit=$?"; }
one=$(seeded)
for word in 'DIED         slow_died' 'SURVIVED     survived' 'NOOP         noop' 'WRONG_DEATH  wrong_death' \
  'INVALID      invalid_no_file' 'INVALID      invalid_bad_expression' 'INVALID      invalid_failing_control:' \
  'CONTROL FAIL' 'MUTANTS selected=10 died=3 survived=1 noop=1 wrong_death=1 invalid=4' 'exit=1'; do
  if printf '%s\n' "$one" | grep -qF -- "$word"; then
    printf 'PASS  the seeded table gives the word `%s`\n' "$word"
  else
    printf 'FAIL  the seeded table gives the word `%s`\n' "$word"; failed=1
  fi
done
for jobs in 1 3 3; do
  if [ "$(seeded --jobs "$jobs")" = "$one" ]; then
    printf 'PASS  the output at --jobs %s equals the output at the default\n' "$jobs"
  else
    printf 'FAIL  the output at --jobs %s equals the output at the default\n' "$jobs"; failed=1
  fi
done
row killed a.txt 's/alpha/gamma/' 'grep -q alpha a.txt || kill -9 $$' 'alpha is gone' > "$WORK/killed.tsv"
probe 'a check killed with exit 137 gives INVALID with the cause, and the run fails' 1 'exit 137, the check was killed, memory' "$WORK/tree" --table "$WORK/killed.tsv"
probe '--help prints the header to its end, memory line included' 0 'times 5 GB of free memory' --help
probe 'a --jobs of 0 is refused'                                2 'positive number' "$WORK/tree" --table "$WORK/died.tsv" --jobs 0
probe 'a --jobs that is no number is refused'                   2 'positive number' "$WORK/tree" --table "$WORK/died.tsv" --jobs many
# --noop-only runs no check and no control: it names the rows that change nothing, and the rows that cannot run.
noop_out=$("$RUNNER" "$WORK/tree" --table "$WORK/seeded.tsv" --noop-only 2>&1; echo "exit=$?")
for word in 'NOOP         noop' 'INVALID      invalid_no_file' 'INVALID      invalid_bad_expression' \
  'NOOP-ONLY selected=10 noop=1 invalid=2' 'exit=1'; do
  if printf '%s\n' "$noop_out" | grep -qF -- "$word"; then
    printf 'PASS  --noop-only gives the word `%s`\n' "$word"
  else
    printf 'FAIL  --noop-only gives the word `%s`\n' "$word"; failed=1
  fi
done
for word in 'DIED' 'SURVIVED' 'CONTROL' 'WRONG_DEATH'; do
  if printf '%s\n' "$noop_out" | grep -qF -- "$word"; then
    printf 'FAIL  --noop-only gives no word `%s`, because it runs no check\n' "$word"; failed=1
  else
    printf 'PASS  --noop-only gives no word `%s`, because it runs no check\n' "$word"
  fi
done
probe '--noop-only on rows that change something gives exit 0'  0 'NOOP-ONLY selected=1 noop=0 invalid=0' "$WORK/tree" --table "$WORK/died.tsv" --noop-only
# --kills writes, for a row whose check is `npx vitest`, the full names of the failing tests, and the names of all
# the tests under `_tests`. A stub of `npx` stands for vitest: it reads `a.txt` and writes a JSON report.
mkdir -p "$WORK/bin"
cat > "$WORK/bin/npx" <<'STUB'
#!/usr/bin/env bash
out=""
for arg in "$@"; do case "$arg" in --outputFile.json=*) out="${arg#--outputFile.json=}" ;; esac; done
status=passed; ec=0
if ! grep -q alpha a.txt; then status=failed; ec=1; echo "alpha is gone"; fi
printf '{"testResults":[{"name":"/x/src/a.spec.ts","status":"%s","assertionResults":[{"fullName":"suite keeps alpha","status":"%s"},{"fullName":"suite keeps beta","status":"passed"}]}]}\n' "$status" "$status" > "$out"
exit $ec
STUB
chmod +x "$WORK/bin/npx"
row kills a.txt 's/alpha/gamma/' 'npx vitest --run src/a.spec.ts' 'alpha is gone' > "$WORK/kills.tsv"
PATH="$WORK/bin:$PATH" "$RUNNER" "$WORK/tree" --table "$WORK/kills.tsv" --kills "$WORK/kills.json" > "$WORK/kills.out" 2>&1
if grep -q 'DIED         kills' "$WORK/kills.out" && python3 -I -c '
import json, sys
got = json.load(open(sys.argv[1]))
assert got["kills"] == ["src/a.spec.ts > suite keeps alpha"], got
assert got["_tests"] == {"src/a.spec.ts": ["src/a.spec.ts > suite keeps alpha", "src/a.spec.ts > suite keeps beta"]}, got' "$WORK/kills.json"; then
  printf 'PASS  --kills names the failing tests of a row and the tests of its spec\n'
else
  printf 'FAIL  --kills names the failing tests of a row and the tests of its spec\n'; sed 's/^/      | /' "$WORK/kills.out" | head -8; failed=1
fi
# A report that cannot be read is no empty list: the row prints the cause as UNMEASURED, holds null, and the run exits 1.
mkdir -p "$WORK/bin2"
printf '#!/usr/bin/env bash\nfor arg in "$@"; do case "$arg" in --outputFile.json=*) printf "not json" > "${arg#--outputFile.json=}" ;; esac; done\ngrep -q alpha a.txt || { echo "alpha is gone"; exit 1; }\n' > "$WORK/bin2/npx"
chmod +x "$WORK/bin2/npx"
row broken a.txt 's/alpha/gamma/' 'npx vitest --run src/a.spec.ts' 'alpha is gone' > "$WORK/broken.tsv"
PATH="$WORK/bin2:$PATH" "$RUNNER" "$WORK/tree" --table "$WORK/broken.tsv" --kills "$WORK/broken.json" > "$WORK/broken.out" 2>&1
broken_exit=$?
if [ "$broken_exit" -eq 1 ] && grep -q 'UNMEASURED   broken: no readable vitest report' "$WORK/broken.out" \
  && python3 -I -c '
import json, sys
got = json.load(open(sys.argv[1]))
assert got["broken"] is None, got' "$WORK/broken.json"; then
  printf 'PASS  --kills prints UNMEASURED with the cause for a report that cannot be read, holds null, and exits 1\n'
else
  printf 'FAIL  --kills prints UNMEASURED with the cause for a report that cannot be read, holds null, and exits 1\n'; sed 's/^/      | /' "$WORK/broken.out" | head -8; failed=1
fi
# A check that is no vitest check is unmeasured and holds null: it is no survivor, and the run still exits 0 where the row died.
"$RUNNER" "$WORK/tree" --table "$WORK/died.tsv" --kills "$WORK/plain.json" > "$WORK/plain.out" 2>&1
plain_exit=$?
if [ "$plain_exit" -eq 0 ] && python3 -I -c '
import json, sys
got = json.load(open(sys.argv[1]))
assert got["died"] is None, got' "$WORK/plain.json"; then
  printf 'PASS  --kills holds null for a row whose check is no vitest check\n'
else
  printf 'FAIL  --kills holds null for a row whose check is no vitest check\n'; sed 's/^/      | /' "$WORK/plain.out" | head -8; failed=1
fi
# density.py: a row that tests of two specs kill belongs to both specs, even where the two tests hold one title, and counts one time in the folder
# of the two specs, and a file of the folder that is no spec is a helper of the keystone, and a row that names a folder belongs to the specs that kill it.
mkdir -p "$WORK/dens/src/k"
printf 'a\n' > "$WORK/dens/src/k/a.spec.ts"
printf 'b\n' > "$WORK/dens/src/k/b.spec.ts"
printf 'export const c = 1\n' > "$WORK/dens/src/k/fixtures.ts"
row both a.txt 's/alpha/gamma/' 'npx vitest --run src/k' 'alpha is gone' > "$WORK/dens/table.tsv"
printf '{"both": ["src/k/a.spec.ts > s alpha", "src/k/b.spec.ts > s alpha"], "_tests": {"src/k/a.spec.ts": ["src/k/a.spec.ts > s alpha", "src/k/a.spec.ts > s other"], "src/k/b.spec.ts": ["src/k/b.spec.ts > s alpha"]}}\n' > "$WORK/dens/kills.json"
if python3 -I "$HERE/density.py" "$WORK/dens/kills.json" --table "$WORK/dens/table.tsv" --root "$WORK/dens" > "$WORK/dens/out.txt" 2>&1 \
  && python3 -I -c '
import re, sys
lines = open(sys.argv[1]).read().splitlines()
rows = {line.split()[0]: int(line.split()[1]) for line in lines if re.match(r"src/k", line)}
assert rows == {"src/k/a.spec.ts": 1, "src/k/b.spec.ts": 1, "src/k/": 1}, (rows, lines)
assert "    helper: src/k/fixtures.ts" in lines, lines' "$WORK/dens/out.txt"; then
  printf 'PASS  density.py counts a row in each spec that kills it, and one time in the folder\n'
else
  printf 'FAIL  density.py counts a row in each spec that kills it, and one time in the folder\n'; sed 's/^/      | /' "$WORK/dens/out.txt" | head -8; failed=1
fi
mkdir "$WORK/tree/.git"
probe 'a directory that holds .git is refused'                  2 'holds .git' "$WORK/tree" --table "$WORK/died.tsv"
exit "$failed"
