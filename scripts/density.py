#!/usr/bin/env python3
"""The density of the tests of a spec and of a keystone folder: how many rules (rows of the table) each test states.

    scripts/density.py <kills.json> [--table scripts/mutants.tsv] [--root <tree>] [--names]

<kills.json> is the file that `scripts/mutants.sh --kills` writes. A rule belongs to the keystone, and a test
of any spec of the keystone may state the rule. So a row belongs to each spec that holds a test in the kill set of
the row, and to the spec that its check names. A check that names a folder, as `npx vitest --run src/codec/spec/key`,
names no spec: the row belongs to the specs whose tests kill it. A row that the file holds as null is unmeasured:
its check is no vitest check, or it ran no check. An unmeasured row is outside rows, cover and bits.
A test is `<spec path> > <full name>`, so two specs that hold one title hold two tests.

The first table has one line for each spec, and the second table has one line for each folder of the specs.
A folder line counts each row one time, however many specs kill the row. For each line the script prints:

  rows        the measured rows of the spec or of the folder
  killers     the tests that fail under at least one row
  cover       the fewest tests that fail under every killed row, by the greedy choice: the test that
              kills most of the rows that are still open, and so on
  density     killed rows / cover: the rules that one test states, on the best set of tests
  idle        the tests that fail under no row, and that assert at run time
  type        the tests that fail under no row, and that assert the type only: the body holds no `expect(` call, but for
              a weak one in a test with type content: `toBeTypeOf('function')`, `toBe('function')`,
              `not.toBeInstanceOf(CodecError)` and `toHaveLength(n)`.
              No row can kill such a test, because a row changes the run time and not the type
  survived    the rows that the spec or the folder is named for, and that none of its tests kills
  unmeasured  the rows that the file holds as null
  helper      on a folder line: the xz size of the helpers of the keystone, apart from the specs. A helper is a file
              of the folder that is no spec, or a file that a spec of the folder imports and that sits under a
              `spec` directory or is named `testing`, `fixtures` or `helpers`. The script lists each helper.
              Content that moves into a helper leaves the size of the specs and enters this column
  xz          the size of the spec file under xz (lzma preset 9, extreme), a computable upper bound of its
              Kolmogorov complexity; the file is read from <tree>, which is the repository by default.
              A folder line takes the files of the folder together
  bits        8 * xz / rows: the bits that one rule costs. Lower is denser. A folder line adds the helper bytes
  casts       the count of `as never` and `as unknown` in the files: an escape hatch, as in the library

`--names` prints the idle tests. A spec file that does not exist under <tree> is an error.
"""
import json
import lzma
import re
import sys
from pathlib import Path, PurePosixPath


def xz_size(source):
    return len(lzma.compress(source.encode(), format=lzma.FORMAT_XZ, preset=9 | lzma.PRESET_EXTREME))


def type_only(source):
    """The titles of the tests of a spec whose body holds no run-time assertion."""
    lines = source.split("\n")
    titles = set()
    for at, line in enumerate(lines):
        found = re.match(r"(\s*)it\((['`\"])(.*?)\2", line)
        if not found:
            continue
        end = at
        while end < len(lines) and lines[end] != found.group(1) + "})":
            end += 1
        body = "\n".join(lines[at : end + 1])
        # a test with type content asserts nothing at run time through a thunk that is never called, a type of `function`,
        # a result that is no `CodecError`, or a length
        if re.search(r"ts-expect-error|expectTypeOf|satisfies", body):
            for weak in (r"\.toBeTypeOf\('function'\)", r"\.toBe\('function'\)", r"\.not\.toBeInstanceOf\(CodecError\)", r"\.toHaveLength\(\d+\)"):
                body = re.sub(r"expect\((?:[^()]|\([^()]*\))*\)" + weak, "", body)
        if not re.search(r"\bexpect\(", body):
            titles.add(found.group(3))
    return titles


def helpers_of(root, folder, files):
    """The test helpers of a keystone folder: a file of the folder that is no spec, and a file outside the folder
    that a spec of the folder imports and that is a test helper (under a `spec` directory, or named `testing`,
    `fixtures` or `helpers`)."""
    found = {path for path in (root / folder).glob("*.ts") if not re.search(r"\.(spec|test)\.ts$", path.name)}
    for spec in files:
        base = (root / spec).parent
        for target in re.findall(r"""(?:from|import)\s+['"](\.[^'"]*)['"]""", (root / spec).read_text()):
            for candidate in (base / (target + ".ts"), base / target / "index.ts"):
                resolved = candidate.resolve()
                if resolved.is_file() and (
                    re.search(r"(^|/)(testing|fixtures?|helpers?)\.ts$", resolved.as_posix())
                    or "/spec/" in resolved.as_posix()
                ):
                    found.add(resolved)
    return sorted(found)


def is_type(test, spec_titles):
    return any(test.endswith(title) for title in spec_titles.get(test.split(" > ", 1)[0], ()))


def stats(rows, kills, tests_of, named_here):
    """rows: the measured ids. tests_of: the tests of the line. Returns the measures of one line."""
    by_test = {}
    for row in rows:
        for test in kills[row]:
            if test in tests_of:
                by_test.setdefault(test, set()).add(row)
    killed = {row for row in rows if any(test in tests_of for test in kills[row])}
    left = set(killed)
    cover = 0
    while left:
        best = max(by_test, key=lambda test: len(by_test[test] & left))
        left -= by_test[best]
        cover += 1
    idle = [test for test in sorted(tests_of) if test not in by_test]
    survived = [row for row in rows if row in named_here and row not in killed]
    return by_test, killed, cover, idle, survived


def main(argv):
    names = "--names" in argv
    root = Path(__file__).resolve().parent.parent
    table = Path(__file__).with_name("mutants.tsv")
    args = [arg for arg in argv[1:] if arg != "--names"]
    for flag in ("--table", "--root"):
        if flag in args:
            at = args.index(flag)
            value = Path(args[at + 1])
            table, root = (value, root) if flag == "--table" else (table, value)
            del args[at : at + 2]
    if len(args) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    root = root.resolve()
    kills = json.loads(Path(args[0]).read_text())
    every = kills.pop("_tests", {})
    named = {}
    folder_named = {}
    unmeasured = {}
    for line in table.read_text().splitlines():
        field = line.split("\t")
        if len(field) != 5 or field[0] not in kills:
            continue
        found = re.search(r"\S+\.spec\.ts", field[3])
        if found:
            named.setdefault(found.group(0), set()).add(field[0])
            folder = str(PurePosixPath(found.group(0)).parent)
        else:
            found = re.search(r"npx vitest --run (\S+)", field[3])
            if not found:
                continue
            folder = found.group(1).rstrip("/")
        folder_named.setdefault(folder, set()).add(field[0])
    rows_of = {row for row in kills}
    measured = {row for row in rows_of if kills[row] is not None}
    killer_specs = {}
    for row in measured:
        for test in kills[row]:
            if test.startswith("FILE:"):
                killer_specs.setdefault(row, set()).add(test[5:])
            else:
                killer_specs.setdefault(row, set()).add(test.split(" > ", 1)[0])
    specs = set(named) | {spec for specs in killer_specs.values() for spec in specs}
    in_table = set().union(*folder_named.values()) if folder_named else set()
    specs = {spec for spec in specs if any(row in in_table for row in measured)}
    print(f"{'spec':<44} {'rows':>4} {'killers':>7} {'cover':>5} {'density':>7} {'idle':>4} {'type':>4} {'survived':>8} {'unmeasured':>10} {'xz':>6} {'bits':>6} {'casts':>5}")
    lines = []
    for spec in sorted(specs):
        path = root / spec
        if not path.is_file():
            print(f"density.py: no spec file {path}", file=sys.stderr)
            return 2
        mine = {row for row in measured if row in in_table and (spec in killer_specs.get(row, ()) or row in named.get(spec, ()))}
        tests_of = set(every.get(spec, []))
        rows = sorted(mine)
        by_test, killed, cover, idle, survived = stats(rows, kills, tests_of, named.get(spec, set()))
        source = path.read_text()
        titles = {spec: type_only(source)}
        typed = [test for test in idle if is_type(test, titles)]
        idle = [test for test in idle if test not in typed]
        xz = xz_size(source)
        casts = len(re.findall(r"\bas (?:never|unknown)\b", source))
        lines.append((spec, len(rows), len(by_test), cover, len(killed) / cover if cover else 0, idle, typed, len(survived), 0, xz, 8 * xz / len(rows) if rows else 0, casts))
    for line in sorted(lines, key=lambda item: -item[1]):
        print(f"{line[0]:<44} {line[1]:>4} {line[2]:>7} {line[3]:>5} {line[4]:>7.2f} {len(line[5]):>4} {len(line[6]):>4} {line[7]:>8} {line[8]:>10} {line[9]:>6} {line[10]:>6.0f} {line[11]:>5}")
        if names:
            for test in line[5]:
                print(f"    idle: {test}")
    print()
    print(f"{'folder':<44} {'rows':>4} {'killers':>7} {'cover':>5} {'density':>7} {'idle':>4} {'type':>4} {'survived':>8} {'unmeasured':>10} {'xz':>6} {'helper':>6} {'bits':>6} {'casts':>5}")
    folders = sorted({str(PurePosixPath(spec).parent) for spec in specs} | set(folder_named))
    for folder in folders:
        files = sorted(spec for spec in every if str(PurePosixPath(spec).parent) == folder)
        rows = sorted(row for row in measured if row in in_table and (row in folder_named.get(folder, ()) or any(spec in files for spec in killer_specs.get(row, ()))))
        tests_of = {test for spec in files for test in every[spec]}
        by_test, killed, cover, idle, survived = stats(rows, kills, tests_of, folder_named.get(folder, set()))
        source = ""
        titles = {}
        for spec in files:
            path = root / spec
            if not path.is_file():
                print(f"density.py: no spec file {path}", file=sys.stderr)
                return 2
            source += path.read_text()
            titles[spec] = type_only(path.read_text())
        typed = [test for test in idle if is_type(test, titles)]
        idle = [test for test in idle if test not in typed]
        xz = xz_size(source)
        helper = xz_size("".join(path.read_text() for path in helpers_of(root, folder, files)))
        casts = len(re.findall(r"\bas (?:never|unknown)\b", source))
        unmeasured = len([row for row in folder_named.get(folder, ()) if kills.get(row, 0) is None])
        print(f"{folder + '/':<44} {len(rows):>4} {len(by_test):>7} {cover:>5} {len(killed) / cover if cover else 0:>7.2f} {len(idle):>4} {len(typed):>4} {len(survived):>8} {unmeasured:>10} {xz:>6} {helper:>6} {8 * (xz + helper) / len(rows) if rows else 0:>6.0f} {casts:>5}")
        for path in helpers_of(root, folder, files):
            print(f"    helper: {path.relative_to(root)}")
        if names:
            for test in idle:
                print(f"    idle: {test}")
    return 0


sys.exit(main(sys.argv))
