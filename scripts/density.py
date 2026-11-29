#!/usr/bin/env python3
"""The density of the tests of a spec: how many rules (rows of the table) each test states.

    scripts/density.py <kills.json> [--table scripts/mutants.tsv] [--root <tree>] [--names]

<kills.json> is the file that `scripts/mutants.sh --kills` writes. A row belongs to the spec that its
check names. A row that the file holds as null is unmeasured: its check is no vitest check, or it ran
no check. An unmeasured row is outside rows, cover and bits. For each spec the script prints:

  rows        the measured rows of the spec
  killers     the tests that fail under at least one row
  cover       the fewest tests that fail under every killed row, by the greedy choice: the test that
              kills most of the rows that are still open, and so on
  density     killed rows / cover: the rules that one test states, on the best set of tests
  idle        the tests of the spec that fail under no row
  survived    the measured rows that no test kills
  unmeasured  the rows that the file holds as null
  xz          the size of the spec file under xz (lzma preset 9, extreme), a computable upper bound of its
              Kolmogorov complexity; the file is read from <tree>, which is the repository by default
  bits        8 * xz / rows: the bits that one rule costs. Lower is denser
  casts       the count of `as never` and `as unknown` in the file: an escape hatch, as in the library

`--names` prints the idle tests. A spec file that does not exist under <tree> is an error.
"""
import json
import lzma
import re
import sys
from pathlib import Path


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
    kills = json.loads(Path(args[0]).read_text())
    every = kills.pop("_tests", {})
    specs = {}
    for line in table.read_text().splitlines():
        field = line.split("\t")
        if len(field) != 5 or field[0] not in kills:
            continue
        found = re.search(r"\S+\.spec\.ts", field[3])
        if found:
            specs.setdefault(found.group(0), []).append(field[0])
    print(f"{'spec':<44} {'rows':>4} {'killers':>7} {'cover':>5} {'density':>7} {'idle':>4} {'survived':>8} {'unmeasured':>10} {'xz':>6} {'bits':>6} {'casts':>5}")
    for spec, rows in sorted(specs.items(), key=lambda item: -len(item[1])):
        path = root / spec
        if not path.is_file():
            print(f"density.py: no spec file {path}", file=sys.stderr)
            return 2
        measured = [row for row in rows if kills[row] is not None]
        by_test = {}
        for row in measured:
            for test in kills[row]:
                by_test.setdefault(test, set()).add(row)
        killed = {row for row in measured if kills[row]}
        left = set(killed)
        cover = 0
        while left:
            best = max(by_test, key=lambda test: len(by_test[test] & left))
            left -= by_test[best]
            cover += 1
        idle = [test for test in every.get(spec, []) if test not in by_test]
        density = len(killed) / cover if cover else 0
        source = path.read_text()
        xz = len(lzma.compress(source.encode(), format=lzma.FORMAT_XZ, preset=9 | lzma.PRESET_EXTREME))
        casts = len(re.findall(r"\bas (?:never|unknown)\b", source))
        bits = 8 * xz / len(measured) if measured else 0
        print(f"{spec:<44} {len(measured):>4} {len(by_test):>7} {cover:>5} {density:>7.2f} {len(idle):>4} {len(measured) - len(killed):>8} {len(rows) - len(measured):>10} {xz:>6} {bits:>6.0f} {casts:>5}")
        if names:
            for test in idle:
                print(f"    idle: {test}")
    return 0


sys.exit(main(sys.argv))
