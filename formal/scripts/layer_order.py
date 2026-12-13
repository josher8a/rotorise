#!/usr/bin/env python3
"""Check that each import follows the order of the layers, on both sides of the bridge.

The check reads two trees. The Lean side is `Calculus/`. The host side is `src/`, without the
spec files and the test files. Each side has its own rule, and each rule is below.

THE RULE FOR THE LEAN SIDE

Each folder under `Calculus/` is a layer. An import against the order of the layers is a
coupling: the lower layer then depends on a fact of the higher layer. The build does not
see a coupling, because the build only needs a graph without a cycle. This check refuses
the import that goes against the order:

  * `Alg/` and `Lang/` are generic. A generic module imports no module of `Dynamo/`,
    `JSON/` or `Bridge/`.
  * `Alg/` is below `Lang/`. A module of `Alg/` imports no module of `Lang/`.
  * `JSON/` and `Dynamo/` are two universes. A universe imports no module of the other.
  * Inside `Dynamo/`, the order is the root, then `Alg/`, then `Lang/`, then `Analysis/`,
    then `Witness/`. A module imports no module of a higher folder.
  * `Bridge/` is the host bridge. Only `Bridge/` and `Axioms.lean` import a module of
    `Bridge/`.

A module in a folder that this check does not know fails. Give a new folder its place in
the order here before the folder holds a module.

THE RULE FOR THE HOST SIDE

`HOST_ORDER` lists the rows of `src/` from the lowest to the highest. A row is one file, or a
group of files. A file imports no file of a higher row. An `import type` counts, because a type
that a lower file takes from a higher file is a coupling that the erased import hides. The list
also names the layer of the model that each row projects, so a reader sees which fact each row
owns. The order is an order on the condensation of the import graph: the imports between rows
have no cycle, and a cycle of imports lies inside one group only. A group is a tuple of files
that import each other, and the second column of its row gives the reason that the files are one
knot. The imports inside a group are free. A group whose files are not strongly connected by the
imports that this check reads fails, and the message names each file that no cycle reaches, so a
group cannot hide an order that exists. A file of `src/` that the list does not name fails. Give a new file its place in the list before the file holds code. A line names each
module of the model by its path under `Calculus/`. A path that is no file fails, so a line holds
no pattern, and a line that names a renamed module fails.

WHAT THIS CHECKS, AND WHAT IT CANNOT

The check reads the import header of each `.lean` file under `Calculus/`. The root
`Calculus.lean` imports every module and is no layer, so the check does not read it. An
import of a module outside `Calculus` (Mathlib, Batteries) is not a layer, and passes.

The check sees the direct import only. A declaration that a module cites through a
transitive import is invisible here. Remove the direct import and build to find that
citation.

On the host side the check reads the `import`, the bare `import './x'` and the `export ... from` statements of each file,
after it removes the comments. It sees a relative specifier only. It does not read the
spec files, and it does not read a type that a file names through `import('...')`.

USAGE

    layer_order.py [FORMAL_DIR]

`FORMAL_DIR` holds the folder `Calculus/`. The default is the parent of this script's folder.
The folder `src/` is the sibling of `FORMAL_DIR`.
The exit code is 1 when an import goes against the order, and 0 otherwise.
"""

import glob
import os
import re
import sys

# The files of `src/`, from the lowest to the highest, each with the layer of the model that it
# projects. "none" names a file that no layer of the model states.
HOST_ORDER = [
    ("utils.d.ts", "none: general type utilities"),
    ("codec/result.ts", "none: the failure value that both directions of a codec are written in"),
    ("codec/standard.ts", "none: the types of the Standard Schema"),
    ("codec/attribute.ts", "Dynamo/Domain.lean and Dynamo/Lang/Store.lean: the carrier and the store"),
    ("codec/value.ts", "Dynamo/Domain.lean and Dynamo/AttrEq.lean: the value side, under the pair"),
    ("codec/term.ts", "Dynamo/Lang/Term.lean and Dynamo/Lang/Scope.lean: the term language"),
    ("codec/pathModel.ts", "none: the type-level read of a term, for `at`"),
    ("codec/scoped.ts", "Lang/ScopeDisjoint.lean, Lang/ScopeCompat.lean, Dynamo/Analysis/ScopeDisjoint.lean, Dynamo/Analysis/ScopeCompat.lean and Dynamo/Analysis/ScopePrecondition.lean: the decisions over the graph of a closed codec, and the precondition of a closed clause"),
    ("codec/build.ts", "none: the one place that constructs a codec"),
    ("codec/denote.ts", "Dynamo/Alg/Prisms.lean, Dynamo/Alg/Products.lean, Dynamo/Alg/Objects.lean, Dynamo/Alg/Sums.lean, Dynamo/Alg/Opaque.lean and Dynamo/Lang/Equations.lean: the pair of each constructor, at run time. The model proves the compatibility of the options of a union above the pairs. The host refuses at construction a union that `agrees` does not show compatible, so this file imports `scoped.ts`"),
    ("codec/compile.ts", "none: the compiled read of an item body, which agrees with the pair of `denote.ts` where it answers a value"),
    ("codec/clause.ts", "Lang/ScopePath.lean and Dynamo/Analysis/ScopePath.lean: the clause `φ` of `narrowC`, a closed codec, and the opening of a pattern"),
    ("codec/frontier.ts", "Lang/CodecPath.lean, Lang/ScopePath.lean and Dynamo/Analysis/ScopePath.lean: the segment of a path, and the frontier along a path"),
    ("codec/capabilities.ts", "none: the codec of a term, with the capabilities that the term decides: the literal call, `.set()`, `.spec` and `.rest`"),
    ("codec/adapters.ts", "Alg/Combinators.lean and Dynamo/Lang/Scope.lean: `Codec.adapt` for `held` and `Codec.extendRead` for `legacy`, with the refusals of an adapter, as the term `Term.held`"),
    ("codec/derivedItem.ts", "Lang/Universe.lean and Dynamo/Lang/ScopeHeldSet.lean: `HObject` and `HUnion`, the held set of an object and of a union, as a decoded type"),
    ("codec/products.ts", "Dynamo/Alg/Products.lean and Dynamo/Lang/Scope.lean: the rules (set), (array) and (list) of the product codecs, with the spread, as the terms `Term.list`, `Term.array` and `Term.tuple`"),
    ("codec/prisms.ts", "Dynamo/Alg/Prisms.lean and Dynamo/Lang/Term.lean: the prism and the ground codec (`literalCodec`) of each scalar term, with `refine` and `fill` over them, as the primitives `Ground` and the predicate `Pred`"),
    ("codec/separation.ts", "Alg/Relations.lean, Alg/Select.lean, Lang/ScopeBelow.lean, Dynamo/Lang/Clause.lean and Dynamo/Analysis/ScopeBelow.lean: `Sub`, the graph inclusion, and `VSub`, the value order, as `below` decides them on terms, with `altsSub` for the literals. `fits` is the containment of the write maps at the host that `extractF` reads, and `Closed.belowAt` at the host is the sound decision of the model that the fit rows check"),
    (
        ("codec/scope.ts", "codec/scopePath.ts", "codec/sums.ts"),
        "Lang/Scope.lean, Dynamo/Lang/Scope.lean, Alg/Combinators.lean, Dynamo/Alg/Sums.lean, Lang/ScopePath.lean and Dynamo/Analysis/ScopePath.lean: a closed codec as one scope, with `ref`, the entries of a scope, and the object and union terms (`scope.ts`); `altCodec`, the first option that acts, for `union` and `discriminatedUnion`, as the term `Term.union` (`sums.ts`); `Rooted.at`, the frames at a path into a closed codec, and `narrowC`, the narrowing by a clause (`scopePath.ts`); and the codec of a bare term that no constructor built. One knot: the item reading of an object or a union carries the path readers in the slot `readSlot`, and the walk of a path rebuilds an item through `item`. The files split one recursive interpreter, so that a bundle takes only the part that it calls",
    ),
    ("codec/opaque.ts", "Dynamo/Alg/Opaque.lean and Dynamo/Lang/Term.lean: `opaque` as the identity codec of the carrier, as an operation of `dynSig`"),
    ("codec/objects.ts", "Dynamo/Alg/Objects.lean and Dynamo/Lang/Scope.lean: `objectCodec` over a field table, with the open block of the rule (record), as the terms `Term.object` and `Term.record`"),
    ("codec/scopeSlice.ts", "Dynamo/Analysis/ScopeSlice.lean: `AltClause.extractC`, the options that a clause describes, and `AltClause.excludeC`, the complement, which partition the options"),
    ("codec/meet.ts", "Alg/Relations.lean: `Codec.meet`, the meet of two codecs, as the codec of the term that the host `meet` builds. The model has no meet of terms"),
    ("codec/spec/slice/meet.testkit.ts", "none: `meetOrdered`, the meet that reads the option as written and the pattern open, which only the specs call"),
    ("codec/spec/shadow.setup.ts", "none: the shadow run of the suite, which compares the compiled read with the pair of `denote.ts` on each read"),
    ("codec/codec.ts", "none: the names that the entries read from `./codec`, re-exported, with no declaration"),
    ("codec/pin.ts", "none: the key paths of a type"),
    ("codec/nativeWrite.ts", "none: the write of a value to the canonical value, which the marshaller `native` and the key writer share"),
    ("codec/native.ts", "none: the marshaller of the SDK, a migration aid outside the model"),
    ("codec/lean/lean.ts", "Bridge/Vectors.lean, Bridge/Rows.lean, Bridge/ScopePaths.lean, Bridge/KeyRows.lean, Bridge/ConditionRows.lean, Bridge/ItemRows.lean and Bridge/UpdateRows.lean: the emitter of the vectors. Each emitted module imports one of these"),
    ("codec/testing.ts", "Dynamo/Alg/Codec.lean and Dynamo/Lang/ScopeSound.lean: the laws, run as checks on a codec that a term gives, where `Closed.sound` proves them"),
    ("codec/lean/alphabet.ts", "none: the caller code that a vector may hold, each adapter and predicate a named generator, so the printed source builds the codec that the pool built. The Lean side binds each one as a variable"),
    ("codec/lean/typeVectors.ts", "none: the type bridge. The file states each decision of the run time to the type checker, and `type_bridge.py` compares the two"),
    ("Rotorise.ts", "Dynamo/Alg/DerivedKey.lean, Dynamo/Alg/DerivedItem.lean, Dynamo/Alg/KeyMatch.lean, Dynamo/Alg/KeyItem.lean, Dynamo/Alg/KeyUpdate.lean and Dynamo/Alg/KeyCondition.lean: the key layer, over the codecs"),
    ("index.ts", "none: the published names of the package, re-exported from `./Rotorise` with no declaration"),
    ("attestPin.ts", "none: the floor of an instantiation pin, which the tests call after each pin of attest"),
]

DYNAMO_ORDER = ["", "Alg", "Lang", "Analysis", "Witness"]


def layer(rel):
    """The layer of a module path relative to `Calculus/`, or None for an unknown folder."""
    parts = rel.split("/")
    if len(parts) == 1:
        return ("axioms",) if parts[0] == "Axioms" else None
    top = parts[0]
    if top in ("Alg", "Lang", "JSON", "Bridge"):
        return (top,)
    if top == "Dynamo":
        sub = parts[1] if len(parts) > 2 else ""
        return ("Dynamo", DYNAMO_ORDER.index(sub)) if sub in DYNAMO_ORDER else None
    return None


def violation(src, dst):
    """The rule that the import of the layer `dst` by the layer `src` breaks, or None."""
    if dst == ("Bridge",) and src not in (("Bridge",), ("axioms",)):
        return "only Bridge/ and Axioms.lean import Bridge/"
    if src in (("Alg",), ("Lang",)) and dst[0] in ("Dynamo", "JSON", "Bridge"):
        return "a generic module imports no universe and no bridge"
    if src == ("Alg",) and dst == ("Lang",):
        return "Alg/ is below Lang/"
    if {src[0], dst[0]} == {"JSON", "Dynamo"}:
        return "JSON/ and Dynamo/ are two universes"
    if src[0] == "Dynamo" and dst[0] == "Dynamo" and dst[1] > src[1]:
        return "inside Dynamo/, the order is root < Alg < Lang < Analysis < Witness"
    return None


def imports(path):
    """The modules that the header of a Lean file imports."""
    found = []
    in_comment = False
    with open(path, encoding="utf-8") as f:
        for line in f:
            text = line.strip()
            if in_comment:
                in_comment = "-/" not in text
                continue
            if not text or text.startswith("--") or text in ("prelude", "module"):
                continue
            if text.startswith("/-"):
                in_comment = "-/" not in text[2:]
                continue
            m = re.match(r"(?:public\s+)?import\s+(.*)", text)
            if not m:
                break
            found.extend(m.group(1).split("--")[0].split())
    return found


def host_files(src):
    """The files of `src/` that the host order covers, as paths relative to `src/`."""
    found = []
    for path in glob.glob(os.path.join(src, "**", "*.ts"), recursive=True):
        if re.search(r"\.(spec|test)\.ts$", path):
            continue
        found.append(os.path.relpath(path, src).replace(os.sep, "/"))
    return found


EDGE = re.compile(
    r"(?:^|\n)[ \t]*(?:(?:import|export)[ \t]+(type[ \t]+)?(?:\{[^}]*\}|\*[^;\n]*?|[\w$]+)[ \t\n]+from|import)[ \t]+'(\.[^']*)'"
)


def host_imports(path):
    """The relative modules that a TypeScript file imports or re-exports, with `import type` marked."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"(?m)^[ \t]*//.*$", "", text)
    return [(m.group(2), bool(m.group(1))) for m in EDGE.finditer(text)]


MODEL_PATH = re.compile(r"[\w/*]+\.lean")


def row_files(names):
    """The files of a row of `HOST_ORDER`: one file, or the files of a group."""
    return (names,) if isinstance(names, str) else tuple(names)


def host_edges(src, rel):
    """The files of `src/` that one file imports, as paths relative to `src/`, in the order of the statements."""
    found = []
    for spec, _ in host_imports(os.path.join(src, rel)):
        base = os.path.normpath(os.path.join(os.path.dirname(rel), spec)).replace(os.sep, "/")
        found.append(base + (".d.ts" if os.path.exists(os.path.join(src, base + ".d.ts")) else ".ts"))
    return found


def unreached(files, edges):
    """The files of a group that no cycle of imports inside the group reaches.

    The files that share the largest strongly connected set of the group are the knot. The result
    names each other file."""
    inside = set(files)
    out = {f: {t for t in edges(f) if t in inside and t != f} for f in files}

    def reach(start):
        seen, todo = {start}, [start]
        while todo:
            for t in out[todo.pop()]:
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
        return seen

    forward = {f: reach(f) for f in files}
    knots = {f: frozenset(g for g in files if g in forward[f] and f in forward[g]) for f in files}
    knot = max(knots.values(), key=len)
    return [f for f in files if f not in knot or len(knot) == 1]


def host_failures(src, root):
    """The imports of `src/` that go against `HOST_ORDER`, the files that the order omits, the groups that are no knot, and the paths of the order that name no file."""
    rank = {name: i for i, (names, _) in enumerate(HOST_ORDER) for name in row_files(names)}
    failures = []
    for names, _ in HOST_ORDER:
        group = row_files(names)
        if len(group) > 1:
            for rel in unreached(group, lambda f: host_edges(src, f) if os.path.exists(os.path.join(src, f)) else []):
                failures.append(f"src/{rel}: the group of {', '.join(group)} is one knot, and no cycle of imports inside the group reaches this file")
    for rel in sorted(host_files(src)):
        if rel not in rank:
            failures.append(f"src/{rel}: the file has no place in the host order")
            continue
        for spec, is_type in host_imports(os.path.join(src, rel)):
            base = os.path.normpath(os.path.join(os.path.dirname(rel), spec)).replace(os.sep, "/")
            target = base + (".d.ts" if os.path.exists(os.path.join(src, base + ".d.ts")) else ".ts")
            if target not in rank:
                failures.append(f"src/{rel}: imports {spec}, a file with no place in the host order")
            elif rank[target] > rank[rel]:
                kind = "import type" if is_type else "import"
                failures.append(f"src/{rel}: {kind} {spec}: src/{target} is higher in the host order")
    for names, projects in HOST_ORDER:
        for name in row_files(names):
            if not os.path.exists(os.path.join(src, name)):
                failures.append(f"src/{name}: the host order names a file that does not exist")
            for path in MODEL_PATH.findall(projects):
                if not os.path.isfile(os.path.join(root, path)):
                    failures.append(f"src/{name}: the host order names Calculus/{path}, which is no file")
    return failures


def main(argv):
    formal = argv[1] if len(argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
    root = os.path.join(formal, "Calculus")
    src = os.path.join(formal, "..", "src")
    if not os.path.isdir(root):
        print(f"layer_order.py: no folder {root}", file=sys.stderr)
        return 2
    if not os.path.isdir(src):
        print(f"layer_order.py: no folder {src}", file=sys.stderr)
        return 2
    failures = host_failures(src, root)
    for dirpath, _, files in os.walk(root):
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            path = os.path.join(dirpath, name)
            rel = os.path.relpath(path, root)[: -len(".lean")].replace(os.sep, "/")
            src = layer(rel)
            if src is None:
                failures.append(f"Calculus/{rel}.lean: the folder has no place in the order")
                continue
            for mod in imports(path):
                if not mod.startswith("Calculus."):
                    continue
                dst = layer(mod[len("Calculus.") :].replace(".", "/"))
                if dst is None:
                    failures.append(f"Calculus/{rel}.lean: imports {mod}, whose folder has no place in the order")
                    continue
                rule = violation(src, dst)
                if rule:
                    failures.append(f"Calculus/{rel}.lean: imports {mod}: {rule}")
    for line in sorted(failures):
        print(line)
    if failures:
        print(f"layer_order.py: {len(failures)} import(s) against the order of the layers")
        return 1
    print("layer_order.py: every import follows the order of the layers")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
