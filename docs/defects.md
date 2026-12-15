# Known defects of this repository

One entry per defect. Each entry opens with one of three words.

- **Known**: observed, and reproduced by a command in this file.
- **Suspected**: the observation is real and the effect is not established.
- **Partially mitigated**: the effect is reduced, and the entry says what remains.

Each entry gives the observation, the effect, and the pin: the test, guard or refutation that
holds the defect in place. An entry with no pin says so, because an unpinned defect is one a later
pass closes by accident and nobody notices.

Each entry names declarations and files. It points at no section number, because a section number
moves and a declaration name does not.

---

## Known: the iso premise of the wrapper rule is stronger than the proof consumes

**Observation.** The specification's wrapper rule demands total cancellation on the two carriers:
one composite is the identity on the held set and the other is the identity on the inner carrier.
The mechanization asks for less. `IsoCancels` in `Alg/Combinators.lean` is `IsoCancelsAt` at the
host. `IsoCancelsAt` restricts both directions to the values the write half accepts: one clause per
direction, each guarded by the encode being defined. The docstring of `IsoCancelsAt` says it is the
domain-restricted form the laws actually need.

**Effect.** A caller pays a premise the proof does not use. The theorems that consume the premise,
`Lawful.held1` through `Obl1`, `LawfulCore.through` and `Lawful.through`, close on the restricted
form alone, so the totality the specification asks for is never appealed to. This is the mirror of a
premise that is too weak, and the same defect class: a rule and its mechanization disagree about the
strength of an obligation, and the disagreement is in the direction that costs a user rather than
the model.

**Pin.** The blueprint asserts the gap and no theorem does. The `(held)` node in
`formal/docs/blueprint/src/content.tex` shows the total premise, links `IsoCancels`, and carries no
`\leanok`, so the rendered graph marks the rule stated rather than formalised as written.
`IsoCancels` is the restricted statement and the three theorems above are the evidence that the
restriction suffices, but no theorem states that the total form is unnecessary.

**Open.** Either the specification's premise is loosened to what the proof uses, or the model is
asked to discharge the stronger one. That is a specification decision.

---

## Known: the type of extract drops a member whose pattern splits below a union slot of a recursive union entry

**Observation.** The run time reads a `ref` to a union entry option by option, and keeps a member
where one option of the entry fits the pattern. The type reads a union entry through the specs of
its options, and reads a union slot of `ref`s through the split of its parts. A pattern that needs
the split below a union slot of `ref`s, where one of the `ref`s names a recursive union entry,
reads as no fit. Measured 2026-10-31 with `tsc --noEmit` and `npx vitest --run`:

    const s = scope({
      Leaf: object({ kind: string('leaf') }),
      Branch: object({ kind: string('branch'), kids: union([ref('Leaf'), ref('Tree')]) }),
      Tree: union([ref('Leaf'), ref('Branch')]),
      Holder: object({ tag: string('holder'), tree: ref('Tree') }),
      Other: object({ tag: string('other'), tree: ref('Leaf') }),
    })
    const p = object({ tree: object({ kind: string('branch'), kids: object({ kind: string('leaf') }) }) })
    extract(union([s.Holder, s.Other]), p)
      runtime: keeps Holder
      type:    Decoded is never

The type of exclude reads the same pattern as no fit, and admits the value that the run time
refuses. Measured 2026-11-13 with `tsc --noEmit` on TypeScript 7 and `npx vitest --run`, with the
scope and the pattern above:

    const fits = { tag: 'holder', tree: { kind: 'branch', kids: { kind: 'leaf' } } }
    exclude(union([s.Holder, s.Other]), p).encode(fits)
      type checker: builds, Decoded admits the value
      runtime:      gives a CodecError, no option admits this value with attributes 'tag', 'tree'

    extract(union([s.Holder, s.Other]), p).encode(fits)
      type checker: refused, Decoded is never
      runtime:      gives the stored value

**Effect.** The type of `extract(...)` is narrower than the value: a value that the run time gives
does not fit the type. The pattern that names the branch entry alone reads exactly, and so does a
pattern that names the leaf entry and the branch entry as a union. The type of exclude(...) admits a
value that the run time refuses.

**Pin.** `src/codec/spec/slice/extract.spec.ts`: an object pattern reads each option of a union
entry that a `ref` names, an option that names another union entry, an option that is an entry of
another scope, and a base entry. The baseline of the type bridge,
formal/scripts/type_bridge_baseline.txt, holds 3 ids for the case above. The id of the group exclude
is the member row of the exclusion: the row states that the type keeps the whole option Holder, and
the run time does not keep it. The two ids of the group value are one drawn value that fits the
pattern. The id with accept states that extract gives the stored value, that the decode gives the
value back, and that the type refuses the value, because Decoded is never. The id with refuse states
that exclude gives a CodecError for the value, and that the type admits the value. The member rows
of extract hold no id: a member row states all values of the option, the run time keeps a narrowed
copy that holds some of them, and the verdict of the row, refuse, is right. No test pins the
recursive case of extract.

---

## Known: the type of exclude keeps a member that a binary literal clause drops at run time

**Observation.** The run time compares the bytes of a binary literal clause with the bytes of each
member, and exclude drops a member whose bytes the clause names. The type carries no bytes: the
owner rules that a binary literal stays coarse at the type level. So the type keeps that member.
Measured 2026-11-10: the clause of each exclude refuse id of the type bridge is a binary literal.
One example:

    const r = exclude(union([object({ a: binary(new Uint8Array([1, 2])) }), object({ c: string })]),
      object({ a: binary(new Uint8Array([1, 2])) }))
      runtime: member 0 dropped
      type: the decoded type of r still admits member 0

**Effect.** The result type of exclude is wider than the value. Every value fits the type, and a
member that the run time dropped stays in the type.

**Pin.** The baseline of the type bridge, formal/scripts/type_bridge_baseline.txt, holds 23 such
ids, measured 2026-11-10.

---

## Known: the type of meet builds two caller adapters of one type

**Observation.** The run time refuses a `held` part where the two parts are apart in neither view
and neither side fits the other, because an opaque function decides which common rows relate one
value. The type states the refusal at the top node of each factor: the fit
is false in both orders, the stored views are not apart, and the decoded views overlap. One call
builds in the type and throws at run time. Measured 2026-11-01 with `npx vitest --run` and
`tsc --noEmit`:

    meet(h1, h2)                     two adapters of a caller, of one type

The run time tells two adapters of a caller apart by object identity, and a structural type holds
no identity. So `meet(h, h)` and `meet(h1, h2)` have one type, and a refusal of the pair refuses
`meet(h, h)`, which the run time builds.

**Effect.** The call builds in the type and throws at run time.

**Pin.** `src/codec/spec/slice/meet.spec.ts` pins the refused pairs, the pairs that build,
and the pair of one type. The baseline of the type bridge, formal/scripts/type_bridge_baseline.txt,
holds 1 id of the group meet, for the pair of two adapters of one type.

---

## Known: the type of meet builds the meet of an older reading below the top node, where the run time refuses the meet

**Observation.** The run time meets an older reading where each value that both sides write goes to
one attribute, and refuses otherwise, because a pair that both sides read then holds a value that no
common pair writes. The type states the refusal at the top node of each factor only. So a factor
that holds the older reading below a field or inside a union option passes the type. Measured
2026-12-15 with `npx vitest --run` and `npm run check`, where widened is
`legacy({ current: string, older: decimal })`:

    meet(object({ x: widened }), object({ x: decimal }))                     type: builds   runtime: refuses
    meet(union([nullValue, widened]), union([nullValue, decimal]))           type: builds   runtime: refuses
    meet(widened, decimal)                                                   type: refuses  runtime: refuses

**Effect.** The call builds in the type and throws at run time.

**Pin.** `src/codec/spec/slice/meet-type.spec.ts`, "builds in the type the meet of an older reading
below the top node, and the run time refuses the meet", pins both forms. The type bridge holds no id
for the gap: its meet sample reaches no such pair.

---

## Known: the type of union builds two options that an adapter keeps from being shown compatible

**Observation.** The run time refuses a union where two options overlap and an adapter or a `ref`
on a side keeps the declaration from showing that a value both admit is written to one attribute.
The type of `union` states no such refusal. Measured 2026-11-01 with `npx vitest --run` and
`tsc --noEmit`:

    union([object({ x: legacy({ current: string, older: decimal }) }), object({ x: number })])
      type checker: builds
      runtime:      throws, the two options are not shown compatible

**Effect.** The call builds in the type and throws at construction.

**Pin.** `src/codec/spec/slice/meet-type.spec.ts`: the type builds an older reading below a
field, and the run time refuses the union.

---

## Partially mitigated: a term that holds no value escapes the never rules where the term does not decide it

**Observation.** The predicate in `src/codec/term.ts` that decides that a term holds no value is the
negation of a least fixed point. It answers `true` for `never`, for a union whose every option
holds none, for a `held`, a `refine` or a `legacy` whose inner term holds none, and for a list or
an object with a required part that holds none, a recursive entry included. The list position rule,
the field rule, the meet and `nullable` read it. One form holds no value in the model and answers
`false`:

    list(string, refine(string, (_: string): _ is string => false))   // builds

**Effect.** Such a list or object holds no value and builds. A refinement over a term that holds a
value stays out, because no function decides that a closure admits nothing.

**What is mitigated.** `union([])`, a union of empty options, a `held`, a `refine` or a `legacy`
over each of these, and a recursive entry with a required part on each cycle are refused where
`never` is, at run time. The type refuses the forms of one level, through a `ref` too, and a
recursive entry is a run time refusal only.

**Pin.** `src/codec/spec/scope/resolution.spec.ts` pins the refinement, the `held`, the `refine` and
the `legacy` over `never`, and the recursive entry.

---

## Suspected: the meet of three factors refuses in one order only

**Observation.** The pool drew triples of codecs and built the meet of each triple in every order. At
nine of 540 triples the meet refused in some orders and built in the others. One triple, with the
terms as the pool printed them (`#n` names a node that the term shares):

    A = #0=union[#1=obj{a?:undefinable #2=union[binary | list[...#2]], rest: refine(held(number))} | #8=obj{m?: #0}]
    B = #9=union[obj{k:"a", x: opaque} | obj{k:"b", y: obj{v: set, kids: list[...y]}} | obj{m?: #9}]
    C = obj{k:"a", x: list[list[set;...binary;held(number lit)];...boolean;held(number)]}
    meet(A, B, C)  refused: { m?, k, x } and { m?, k, x } are not shown compatible: an adapter or a `ref` is on a side ...
    meet(B, A, C)  refused, the same text
    meet(A, C, B)  built: obj{m?: A, k, x}
    meet(B, C, A)  built
    meet(C, A, B)  built
    meet(C, B, A)  built

The refusal is the one of a union of two objects that the meet of `A` and `B` builds first. Where the
fold meets `C` before the other union, the intermediate result is one object and the refusal does not
arise. A smaller case is not measured: a probe of six shapes with a `ref` to the entry, an `opaque`
and a refinement built in every order.

**Effect.** The caller who lists three factors of one meet gets a refusal or a codec by the order of
the list.

Measured 2026-12-15 with `npx vitest --run`: the pool draws 380 triples, and none refuses in one
order only. The triple above is not rebuilt, so no probe disproves the mechanism.

**Pin.** `src/codec/lean/lean.pool.spec.ts` pins that no triple of the pool refuses in one order
only. No test pins the triple above.

---

## Known: the emitter cannot state a slice that narrows an option itself

**Observation.** Where a clause pins a name that an option declares `optional`, `extract(...)` returns
the option with the name required. The result is a term that the union does not hold. The model
keeps whole options, and `AltClause.admitsC` reads required presence, so no row states the result.
The host is right as a codec, because each value that it keeps holds the name.

**Effect.** `leanSlice(...)` refuses the clause with the reason "the slice narrows an option itself".

**Pin.** `src/codec/lean/lean.spec.ts` builds the union, shows the narrowed option, and checks the refusal.

---

## Known: the type of a slice reads 63 parts of an option where the run time reads 1024

**Observation.** The run time splits an option into at most 1024 parts of its normal form before it
reads a union pattern. The type splits an option into at most 63 parts. At 64 parts the type
cannot decide the fit, and the slice keeps the option. Measured 2026-11-02 with `npx tsc --noEmit`
and the pin below:

    const big = union([object({ x: string('l00', …, 'l64') })])
    exclude(big, union([object({ x: string('l00', …, 'l31') }), object({ x: string('l32', …, 'l64') })]))
      runtime: never
      type:    the option is kept

**Effect.** The type of exclude is wider than the value past the bound. The type of extract keeps
the option, as the run time keeps it.

**Pin.** `src/codec/spec/slice/position.spec.ts`: a split that passes the bound keeps the
option.

---

## Known: the decoded type of an object with a rest admits the type of a declared field at an undeclared name

**Observation.** The decoded type of an object with a rest intersects the spec with an index
signature. TypeScript checks each declared key against the index of the intersection, so the index
admits the type of each declared field beside the type of the rest. The host has no type for "each
undeclared key holds the type of the rest". Measured 2026-10-28 with `npx vitest --run` and the pin
below:

    const rested = object({ a: string }, [string, optional(number)])
    const wide: Decoded<typeof rested> = { a: 'x', c: 'y' }
      type checker: accepted
      runtime:      rested.encode(wide) fails, because c holds no number

**Effect.** The decoded type is wider than the value. Each value that the run time gives fits the
type. A value with the type of a declared field at an undeclared name compiles, and the run time
refuses the value.

**Pin.** `src/codec/spec/core/rest.spec.ts`: the type admits a declared field type at an
undeclared name, and the run time refuses the value. The baseline of the type bridge,
formal/scripts/type_bridge_baseline.txt, holds 1 id of the group decoded, for that value.

---

## Partially mitigated: the type of a slice keeps a held option inside the union of a scope entry where the run time drops it

**Observation.** A `held` whose inner term is a `ref` to an empty entry holds no value, and an
exclusion drops it at run time. The type reads the name in the scope that binds it where the option
is the entry. Where the `held` is an option of the union of an entry, the head of the slice carries
no scope, so the type cannot read the name. Measured 2026-11-02 with `npx vitest --run` and
`npx tsc --noEmit` and the pin below:

    const { Pets } = scope({ Gone: never, Pets: union([held(ref('Gone'), string, …), object({ name: string })]) })
    exclude(Pets, object({ name: string }))
      runtime: never
      type:    the held option is kept

**Effect.** The type of exclude is wider than the value. Each value that the run time gives fits
the type.

**What is mitigated.** An option that is itself the entry is read in its scope, in the type and at
run time.

**Pin.** `src/codec/spec/slice/extract.spec.ts`: the option that is the entry is dropped
in the type, and the held option inside the union of an entry is kept in the type and dropped at run
time. The type bridge holds no id for the held option inside the union of an entry, because the pool
print cannot hold the case: the printer prints a ref that closes no cycle as its body, so the print
holds the held part over the empty body, and the type drops the option as the run time does. A slice
of the entry in the pool gave no id.

---

## Known: the type of a slice by a union pattern stops at 90 literals of one field

**Observation.** An exclusion that splits one field of literals into two halves of a union pattern
type-checks at 89 literals and keeps the option. At 90 literals the type checker stops. The bound
of the parts does not move the wall. Measured 2026-11-10 with `tsc --noEmit` on TypeScript 7 and on
TypeScript 6:

    const big = union([object({ x: string('l00', …, 'l89') })])
    exclude(big, union([object({ x: string('l00', …, 'l44') }), object({ x: string('l45', …, 'l89') })]))
      runtime:      never
      TypeScript 7: TS5114, instantiations of type 'FlatParts' appear infinitely circular
      TypeScript 6: TS2589, type instantiation is excessively deep and possibly infinite

**Effect.** The call of the caller does not compile. A literal set at one field of 90 or more
literals cannot be sliced by a pattern that splits the set.

**Pin.** None. A pin compiles a literal set of 90 at one field in the suite, and its cost in
instantiations is not measured.

---

## Known: the options of a slice type follow the union order of the compiler

**Observation.** A slice splits an option one key at a time. The run time reads the keys in the
order of the declaration. The type reads the keys through a tuple that it builds from their union,
and the order of a union is the order of the type identities of the compiler. TypeScript 7
orders `'p' | 'q' | 'w'` as `["p", "q", "w"]`. TypeScript 6 orders it as `["w", "q", "p"]`. Measured
2026-11-06 with `npm run check` (TypeScript 7) and `npx tsc --noEmit` (TypeScript 6):

    const lit = (k, v) => object({ [k]: string(v) })
    const X = object({ p: union([lit('t','A'), lit('t','B'), lit('t','C')]),
                       q: union([lit('u','X'), lit('u','Y')]), w: union([lit('s','1'), lit('s','2')]) })
    const m1 = object({ p: lit('t','A') })
    const m2 = object({ q: lit('u','Y'), w: lit('s','1') })
    const m3 = object({ p: lit('t','B'), w: lit('s','2') })
    exclude(X, union([m1, m2, m3]))
      runtime:    3 options
      TypeScript 7: 3 options
      TypeScript 6: 2 options

**Effect.** On TypeScript 6, a slice whose pattern splits two or more keys can type a tuple of
options that differs from the options of the value. TypeScript 5 is not measured. The decoded
type admits the same rows on each compiler, because each tuple covers the same rows. A sort of the keys in the type
gives one order on each compiler. Each form of the sort that was tried stops at TS5114 on
TypeScript 7 and TS2589 on TypeScript 6.

**Pin.** `src/codec/spec/slice/fit.spec.ts` asserts the options of the fold of
three patterns at run time only. `npm run check` and `npx tsc --noEmit` check the type of the
other rows of the spec, which agree on both compilers.

---

## Known: the type of meet builds a list of unknown length that holds no factor

**Observation.** The run time refuses a meet of no factor at construction. The type of `meet`
refuses the exact empty tuple. A list whose length the type does not know states no lower bound.
Measured 2026-11-30 with `tsc --noEmit` on TypeScript 7 and `npx vitest --run`, where `none` is a
`readonly AnyCodec[]` that holds no factor:

    meet(...none)
      type checker: builds
      runtime:      throws, a meet is taken of one factor or more, and none was given

**Effect.** The call builds in the type and throws at construction.

**Pin.** `src/codec/spec/slice/meet.spec.ts` pins the refusal of the empty tuple at the type
and the throw for a list of unknown length.

---

## Known: the type of a literal former builds a list of unknown length that names no value

**Observation.** The run time refuses a literal that names no value at construction. The type of
each literal former refuses the exact empty call. A list whose length the type does not know
states no lower bound. Measured 2026-11-13 with `tsc --noEmit` on TypeScript 7 and
`npx vitest --run`, where `none` is a `never[]`:

    string(...none)   number(...none)   decimal(...none)   dynamoNumber(...none)
    boolean(...none)  binary(...none)
      type checker: builds
      runtime:      throws, a literal admits one of a non-empty set of values

**Effect.** The call builds in the type and throws at construction.

**Pin.** `src/codec/spec/core/literal-base.spec.ts` pins the refusal of the empty call at
the type, and pins the throw and the former that the message names, for each former.

---

## Known: the type of a literal former builds a call that repeats a value

**Observation.** The run time refuses a literal call that names one value twice. A literal of the
model holds one value, so a call of several values is a union of one-value literals. A repeat gives
a union of two options that admits one value and decides no constant. The type of each former reads
the values as a tuple and states no distinctness. Measured 2026-11-13 with `tsc --noEmit
--noErrorTruncation` on TypeScript 7 and 6, and `npx vitest --run`, where `a` is a `Uint8Array` and
`d1` is a `DynamoNumber`:

    string('dog', 'dog')   number(1, 1)   decimal('1', '1')   boolean(true, true)
    binary(a, a)   dynamoNumber(d1, d1)   and `set` of each that has one
      type checker: builds
      runtime:      throws, a literal's alternatives are distinct, and `string()` names the same
                    value at positions 0 and 1

The mark of the term at the type level keeps both options:

    string('dog', 'dog')   ["union", [LitT<"string", "dog">, LitT<"string", "dog">]]
    number(1, 1)           FloatT<["union", [LitT<"number", "1">, LitT<"number", "1">]]>
    boolean(true, true)    ["union", [LitT<"boolean", true>, LitT<"boolean", true>]]
    binary(a, a)           ["union", LitT<"binary", string>[]]

The type that reads the constant of a term gives `never` for `string('dog', 'dog')`, `number(1, 1)`
and `decimal('1', '1')`, where the same type gives the pair of `'dog'` for `string('dog')`.

**Effect.** The call builds in the type and throws at construction. `binary` and `dynamoNumber`
have one type for every value, so the type cannot tell a repeat from two values.
`decimal('1', '1.0')` does not build in the type: the spelling `'1.0'` is refused.

**Pin.** `src/codec/spec/core/literal-base.spec.ts` pins the throw for `string` and
`binary`, and the positions for `string`. The same file pins the former that the message names.
`src/codec/spec/wire/set.spec.ts` pins the throw of `set` at each base. No test pins
the mark of a repeat or the type that reads the constant.

---

## Known: the type of discriminatedUnion reads a number tag as JS prints the number, where the run time reads the stored text

**Observation.** A tag is the stored text of a literal, and the run time compares the stored text
of two tags. The type spells a number tag as a template literal spells the number. So a number that
JS prints with an exponent differs from the stored text of the number in the type. One call
disagrees in each direction. Measured 2026-11-10 with `tsc --noEmit` on TypeScript 7 and
`npx vitest --run`:

    discriminatedUnion('size', [object({ size: number(1e21), a: string }),
                                object({ size: decimal('1000000000000000000000'), b: string })])
      type checker: builds
      runtime:      throws, two options answer to 'size' = '1000000000000000000000'

    discriminatedUnion('size', [object({ size: number(1e21), a: string }),
                                object({ size: string('1e+21'), b: string })])
      type checker: refused, options 0 and 1 answer to the same discriminator value
      runtime:      builds

The first call gives the same two results with `string('1000000000000000000000')` in the second
option.

**Effect.** The first call builds in the type and throws at construction. The second call does not
compile, and the run time builds the union.

**Pin.** `src/codec/spec/sums/tag-lookup.spec.ts` pins the stored text of a number tag
that JS spells with an exponent, at run time, and the refusal of one text at two bases. The baseline
of the type bridge, formal/scripts/type_bridge_baseline.txt, holds 1 id of the group declaration,
for the second call above. The first call has no row: the pool prints built codecs only. No test
pins the first call.

---

## Known: the type of at refuses a path below two options that are one codec with a caller function

**Observation.** A path below a union resolves where each option gives the same codec at the path.
The run time compares the terms of the options, and tells two functions of a caller apart by object
identity. A structural type holds no identity. So where the options at the path have one type and
hold a function of a caller, the type answers that the path is ambiguous. Measured 2026-12-10 with
`tsc --noEmit` on TypeScript 7 and `npx vitest --run`:

    const h = refine(object({ x: string }), (v): v is { x: string } => v.x.length > 0)
    const Pets = item(object({ op: union([object({ k: string('A'), f: h }), object({ k: string('B'), f: h })]) }))
    at(Pets, ['op', 'f'])
      type checker: refused, the path is ambiguous: no one codec stands at the path
      runtime:      gives the codec

The place of `narrow(located, pattern)` is not such a path: the options that the call keeps are one
codec, the union of the kept options, at the type and at run time.

**Effect.** The call does not compile, and the run time gives the codec.

**Pin.** No test pins the call above.

---

## Suspected: a term that no former built is judged at its top node, at each option of a union and at the element of a set only

**Observation.** The model states the obligation of each operation at each position of a term
(`Obligations` in `Lang/ScopeSound.lean`). The compatibility of each two options of a union is one
such obligation (`TOp.obl`). The run time judges one node at a time. A former judges the node that
the former builds, so a term that the formers built is judged at each node. A slice, a meet or an
opening builds a term directly. For such a term, the function in `src/codec/capabilities.ts` that
gives the codec of a term judges the top node. In `src/codec/denote.ts`, the `union` row judges each
option, and the `set` row judges the element. No row judges a field of an object, the open block,
an element of a list, or the inner term of `held`, `refine` or `legacy`. Measured 2026-12-15 with
`npx vitest --run`, where `u` is a union of two adapters over `string`, which the judgment refuses,
and `b` is the term of `binary`. A `legacy` whose two terms read a common attribute needs the read
agreement, so the `legacy` row below names `b` as the stored term. With `string` as the stored
term, the `legacy` throws by its own rule:

    codecOfTerm(u)                                                                    throws, not shown compatible
    codecOfTerm({ kind: 'union', options: [u] })                                      throws
    codecOfTerm({ kind: 'set', elem: u })                                             throws
    codecOfTerm({ kind: 'object', body: { fields: { a: { mark: 'req', t: u } } } })   builds
    codecOfTerm({ kind: 'object', body: { fields: {}, rest: u } })                    builds
    codecOfTerm({ kind: 'list', pre: [u], suf: [] })                                  builds
    codecOfTerm({ kind: 'list', pre: [], spread: u, suf: [] })                        builds
    codecOfTerm({ kind: 'held', inner: u, outer, f, g })                              builds
    codecOfTerm({ kind: 'refine', inner: u, q })                                      builds
    codecOfTerm({ kind: 'legacy', inner: u, from: b, judged })                        builds

**Effect.** Not established. The seven terms that build are written by hand, and no call of `src/`
is shown to build such a term. An opening reaches the `union` row: `lean.pool.spec.ts` opens a
pattern and reads the refusal at an option. If a slice, a meet or an opening puts a refused union
below a field, an element or an adapter, the term has a codec that the obligations of the model do
not cover.

**Pin.** `src/codec/spec/sums/dispatch.spec.ts` pins the two rows that judge a child. No
test pins the seven terms that build.

---

## Suspected: the model proves no law for a term that holds an alternate reader below its top

**Observation.** `TOp.rule` in `Lang/ScopeSound.lean` answers `none` at `legacy`, so a term that
holds a `legacy` at a position is not typed. `Scoped.Closed.sound` takes a typed closed codec, so
the theorem states nothing of such a term. `Closed.extendRead_lawfulCore` in
`Dynamo/Lang/ScopeSound.lean` proves `LawfulCore` for an alternate reader over a typed closed
codec, so the reader of that theorem is at the top. `tuple_retract` and `list_retract` in
`Alg/Positions.lean` give the retraction of a list from `LawfulCore` of each element. `zip_canon`
gives the definedness clause of `canon` over a row of codecs. No theorem gives `canon` or `writes`
of a list, or a law of an object or a union, from `LawfulCore` of a child. The run time builds the
reader below a field:

    object({ rate: legacy({ current: decimal, older: string }) })

**Effect.** Not established. The three core laws of the codec of such a term rest on no theorem.
No term that breaks a core law is known.

**Pin.** `legacyClosed_untyped` in `Lang/ScopeSound.lean` pins that a term with a `legacy` is not
typed. No test and no theorem pins the laws of a term with a `legacy` below a field.

---

## Known: the type of key reads a config that can be undefined, or a slot of type `any`, as one literal

**Observation.** A slot of the config of `key` holds one literal, undefined alone, or nothing.
The type refuses `number` and each union at a slot. Two forms pass the type, and the run time
builds another key. An optional parameter strips undefined from the type of the argument, so a
config of type `{ depth: 1 } | undefined` has the type of depth 1. A slot of type `any` passes each
refusal, because a refusal is an intersection with the parameter. Measured 2026-11-11 with
`tsc --noEmit` on TypeScript 7 and `npx vitest --run`:

    const Pets = tableEntry<{ shelterId: string; petId: string }>()({ SK: ['shelterId', 'petId'] })

    const maybe = undefined as { depth: 1 } | undefined
    Pets.key('SK', { shelterId: 's' }, maybe)
      type checker: builds, with the type "SHELTERID#s"
      runtime:      returns a CodecError, Attribute petId not found

    const anyDepth: any = undefined
    Pets.key('SK', { shelterId: 's' }, { depth: anyDepth })
      type checker: builds
      runtime:      returns a CodecError, Attribute petId not found

**Effect.** Each call builds in the type with no second component, and the result holds the error
where the value is undefined at run time. The type of the first call is the key of depth 1, and a
call with the whole argument builds the whole key at run time, which the type does not state.

**Pin.** The baseline of the type bridge, formal/scripts/type_bridge_baseline.txt, holds no id of
this cause: the 8 ids of the group key fell, because a call that the run time refuses gives a
value that the type states. The pool draws no call with the whole argument and an undefined slot.
src/codec/spec/key/depth.spec.ts pins the refusal of an optional slot, of `number`, and
of two literals at one slot.

---

## Known: the type refuses a key at a path below nullable, where the run time builds the entry

**Observation.** The type gives no member for a path below a codec of nullable, because the type of
nullable does not carry the spec of its inner object. The refusal lands on the component. The walk
of the run time, 'reachAt', enters nullable and reaches the path, so the construction builds the
entry. Measured 2026-11-19 with `tsc --noEmit` on TypeScript 7 and `npx vitest --run`:

    type Pet = { id: string; meta: { note: string } | null }
    tableEntry<Pet>()({ PK: ['id'], SK: ['meta.note'] },
                      { codec: item(object({ id: string, meta: nullable(object({ note: string })) })) })
      type checker: refused at 'meta.note': the codec cannot address that path. A record with a
                    default for the component gives the same refusal
      runtime:      builds. toEntry gives the SK NOTE#n where meta is an object, and a CodecError,
                    "Attribute meta.note not found", where meta is null

**Effect.** A schema that the type refuses builds behind a cast. The fix changes the return type of
nullable, so each call of nullable changes.

**Pin.** The baseline of the type bridge, formal/scripts/type_bridge_baseline.txt, holds the id
'nullableMeta.codecPath' of the group construct for this table. The same group holds two ids for
tables where the type refuses by a rule of the owner. A name that can be absent reaches a key
through a match with a null arm, or through a record with a default, and the type refuses it as a
plain component where the author gives no default. A `.` in a key name is a path separator. src/Rotorise.attest.test.ts pins the head
of the refusal.

---

## Partially mitigated: the string of a document path can hold a reserved word of DynamoDB, and DynamoDB refuses the expression

**Observation.** `path` and the `toString` of the path builder give a string where each name is a
letter, then letters, digits and `_`. A reserved word of DynamoDB has that form, so a path through
a reserved word has a string. DynamoDB refuses an expression that holds a reserved word as a bare
name. Measured 2026-11-11 with `npx vitest --run` for the string, and on DynamoDB Local
(`amazon/dynamodb-local`) with the string as the ProjectionExpression of a GetItem call:

    Pets.path().data.nested.property.toString()   // "data.nested.property"
      DynamoDB Local: refused, Attribute name is a reserved keyword; reserved keyword: data

    "checks.rabies2024.status"    refused, reserved keyword: status
    "owner.nick"                  refused, reserved keyword: owner
    "name"                        refused, reserved keyword: name
    "total"                       refused, reserved keyword: total

    "#data.#nested.#property", with each name in ExpressionAttributeNames
      DynamoDB Local: gives the attribute

Each of the four other paths gives the attribute in the same way, with a placeholder for each name.

**Effect.** A caller that writes the string into an expression gets a refusal of DynamoDB for each
path that holds a reserved word. The library holds no list of the reserved words, and refuses no
such path.

**What is mitigated.** Rotorise builds no expression. Brushless, the companion library, builds the
expression: Brushless prints each name of a path as a placeholder, and writes the name into
ExpressionAttributeNames. The adapter in `README.md` gives each path to
`AttributePath.fromString(...)` of Brushless. A caller that builds each expression with Brushless
sends no bare name. What remains is a caller that writes the string into an expression by hand.
`README.md` and the docstring of `path` state that a reserved word needs a placeholder.

**Pin.** None. No test of this repository sends an expression to DynamoDB, and no test runs
Brushless. The measurement is on DynamoDB Local, and not on the DynamoDB service.

---

## Known: the declaration of a consumer has no name for a cycle of a scope that goes through a list and a union only

**Observation.** A consumer that exports a codec constant with `declaration: true` needs a name for
each type that the declaration prints. The decoded type of a cyclic `scope` has a name where the
cycle goes through an object. A cycle that goes through a list and a union only has no name for
the decoded type of the union. Measured 2026-11-11 with `bash scripts/emit-check.sh --build`, with
one constant more in `scripts/emit-check/index.mts`:

    export const Cyclic = scope({ Nest: array(ref('Tags')), Tags: union([string('PUPPY'), ref('Nest')]) })
      TypeScript 5.4.5, 5.9.3, 6.0.3: no error, and the declaration holds 2 lines with the type `any`
      TypeScript 7.1.0-beta:          refused, TS5088, the inferred type references a type with a
                                      cyclic structure

**Effect.** On three compilers the reader of that declaration gets `any` in silence. On
TypeScript 7 the constant needs a type annotation.

**Pin.** None for the form: the constant is not in the project of the check. `scripts/emit-check.sh`
counts each line of a declaration that holds `any` as a failure, and a comment of
`scripts/emit-check/index.mts` states the form.

## Known: the declaration of a consumer has no name for the type of a method of an entry that the consumer exports alone, or for the function of a half-applied tableEntry

**Observation.** A consumer that exports a constant with `declaration: true` needs a name for
each type that the declaration prints. An entry that the consumer exports whole has such a
declaration, and so has the result of each method. Three methods that the consumer exports alone
have none on three compilers, and the function that `tableEntry<T>()` returns has none on each
compiler. Measured 2026-11-11 with `bash scripts/emit-check.sh --build`, with two constants more in
`scripts/emit-check/index.mts`:

    export const { key, toEntry, keys, keyCondition, keyUpdates, toItem, fromItem, path: entryPath } = CodedPets
      TypeScript 5.4.5, 5.9.3: refused at key, toEntry and keyUpdates, TS2742, the inferred type
                               cannot be named without a reference to a file of the package.
                               At key and toEntry also TS7056, the type exceeds the length that the
                               compiler prints. At toEntry also TS4023, for three marker symbols
                               that the entry does not publish
      TypeScript 6.0.3:        refused at the same three methods, with TS2883 in place of TS2742.
                               Each TS2883 line names one type that the entry does not publish
      TypeScript 7.1.0-beta:   no error
      keys, keyCondition, toItem, fromItem and path: no error on each of the four compilers
    export const forPets = R.tableEntry<PetRow>()
      each of the four compilers: refused, TS5088, the inferred type references a type with a
                               cyclic structure. Also TS2742 on TypeScript 5, TS2883 on
                               TypeScript 6 and 7, and TS7056 on each compiler but TypeScript 6.0.3

**Effect.** The build of the consumer fails, so the consumer publishes no wrong declaration. The
consumer exports the entry whole and calls the method on the entry, or writes a type annotation
on the constant. An annotation that states the whole type of one of the three methods needs
types that the entry does not publish.

**Pin.** None for the two forms: the two constants are not in the project of the check.
`scripts/emit-check/index.mts` holds each entry whole and the result of each method, and a comment
of that file states the two forms.

---

## Known: a value can hold a member that its declared type does not state, and the type reads the absence

**Observation.** The type of `key` and the refusal of keyUpdates read the names that the type of
the argument states. The run time reads the names that the value holds. The host has no exact
object type, so a constant of the type `{ depth: 1 }` can hold one member more. An object literal
at the call is not affected: the type reads each member of the literal. Measured 2026-11-12 with
`tsc --noEmit` on TypeScript 7 and `npx vitest --run`:

    const Pets = tableEntry<{ shelterId: string; petId: string }>()({ SK: ['shelterId', 'petId'] })
    const shelter: { shelterId: 's' } = { shelterId: 's' }
    const full: { shelterId: 's'; petId: 'p' } = { shelterId: 's', petId: 'p' }

    Pets.key('SK', shelter, { depth: 1, enforceBoundary: true })
      type checker: builds, with the type "SHELTERID#s#"
      runtime:      gives "SHELTERID#s#"

    const wideConfig = { depth: 1, enforceBoundary: true } as const
    const narrowConfig: { depth: 1 } = wideConfig
    Pets.key('SK', shelter, narrowConfig)
      type checker: builds, with the type "SHELTERID#s"
      runtime:      gives "SHELTERID#s#"

    const pair = (c: { depth: 1 } | { depth: 1; enforceBoundary: true }) => Pets.key('SK', full, c)
    pair({ depth: 1, enforceBoundary: true })
      type checker: builds, with the type "SHELTERID#s"
      runtime:      gives "SHELTERID#s#"

    // Kennels holds the PK ['petId'], a codec, and a key block that names the PK
    const wideChange = { age: 5, petId: 'p2' }
    const narrowChange: { age: number } = wideChange
    Kennels.keyUpdates(wideChange)
      type checker: refused, 'PK' is a table key that holds 'petId'
    Kennels.keyUpdates(narrowChange)
      type checker: builds
      runtime:      returns a CodecError, 'PK' is the table's own key and is built from 'petId'
                    (unsafeKeyUpdates throws it)

**Effect.** The type of a key states a text that the run time does not give, and a change that the
type accepts gives a CodecError, which the type of the result states. A caller that keeps a config
or a change in a variable of a declared type, or passes one through a parameter of a union type,
gets no error from the compiler.

**Pin.** The baseline of the type bridge, formal/scripts/type_bridge_baseline.txt, holds 2 ids,
both of the group key. keyUpdates returns the refusal as a value, so that call is no id.

---

## Known: the refusal of a match in the form with `spec` names no element, or a rule that the match does not break

**Observation.** The constraint of a key spec is a union of forms, and the compiler reports a refusal
against one form of the union. In the form with `cases`, the refusal lands on the name that is wrong, or
on the discriminator, with a text that states the cause. In the form with `spec`, the refusal lands on the
whole match, or on a literal, with a text of another rule. Measured 2026-11-12 with `tsc --noEmit` on
TypeScript 7:

    type Boarder = { petId: string; status: 'IN' | 'OUT'; kennel: string; owner: { id: string } }
    type Optional =
        | { petId: string; kind?: 'CAT'; kennel: string }
        | { petId: string; kind: 'DOG'; ownerId: string }

    tableEntry<Boarder>()({
        PK: ['petId'],
        SK: { discriminator: 'status', spec: { IN: ['cage'], OUT: ['petId'] } },
    })
      type checker: refused at 'SK', Type '{ discriminator: "status"; spec: ... }' is not assignable
                    to type 'FullKeySpec<Boarder>'

    tableEntry<Boarder>()({
        PK: ['petId'],
        SK: { discriminator: 'status', cases: [[['IN'], ['cage']], [['OUT'], ['petId']]] },
    })
      type checker: refused at 'cage', 'cage' is no name or path of the entity

    tableEntry<Optional>()({
        PK: ['petId'],
        SK: { discriminator: 'kind', spec: { CAT: ['kennel'], DOG: ['ownerId'] } },
    })
      type checker: refused at 'CAT', a match holds spec or cases, not both

    tableEntry<Optional>()({
        PK: ['petId'],
        SK: { discriminator: 'kind', cases: [[['CAT'], ['kennel']], [['DOG'], ['ownerId']]] },
    })
      type checker: refused at 'kind', 'kind' can be absent, and a match selects its arm by the value
                    of 'kind'

The run time throws `Discriminator kind not found in the attributes` for a pet of no kind, and
`Attribute cage not found` for a pet of the arm IN.

**Effect.** A caller of the form with `spec` learns that the match is wrong, and learns no name and no
cause. For a discriminator that can be absent the text names a rule that the match does not break.
A match with `spec` and a discriminator that is a name has one deep member of the constraint,
'DiscriminatedSchema', and the exact check that holds the precise refusals runs only after the
constraint passes. Two forms were measured on 2026-11-23 and not built. A shallow member that takes
the match clears the 21 ids, and raises the attest pin of 18530 to 21444, 15.7 percent above a
limit of 10 percent. The form also loses two refusals of a call that gives the schema as a type
argument, because only the constraint checks such a call. A constraint without the deep member
loses the contextual type of a transform in an arm, and gives 11 compile errors in 3 spec files.

**Pin.** The baseline of the type bridge, formal/scripts/type_bridge_baseline.txt, holds 21 ids of
the group construct: 15 with the prefix site, where the error starts at an arm name or at the whole
match and not at the name that the draw states, and 6 with the prefix text, where the message holds
the rule of another refusal. src/codec/spec/key/match.spec.ts pins each refusal, with
no text.

---

## Suspected: the rows of a path in the type bridge compare the kind of a value, and no value of the same kind

**Observation.** `src/codec/lean/typeVectors.ts` writes two rows for the decoded type of a codec at a
path. The first row holds one value that the codec draws, and the type must accept the value. The
second row holds one value of another kind, and the type must refuse the value: the numeral '1'
where the draw is a number, and the number 1 otherwise. A decoded type that is widened from a
literal to the base type gives the same verdict on each row. Measured 2026-11-12 with
`tsc --noEmit` on TypeScript 7 and `npx vitest --run`, for the path `['kind']` of
`object({ kind: string('DOG'), name: string })`:

                                    the decoded type, 'DOG'    the widened type, string
    the first row, 'DOG'            builds                     builds
    the second row, 1               refused                    refused
    a text of another literal       refused                    builds

**Effect.** Not established. The measurement holds the two types side by side, and no change of
the decoded type ran against the bridge. If a change widens the decoded type at a path from a
literal to the base type, the two rows give the verdict of today.

**Pin.** None.

---

## Known: the type of an item and of a change checks the names only for an entry with no codec, and a value typed as the entity passes that check

**Observation.** With a codec, the types of toEntry, unsafeToEntry, keyUpdates and
unsafeKeyUpdates check no name. The codec refuses a name that it does not write, at run time,
as a CodecError value. Without a codec, the type refuses a name that the entity does not hold, at
each depth, against the member of a union that the value chooses, and the run time writes each
name of the item. The type reads the static type of the argument. A value typed as the entity, a
cast, and an argument whose type is a union of objects pass the check. Measured 2026-12-08 with a
probe under `npx vitest --run` and `tsc --noEmit` on TypeScript 7:

    type Dog = { kind: 'dog'; petId: string; bark: string }
    type Cat = { kind: 'cat'; petId: string; lives: number }
    const Plain = tableEntry<Dog | Cat>()({ PK: ['petId'] })
    const wide = { kind: 'dog' as const, petId: 'p', bark: 'x', lives: 1 }
    const dog: Dog = wide

    Plain.toEntry(dog)
      type checker: builds
      entry:        holds lives: 1
    Plain.toEntry(given(true)), with given returning a dog with lives, or a cat
      type checker: builds
      entry:        holds lives: 1

**Effect.** With a codec, a caller learns of a wrong name at run time, as a value. Without a codec,
an entry can hold a name that the entity does not declare. The check of a union entity costs a
product of its members at each call, so the codec, which owns the names, keeps that cost off the
call.

**Pin.** `src/codec/spec/key/exact.spec.ts` and `src/codec/spec/key/entry.spec.ts` pin the refusals
of the type for an entry with no codec, and the refusals of the codec at run time. None pins the
pass of a value typed as the entity.

---

## Partially mitigated: keyUpdates of an entry with no codec gives the empty patch for a change at a name that the entity does not hold, behind a cast

**Observation.** The type of the change of keyUpdates refuses a name that the entity does not hold.
An entry with a codec refuses the same name at run time, with the refusal of the codec. An entry with
no codec holds no fact that tells a name that the entity holds from a name that the entity does not
hold, so the run time refuses only a name that is no path, or that holds a position.
Measured 2026-11-19 with `npx vitest --run src/codec/spec/update/refusals.spec.ts`:

    type OwnedPet = { petId: string; note: string; owner: { name: string } }
    const Pets = tableEntry<OwnedPet>()({ PK: ['petId'], GSI1PK: ['owner.name'] })

    Pets.keyUpdates({ ghost: 1 })
      type checker: refused, 'ghost' does not exist in the type of the change
      runtime:      gives { set: {}, remove: [] }

    Pets.keyUpdates({ note: 'n' })
      type checker: builds
      runtime:      gives { set: {}, remove: [] }

**Effect.** In code with no type check, a change at a name that the caller wrote wrong gives a patch
that changes no key, and no error, where the entry has no codec.

**Pin.** `src/codec/spec/key/exact.spec.ts` pins the refusal of the type.
`src/codec/spec/update/refusals.spec.ts` pins the empty patch of the entry with no
codec, and the refusal of the codec.

---

## Partially mitigated: keyUpdates of an entry with no codec builds a key from an object that no codec reads

**Observation.** With a codec, keyUpdates asks the codec of each changed name for the value, and
refuses a value that the codec refuses. The type refuses a name in excess at each depth. An entry
with no codec holds no codec to ask, so the run time checks no value. Measured 2026-11-19 with
`npx vitest --run src/codec/spec/update/refusals.spec.ts`:

    type OwnedPet = { petId: string; note: string; owner: { name: string; alias?: string } }
    const Plain = tableEntry<OwnedPet>()({ PK: ['petId'], GSI1PK: ['owner.name'] })

    Plain.keyUpdates({ owner: { name: 'b', alias: 'k', ghost: 'n' } } as never)
      type checker: refused without the cast, 'ghost' is in excess
      runtime:      gives { set: { GSI1PK: { S: 'NAME#b' } }, remove: [] }

**Effect.** In code with no type check, a change that carries a wrong value gives a key patch and
no error, where the entry has no codec.

**Pin.** `src/codec/spec/update/refusals.spec.ts` pins the patch of the entry with no
codec, and the refusal of the codec.

---

## Known: a key row of the gate gives the model a tagged, transform or default component, and the read of a path, as the emitter evaluated them

**Observation.** A leaf of a key row holds each plain component as the name and the label, as an item
row does: the model reads the item of the row and applies the rule of the empty text. A leaf that
holds a component with a tag, a transform or a default holds each component as a constant that the
emitter evaluated, and the emitter states the read of the item and the rule of the empty text for
those. The model has no `Part` for a tag, and a transform is an opaque function. A path is read by
the emitter, which writes the flat name and the text in the item of the row. A leaf that mixes the
two kinds stays one constant leaf. Measured with `EMIT_LEAN_REFUSALS=1 npx vitest --run
src/codec/lean/lean.key.spec.ts`, on `formal/.keys.lean`:

    leaves of the key rows, before    7860 '.leaf (.const', 40 `Part.named`
    leaves of the key rows, after     3060 '.leaf (.const', 7204 `Part.named`
    rows of 'keyRows', before         4556
    rows of 'keyRows', after          6408

**Effect.** For a leaf of tagged, transform or default components, and for the read of a path, the
model checks the join, the separator and the read of the key on the constants of the emitter. The
statement of the read of the item and of the rule of the empty text for these has its place in the
emitter, and not in the model. A `Part` for a tag needs a new definition in the model.

**Pin.** The test 'reads each outcome of the builder as the model states it' of
`src/codec/lean/lean.key.spec.ts` pins the two rules of the emitter against the builder for the
constant leaves, and pins the rule of the oracle for the plain leaves. The test fails on a tree where
the oracle reads the empty text as a present part, and on a tree where the label of a path is the
whole name.

---

## Known: the type of a partial key admits a hole, where the run time gives an error value

**Observation.** A partial key is a position: the count `k` of the leading components that print. The
run time gives an error value for a hole, which is a component that prints after one that does not.
The type of the argument states each component as optional, and the type of the result is a union of
the prefixes that the builder can print. So the type names the prefix before an absent component,
where the run time gives the error value. The type has no success value for a key of no component:
the result is `never`, as the run time refuses that key. The type of a closed key states the tag of
the next component and the separator, and agrees with the run time. Measured 2026-11-17 with
`tsc --noEmit` on TypeScript 7 and `npx vitest --run`, with the entry Pets of
`key/partial.spec.ts`:

    Pets.key('GSI1SK', { species: 'CAT', breed: undefined as Breed | undefined, age: 3 }, { allowPartial: true })
      type checker: builds, 'SPECIES#CAT' | 'SPECIES#CAT#BREED#PUG#AGE#3' | 'SPECIES#CAT#BREED#LAB#AGE#3'
      runtime:      CodecError, "'age' is given and 'breed' before it is not, so a partial key would drop 'age'"

**Effect.** A caller reads a string type and gets an error value. The type cannot refuse the hole of
a component typed 'X | undefined', because that component is a hole only where it is absent. The call
that the type decides is a first component typed as absent only, and a component typed 'undefined'
only before a component typed as present. A refusal of those calls at the argument is sound, and it
was not built. A walker that reads the case of each component, with an intersection on the parameter,
raised the attest pin of 8419 by 19.3 percent and the pin of 22543 by 10.9 percent, and the other
pins by 3.2 percent or less, against a limit of 10 percent. A form of the argument as a union of the
leading sets raised seven pins by 5 percent or more and gave 19 compile errors in 3 spec files.

**Pin.** `src/codec/spec/key/partial.spec.ts`, `key/text.spec.ts` and
`key/depth.spec.ts` pin the type of each call and the error value of the run time in the same
test.

---

## Partially mitigated: the type of a key accepts a component that reads a legacy, where construction refuses the component

**Observation.** A key addresses one item. A `legacy` reads two stored forms as one value. A key
component that reads a `legacy` therefore prints two keys for one identity. Measured 2026-12-04 on
a table entry with PK `['status']`, where status is a `legacy` from `string('old')` to
`string('new')`, before the refusal existed:

    fromItem of a row stored with PK STATUS#old    status 'new'
    keyCondition({ status: 'new' })                 sends STATUS#new only
    toEntry(fromItem(that row))                     PK STATUS#new, a second item; the first stays

Construction now refuses each such component, in the list form, the whole-attribute form and the
transform form, on the table key and on an index key. The refusal is a RotoriseError from
noLegacy in `src/Rotorise.ts`.

**Effect.** A caller cannot build the entry, so no item splits. What remains: the type of the key
config accepts the component, and the caller learns of the refusal at run time. A type twin of the
refusal over the key path failed the attest baseline of `src/Rotorise.spec.ts`. Measured 2026-12-04
on 6c0fda41 with `npx vitest --run src/Rotorise.spec.ts`, with the twin in ValidateLeaf,
RefuseComponent and ValidateComponents:

    clean:     15 passed
    the twin:  1 failed, "exceeded baseline by 15.52% (threshold is 10%)", in "path from infer then toString"

So the type states nothing.

**Pin.** `src/codec/spec/key/row.spec.ts`, the block "a key component that reads a legacy", pins
the refusal for each form and a control. The rows p309b_a_refusal_off,
p309b_b_list_component_unchecked and p309b_c_whole_attribute_unchecked of
`scripts/mutants.tsv` each die. No test pins the type, because the type does not refuse.

---

## Partially mitigated: an ADD or a DELETE that a caller builds on a set under a legacy leaves two forms in one set

**Observation.** Rotorise builds no update expression. A caller builds an ADD with `path()` and
the value of `at(...).unsafeEncode`, and that value holds the current form only. DynamoDB applies
the ADD to the stored set, which can still hold the older form. decode refuses the result.
Measured 2026-12-04 with a scratch spec under `npx vitest --run`, on an item whose `tags` is a
`legacy` from `set(string('old', 'c'))` to `set(string('new', 'b'))`:

    at(Item, ['tags']).unsafeEncode(new Set(['b']))    {"SS":["b"]}
    unsafeDecode of a row with tags SS[old,c,b]        refused, "no encoding could read this
                                                       attribute; tried the current one and one older"

An ADD of SS[b] to a stored SS[old,c] gives SS[old,c,b], because an ADD forms the union of the two
sets. The scratch spec did not run DynamoDB, so that step is the documented rule and no measurement.

**Effect.** Not established. The row reads as a refusal until a write of the whole attribute
replaces the set. Each read of the item fails in that interval. No caller of the repository is known
to build such an ADD. The docstrings of `legacy` and `at` state the rule: until every row holds
`current`, only a write of the whole attribute is safe.

**What is mitigated.** A set of a `legacy` element reads the alias at each member, in the carrier
of the current term. Measured 2026-12-05 with a scratch spec under `npx vitest --run`, on the
same two literal domains declared at the element:

    set(legacy element) reads SS[old,c,b]        {new, b}
    legacy around the whole set reads SS[old,c,b] refused, "no encoding could read this attribute;
                                                  tried the current one and one older"

What remains. A legacy around the whole set still refuses the set that an ADD leaves, and a change
of carrier needs that form. A DELETE built from the current encoding removes the current member
only. An older member of the same value stays, and the set still reads the value. That DELETE step
is the documented rule of DynamoDB and no measurement.

**Pin.** The set spec pins the read of a mixed set at a legacy element: "reads a mixed set that
merges nothing". No test builds the ADD or the DELETE, because DynamoDB applies them and the
repository has no DynamoDB in its tests.

## Known: the type of a fit answers unknown past 14 recursive entries

**Observation.** BelowDepth in `src/codec/separation.ts` is `Repeat<14>`. BelowT answers `'u'`
when the list of reference pairs that it has entered reaches that length. Measured 2026-12-06 in the
container on a chain of 16 recursive entries: with the bound at 15 or 16, `tsc --noEmit` fails with
TS5115 (instantiations appear infinitely circular). With the bound at 14, the fit answers `'u'`.

**Effect.** A fit past the depth answers `'u'`, and a slice keeps an option that answers `'u'`. So a
schema that needs more than 14 recursive entries keeps an option in the type that the run time can
drop. The compiler limit forces the bound, so a greater depth is not available.

**Pin.** `src/codec/spec/slice/fit.spec.ts` decides a fit that enters 13 entries and answers `'u'` for
a fit that enters 14. With the bound at 13, 15 or 16, `tsc --noEmit` fails on that test.

## Known: a refused compare of two entries passes the depth limit, and changes a key type in another file

**Observation.** The checker relates two entries by their type arguments, and each argument is
invariant by annotation. Where an argument differs, the checker refuses, and then relates the two
bodies member by member to elaborate the error. That walk relates two generic signatures of `key`,
and the relation unrolls the key type past the depth limit of the compiler. Measured 2026-12-08 on
the packed tarball, in a consumer project with `skipLibCheck: true`, where loose has the type
`TableEntryDefinition<{ id: string; n: number }, S, '#'>`:

    const held: TableEntryDefinition<{ id: string; n: number | string }, S, '#'> = loose
      TypeScript 7.1.0-beta:   TS2322, then TS5114 and TS5115, instantiations of 'OptimizedBuiltKey'
                               and 'ProcessKey' appear infinitely circular
      TypeScript 6.0.3:        TS2322, then TS2589

The same compare in a conditional type, where the checker elaborates no error, gives the false branch
with no error. Two generic signatures of `key` do not relate member by member: two type parameters
of the method, for the spec and for the config, appear in no parameter of the call, so the checker
fixes them to their defaults on one side only.

**Effect.** A refusal carries errors that name no cause. The walk also changes a type in another
file. With `const held: TableEntryDefinition<Toy, Spec, '#'> = loose` in `src/Rotorise.spec.ts`,
where loose has the type `TableEntryDefinition<Toy, Spec, string>`, `tsc --noEmit` on TypeScript
7.1.0-beta also refuses `src/codec/spec/key/path.spec.ts`: the key of
`Notes.unsafeKey('SK', { meta: { grams: 255 } })` types as the literal `255` where the spec expects
`string`. The line under `@ts-expect-error` gives the same result. The same compare in a conditional
type leaves the other file clean. The trigger is a line that the checker refuses, so a program that
compiles holds no trigger.

**Pin.** None. The repository holds no such line, because the line changes the result of another
spec.
