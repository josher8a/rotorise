import Calculus.Dynamo.Witness.ScopeRefutations

/-!
# The "Do not hold" table of `≡`, refuted

Nine rows of the equations assert that a rewrite *fails*. The rows over closed codecs live in
`Dynamo/Witness/ScopeRefutations.lean` (`Closed.not_equiv_union_extend` and the rows after it).
This file holds the witnesses at `Codec`, which read no term.

A note on what refuting one of these means. `Codec.Equiv` is `≡` — same held set,
same member, `e` and `p` agreeing *where both are defined*. So the cheapest honest
refutation is usually a held-set separation: one side holds a value the other does not.
That is stronger than an `e`/`p` disagreement would be, because `≡` deliberately tolerates
a shrinking domain but never a differing `T`.

The independence of the codec laws is here too, and for the same reason: it is a claim that something
*fails*, so its evidence is a counter-model and not a proof.
-/

namespace Calculus

/-! ## The three codec laws are independent

The codec laws are (R), canonical reads, and (W). Independence *is* a family of counter-models: for
each law, a codec satisfying the other two and failing that one.

They are stated at `Codec`, not at `Term`, which is what makes this independence rather than
a remark about the terms that happen to exist: a law the language cannot violate is still a
law the definition does not imply. Each is as small as `𝔸` allows — a pair of partial
functions on strings, `T` everything, and a member named only where the law needs one.

`cM` is the codec between `LawfulCore` and `Lawful`: every read value is writable, and the
write lands on another attribute. That is the same residue `alternate reader` leaves. -/

/-- **(R) fails alone.** Every string is written to one attribute, so the write forgets which
    string it was; nothing else notices. -/
def cR : Codec :=
  Alg.Codec.ofEP (T := fun _ => True)
    (μ := some Member.S)
    (e := fun v => (match v with | .str _ => some (.s "x") | _ => none))
    (p := fun a => (match a with | .s "x" => some (.str "a") | _ => none))

/-- `cR` loses the value: `"b"` is written and `"a"` is read back. -/
theorem cR_notR : ¬ (∀ {t a}, cR.e t = some a → cR.p a = some t) := by
  intro h; have := @h (.str "b") (.s "x") rfl; simp [cR] at this
/-- …but every read value writes the attribute it was read from. -/
theorem cR_canon : ∀ {a t}, cR.p a = some t → cR.e t = some a := by
  intro a t h; cases a <;> simp [cR] at h; split at h <;> simp_all [cR]; subst_vars; rfl
/-- …and the declared member is the only one written. -/
theorem cR_W : ∀ {μ}, cR.μ = some μ → ∀ {t a}, cR.e t = some a → a.member = μ := by
  intro μ hμ t a h; cases t <;> simp [cR] at h hμ; subst h; subst hμ; rfl

/-- **(C) fails alone.** Reads every `S`, writes only `"a"` — so `p` escapes `dom(e)`. -/
def cC : Codec :=
  Alg.Codec.ofEP (T := fun _ => True)
    (μ := some Member.S)
    (e := fun v => (match v with | .str "a" => some (.s "a") | _ => none))
    (p := fun a => (match a with | .s s => some (.str s) | _ => none))

/-- `cC` retracts on the one value it writes. -/
theorem cC_R : ∀ {t a}, cC.e t = some a → cC.p a = some t := by
  intro t a h; cases t <;> simp [cC] at h; split at h <;> simp_all [cC]; subst_vars; rfl
/-- …and names its member. -/
theorem cC_W : ∀ {μ}, cC.μ = some μ → ∀ {t a}, cC.e t = some a → a.member = μ := by
  intro μ hμ t a h; cases t <;> simp [cC] at h hμ; split at h <;> simp_all []; subst_vars; rfl
/-- …but `"b"` is readable and not writable, which breaks canonical reads and nothing else. -/
theorem cC_notCanon : ¬ (∀ {a t}, cC.p a = some t → cC.e t = some a) := by
  intro h; have := @h (.s "b") (.str "b") rfl; simp [cC] at this

/-- **(W) fails alone.** A bijection on its domain that declares `μ = S` and writes `"z"` to
    `BOOL`. The pair is as well behaved as a pair can be; only the *declaration* is a lie. -/
def cW : Codec :=
  Alg.Codec.ofEP (T := fun _ => True)
    (μ := some Member.S)
    (e := fun v =>
      (match v with | .str s => if s = "z" then some (.bool true) else some (.s s) | _ => none))
    (p := fun a =>
      (match a with
       | .bool true => some (.str "z")
       | .s s => if s = "z" then none else some (.str s)
       | _ => none))

/-- `cW` writes `⟨BOOL, true⟩` while naming `S`. -/
theorem cW_notW : ¬ (∀ {μ}, cW.μ = some μ → ∀ {t a}, cW.e t = some a → a.member = μ) := by
  intro h; have := @h .S rfl (.str "z") (.bool true) (by simp [cW]); simp at this
/-- …and is a retraction all the same: the two branches are disjoint by construction. -/
theorem cW_R : ∀ {t a}, cW.e t = some a → cW.p a = some t := by
  intro t a h
  cases t <;> simp only [cW, Alg.Codec.ofEP_e] at h
  case s s =>
    split at h
    · next hz => subst hz; cases h; rfl
    · next hz => cases h; simp only [cW, Alg.Codec.ofEP_p]; rw [if_neg hz]
  all_goals exact absurd h (by simp)
/-- …and every read value writes the attribute it was read from. -/
theorem cW_canon : ∀ {a t}, cW.p a = some t → cW.e t = some a := by
  intro a t h
  cases a <;> simp only [cW, Alg.Codec.ofEP_p] at h
  case s s =>
    split at h
    · exact absurd h (by simp)
    · next hz => cases h; simp only [cW, Alg.Codec.ofEP_e]; rw [if_neg hz]
  case bool b =>
    cases b
    · exact absurd h (by simp)
    · cases h; simp [cW]
  all_goals exact absurd h (by simp)

/-- **Definedness without canonical reads.** Declares no member, and reads `⟨BOOL, true⟩` back
    as a string it writes to `S` — so a stored `BOOL` becomes an `S` on the way through. -/
def cM : Codec :=
  Alg.Codec.ofEP (T := fun _ => True)
    (μ := none)
    (e := fun v => (match v with | .str s => some (.s s) | _ => none))
    (p := fun a =>
      (match a with | .s s => some (.str s) | .bool true => some (.str "z") | _ => none))

/-- `cM` retracts. -/
theorem cM_R : ∀ {t a}, cM.e t = some a → cM.p a = some t := by
  intro t a h; cases t <;> simp [cM] at h; subst h; rfl
/-- …and everything readable re-encodes. -/
theorem cM_C : ∀ {a t}, cM.p a = some t → (cM.e t).isSome := by
  intro a t h
  cases a <;> simp only [cM] at h
  case s s => cases h; rfl
  case bool b =>
    cases b
    · exact absurd h (by simp)
    · cases h; rfl
  all_goals exact absurd h (by simp)
/-- (W) holds vacuously, which is the only way a `⊤`-membered codec can satisfy it. -/
theorem cM_W : ∀ {μ}, cM.μ = some μ → ∀ {t a}, cM.e t = some a → a.member = μ := by
  intro μ hμ; exact absurd hμ (by simp [cM])
/-- So the three that hold are exactly `LawfulCore` — the same residue `alternate reader` leaves. -/
theorem cM_core : LawfulCore cM := ⟨cM_R, cM_C, cM_W⟩
/-- …and canonical reads are what is left to break: `⟨BOOL, true⟩` reads as `"z"` and re-writes
    to `⟨S, "z"⟩`. -/
theorem cM_notCanon : ¬ (∀ {a t}, cM.p a = some t → cM.e t = some a) := by
  intro h; have := @h (.bool true) (.str "z") rfl; simp [cM] at this

/-- **A restriction of the attributes breaks the core law** where the predicate is not closed under
    the migration: `cM` reads `BOOL true` as `"z"`, and writes `"z"` to `S "z"`, which the
    predicate refuses. So the read value is not writable. -/
theorem refine2_breaks_core :
    ¬ LawfulCore (Alg.refine2 cM (fun _ => true) fun a => match a with | .bool _ => true | _ => false) := by
  intro h
  have hp : (Alg.refine2 cM (fun _ => true)
      fun a => match a with | .bool _ => true | _ => false).p (.bool true) = some (.str "z") :=
    Alg.refine2_f.mpr ⟨rfl, rfl, rfl⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.canon hp)
  obtain ⟨-, he, hq⟩ := Alg.refine2_f.mp hb
  have hbz : b = .s "z" := by simp [cM] at he; exact he.symm
  subst hbz
  exact nomatch hq

/-! ## The set square needs its read

A set reads its stored set into one kind of value. An element can read two kinds from one stored
member, so the set refuses a stored set that each element migrates. -/

/-- The numeral `1` of the mixed element. -/
def mixedOne : WFNumeral := WFNumeral.of "1"
/-- The numeral `2` of the mixed element. -/
def mixedTwo : WFNumeral := WFNumeral.of "2"

/-- **An element that reads two kinds of value.** The element stores numbers, reads `1` as a number
    and `2` as a string, as the library's `union([number(1), decimal('2')])` does. -/
def mixedElem : Codec :=
  Alg.Codec.ofEP (fun _ => True) (some .N)
    (fun v => match v with
      | .n d => if d = mixedOne then some (.n mixedOne) else none
      | .s t => if t = "2" then some (.n mixedTwo) else none
      | _ => none)
    (fun a => match a with
      | .n d => if d = mixedOne then some (.n mixedOne) else if d = mixedTwo then some (.s "2") else none
      | _ => none)

/-- The two numerals differ. -/
theorem mixedOne_ne_mixedTwo : mixedOne ≠ mixedTwo := by decide

/-- `mixedElem` keeps the core laws. -/
theorem lawfulCore_mixedElem : LawfulCore mixedElem where
  retract {t a} he := by
    simp only [mixedElem, Alg.Codec.ofEP_e, Alg.Codec.ofEP_p] at he ⊢
    split at he
    · split at he
      · cases he; subst_vars; simp
      · exact nomatch he
    · split at he
      · cases he; subst_vars; simp [mixedOne_ne_mixedTwo.symm]
      · exact nomatch he
    · exact nomatch he
  canon {a t} hp := by
    simp only [mixedElem, Alg.Codec.ofEP_e, Alg.Codec.ofEP_p] at hp ⊢
    split at hp
    · split at hp
      · cases hp; simp
      · split at hp
        · cases hp; simp
        · exact nomatch hp
    · exact nomatch hp
  writes {m} hμ {t a} he := by
    obtain rfl : m = .N := (Option.some.inj hμ).symm
    simp only [mixedElem, Alg.Codec.ofEP_e] at he
    split at he
    · split at he
      · cases he; rfl
      · exact nomatch he
    · split at he
      · cases he; rfl
      · exact nomatch he
    · exact nomatch he

/-- The migration of `mixedElem` keeps the member: it reads numbers only and writes numbers. -/
theorem mixedElem_keeps (m : Member) : Alg.MigKeeps mixedElem fun a : Attr => a.member = m :=
  fun {a b} hq hm => by
    obtain ⟨t, hp, he⟩ := Alg.Codec.mig_eq_some.mp hm
    simp only [mixedElem, Alg.Codec.ofEP_e, Alg.Codec.ofEP_p] at hp he
    have ha : a.member = .N := by
      split at hp
      · rfl
      · exact nomatch hp
    have hb : b.member = .N := by
      split at he
      · split at he
        · cases he; rfl
        · exact nomatch he
      · split at he
        · cases he; rfl
        · exact nomatch he
      · exact nomatch he
    rw [hb, ← ha]; exact hq

/-- **The set square needs its read**: the set of `mixedElem` refuses to read the stored set
    `{1, 2}`, because no kind holds the two values that the elements read. The library reads the
    same attribute as a JavaScript set of a number and a string. -/
theorem set_mixedElem_refuses :
    ((setCodec mixedElem).p (.ns (NEFinset.of mixedOne {mixedTwo}))).isNone = true := by rfl

/-- …and each element of `{1, 2}` migrates, so the image of the migration is defined. -/
theorem mixedElem_image :
    (neSetImage (fun x => (mixedElem.mig (SetKind.number.elem.into x)).bind SetKind.number.elem.out)
      (NEFinset.of mixedOne {mixedTwo})).isSome = true := by rfl

/-! ## `legacy(c, r)` breaks canonical reads, and `e ∘ p ≢ id`

Two rows, one witness. A migration reads an attribute that the codec does not write, so the
value it reads writes another attribute. So an `alternate reader` attribute
cannot be an index key. -/

/-- Reads an `N` into a string value — so the re-encoding lands on `S`. -/
def migrateNtoS : Attr → Option Value
  | .n _ => some (.str "x")
  | _ => none

/-- `string` with `migrateNtoS` as its alternate reader. -/
def migration : Codec := (baseCodec .string).extendRead migrateNtoS

theorem legacy_p_n : migration.p (.n (.of "1")) = some (.str "x") := rfl

theorem legacy_e_x : migration.e (.str "x") = some (.s "x") := rfl

/-- An alternate reader breaks canonical reads. The migration reads `N` and writes `S`. -/
theorem legacy_breaks_MP : ¬ Lawful migration := by
  intro h
  have hc := h.canon legacy_p_n
  rw [legacy_e_x] at hc
  cases hc

/-- `e ∘ p ≢ id` — equality holds only on `Can(c)`, and this attribute is off it. -/
theorem e_comp_p_ne_id :
    ∃ (c : Codec) (a : Attr) (v : Value), c.p a = some v ∧ c.e v ≠ some a :=
  ⟨migration, .n (.of "1"), .str "x", legacy_p_n, by
    rw [legacy_e_x]; intro hc; exact nomatch hc⟩

/-! ## `optional(optional(c))` — not derivable, by construction

This row needs no theorem, and could not have one: it is enforced by the syntax. `ObjectSlot`
(Term.lean) has two constructors — `req` and `optional` — and every one takes a
`Term`. None takes an `ObjectSlot`, so `optional(optional(c))` cannot be written down.
An alternate reader (`Codec.extendRead`) is outside a slot. An `ObjectSlot` always carries a
current `Term`.

That is the stratification the specification asks for, and the model gets it from
the type rather than from a side condition — which is the stronger place to get it. It is
also `C3`'s sharpest test for a port: a library that lets `optional(c)` appear where a
codec is expected has no corresponding `Term`, and the mapping fails there rather than
quietly succeeding.
-/

/-! ## `≡` is not transitive

Not a row of the table of `≡` — a property of `≡` itself. `Codec.Equiv.refl` and `Codec.Equiv.symm` are
proved over any carriers; `trans` is absent, and this is why. `≡` is presented as an
equational theory and the conformance standard asks a port to exhibit `Codec.Equiv`, so a
reader is entitled to assume the relation chains. It does not,
and nothing said so.

The mechanism is the tolerance the header above describes: `≡` compares `e` and `p` only
*where both are defined*, so a codec whose `e` is nowhere defined agrees with everything.
Put one in the middle and it relates two codecs that disagree outright.

The witness is at `Codec` level, which is the level the relation `≡` lives at: the rows of `≡` are
stated over any carriers, about combinators and not about `Closed.meaning`. What keeps it
from being a degenerate artifact is that **all three codecs are `Lawful` and on their
`Carrier`**, and the held set is not empty: the failure survives every hypothesis the codec laws
impose on a pair. It uses only the licence the codec laws grant explicitly — a term's `e` does
whatever it likes off `T` — and the fact that `Carrier` bounds `dom(e)` by `T` without
requiring the converse.

What is *not* settled here: whether `≡` chains when both ends are the meanings of typed closed
codecs. The middle codec below holds `null` and writes nothing, and no typed closed codec does
that, so this refutation does not decide the restricted question. -/

/-- Writes `null` as `S "A"`, and reads only that attribute — lawful, and on its carrier. -/
def cA : Codec :=
  Alg.Codec.ofEP (T := fun v => v = .null) (μ := none)
    (e := fun v => match v with | .null => some (.s "A") | _ => none)
    (p := fun a => match a with | .s x => if x = "A" then some .null else none | _ => none)

/-- The same, at `S "B"`. It disagrees with `cA` on the one value both write. -/
def cB : Codec :=
  Alg.Codec.ofEP (T := fun v => v = .null) (μ := none)
    (e := fun v => match v with | .null => some (.s "B") | _ => none)
    (p := fun a => match a with | .s x => if x = "B" then some .null else none | _ => none)

/-- The middle: the same held set, and no `e` or `p` anywhere. Every codec law is vacuous
    on it, which is exactly what makes it `≡` to both of the others. -/
def cMid : Codec :=
  Alg.Codec.ofEP (T := fun v => v = .null) (μ := none) (e := fun _ => none) (p := fun _ => none)

theorem lawful_cA : Lawful cA := by
  refine .ofRC ?_ ?_ ?_
  · intro t a he; cases t <;> simp_all [cA]; subst_vars; simp
  · intro a t hp
    cases a with
    | s x =>
      simp only [cA, Alg.Codec.ofEP_p] at hp
      split at hp
      · next hx => cases hp; subst hx; rfl
      · exact nomatch hp
    | _ => simp [cA] at hp
  · intro μ hμ; exact nomatch hμ

theorem lawful_cB : Lawful cB := by
  refine .ofRC ?_ ?_ ?_
  · intro t a he; cases t <;> simp_all [cB]; subst_vars; simp
  · intro a t hp
    cases a with
    | s x =>
      simp only [cB, Alg.Codec.ofEP_p] at hp
      split at hp
      · next hx => cases hp; subst hx; rfl
      · exact nomatch hp
    | _ => simp [cB] at hp
  · intro μ hμ; exact nomatch hμ

theorem lawful_cMid : Lawful cMid := by
  refine .ofRC ?_ ?_ ?_ <;> intros <;> simp_all [cMid]

theorem carrier_cA : Carrier cA where
  domE := by intro v a he; cases v <;> simp_all [cA]
  ranP := by intro a v hp; cases a <;> simp_all [cA]

theorem carrier_cB : Carrier cB where
  domE := by intro v a he; cases v <;> simp_all [cB]
  ranP := by intro a v hp; cases a <;> simp_all [cB]

theorem carrier_cMid : Carrier cMid := by
  refine ⟨?_, ?_⟩ <;> intros <;> simp_all [cMid]

/-- The two hops. Both hold because `cMid` never writes and never reads, so the two
    agreement clauses of `≡` have no input to disagree on. -/
theorem equiv_cA_cMid : Codec.Equiv cA cMid := by
  refine ⟨fun _ => Iff.rfl, rfl, ?_, ?_⟩ <;> intros <;> simp_all [cMid]

theorem equiv_cMid_cB : Codec.Equiv cMid cB := by
  refine ⟨fun _ => Iff.rfl, rfl, ?_, ?_⟩ <;> intros <;> simp_all [cMid]

/-- And the composite fails: both write `null`, to different attributes. -/
theorem not_equiv_cA_cB : ¬ Codec.Equiv cA cB := by
  intro h
  have hab : (Attr.s "A") = Attr.s "B" := h.writes (v := .null) rfl rfl
  simp at hab

/-- **`≡` is not transitive**, and the counterexample is lawful throughout. -/
theorem not_equiv_trans :
    ¬ ∀ c d e : Codec, Codec.Equiv c d → Codec.Equiv d e → Codec.Equiv c e :=
  fun h => not_equiv_cA_cB (h _ _ _ equiv_cA_cMid equiv_cMid_cB)

/-! ## `(literal-N)`'s `ℓ ⊆ D`, and what it refuses

`(number)` gates on the numeral domain `Numerals`. `(literal-N)` carries the same bound, and the bound is
the value carrier: `Value.num` carries a `WFNumeral`.

It is the same set on both rules: **what DynamoDB accepts**, `Numeral.WF` of the text the
value is written as. `literal` writes its values' own digits, so a double outside that domain
would be written to an attribute `𝔸` has no point for, which is the one thing a term may
never do. IEEE-754 has such doubles: NaN and 1e400 have no numeral that DynamoDB stores. -/

/-- **`literal-N` is a refinement of `number`, with nothing asked for.** The bound `ℓ ⊆ D` is
    the value carrier's, so the containment holds of every literal and of every value. -/
theorem literalN_sub_number (y : WFNumeral) :
    ∀ v, (literalCodec .number y).T v → (baseCodec .number).T v := by
  rintro v rfl
  rfl

/-! ### The rule `(literal)` at `number`: no refutation is statable

The premise line of `(literal)` is `⊢ g : T ⇝ μ, g ground; ℓ₁ … ℓₙ ∈ T`, and at `g = number` the base's held
set *is* `D`, so the rule already requires `ℓ ⊆ D`.

A refutation that the premise is load-bearing needs a value outside `D` to point at.
`Value.num` carries `WFNumeral`, so no such value exists: the gate is the value's carrier, and
`ℓ ⊆ D` is true of everything that can be written down. "This cannot be derived" and "this
cannot be written" are one claim, and a refutation needs a representable counterexample. -/

/-! ## `union(opaque, c)` is never separable

Not one of the nine rows of `≡`, and not a row of the admission. The meaning of `opaque` writes
every value (`Closed.opaq_total`) and reads every attribute (`Closed.opaqA_total`). The separation of
`(union)` offers two routes on the value side, a disjoint kind or a disjoint write domain, and two on
the attribute side, a distinct named member or a disjoint read row. A `⊤` on every one of the four
is not a weak option; it is an **absorbing** one, in the sense `unknown | T` is absorbing in
TypeScript.

So **an `opaque` never separates from an option that admits anything.** The kind and member
disjuncts are structurally unavailable, so a single shared value or attribute is enough.
The fact holds in both argument orders, because the kind and the member of an `opaque` are `⊤`. -/
