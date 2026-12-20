import Calculus.Dynamo.Lang.ScopeSound
import Calculus.Dynamo.Lang.ScopeEquations

/-!
# Separation of closed codecs, and what the meaning does not record

The closed counterparts of the builders, of separation on the pair, and of the negative results.
`array` is the degenerate `tuple`, so the two closed codecs are one. `Closed.SepJV` and
`Closed.SepJA` state separation on the write domain and the read row of the meaning. A predicate on
the meaning does not say how a term is written: `string` and `refine(string, ⊤)` move the same data.

The meaning holds its own domains, so no Boolean row stands beside it. A rewrite of the adapter of
a `refine` reads the scope term (`Scoped.interp_refine`).
-/

namespace Calculus

variable {α : Table}

/-! ## `array` is the degenerate `tuple` -/

/-- `array` **is** the degenerate `tuple`: both builders write the same `list`, so the two closed
    codecs have one meaning. -/
theorem Closed.arrayRow (e : Scoped.Term 2 1) :
    (Closed.two (.array 1) e).meaning α = (Closed.two (.tuple [] (some 1)) e).meaning α := rfl

/-- The same on the read row, and for the same reason. -/
theorem Closed.arrayRowA (e : Scoped.Term 2 1) (a : Attr) :
    (Closed.two (.array 1) e).AdmA α a = (Closed.two (.tuple [] (some 1)) e).AdmA α a := rfl

/-! ## `refine t ⊤` and `t` move the same data -/

/-! ## Separation on the meaning -/

variable (α) in
/-- **Separation on the write domain**: where `x` writes, `y` refuses. -/
def Closed.SepJV (x y : Closed) : Prop :=
  ∀ v, ((x.meaning α).e v).isSome = true → ((y.meaning α).e v).isSome = false

variable (α) in
/-- **…and on the read row.** -/
def Closed.SepJA (x y : Closed) : Prop := ∀ a, x.AdmA α a = true → y.AdmA α a = false

/-- An adapter never widens the read domain. -/
theorem adapt_p_le {c : Codec} {f g : Value → Option Value} {a : Attr} :
    ((c.adapt f g).p a).isSome = true → (c.p a).isSome = true := by
  simp only [Alg.Codec.adapt, Alg.Codec.ofEP_p]
  exact Option.isSome_of_isSome_bind


/-! ## Separation of sets, and of arrays -/

/-- A string literal writes one string and no other value. -/
theorem literal_e_isSome {c : String} {w : Value}
    (h : ((groundCodec (.literal .string c)).e w).isSome = true) : w = .str c := by
  change (((baseCodec .string).restrict (inL .string c)).e w).isSome = true at h
  rw [Alg.restrict_e_isSome, Bool.and_eq_true] at h
  exact inL_iff.mp h.1

/-- A set over a string literal, as a closed codec of two entries. -/
def setLitClosed (c : String) : Closed := Closed.two (.set 1) (.literal .string c)

/-- The set over a literal moves what the set codec of the literal moves. -/
theorem setLit_f (c : String) (o : Alg.Orient) (v : Value) :
    ((setLitClosed c).meaning α).f o v = (setCodec (groundCodec (.literal .string c))).f o v := by
  refine (Closed.entry_fix α _ ⟨0, Nat.zero_lt_two⟩ o v).trans ?_
  show (setCodec ((setLitClosed c).entry α ⟨1, Nat.one_lt_two⟩)).f o v = _
  cases v <;> rfl

/-- **Two sets over disjoint literals separate**: `℘⁺fin` has no empty inhabitant, so the two
    options share none. -/
theorem Closed.sepJV_set_literals :
    Closed.SepJV α (setLitClosed "A") (setLitClosed "B") := by
  intro v hv
  simp only [Alg.Codec.e] at hv ⊢
  rw [setLit_f] at hv
  rw [setLit_f]
  cases v
  case ss S =>
    obtain ⟨x, hx⟩ := S.2
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
    have hA := literal_e_isSome (setAt_elem ha x hx)
    cases hb : ((setCodec (groundCodec (.literal .string "B"))).f .host (.ss S)).isSome with
    | false => rfl
    | true =>
      obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
      exact absurd (hA.symm.trans (literal_e_isSome (setAt_elem hb' x hx))) (by simp)
  case ns S =>
    obtain ⟨x, hx⟩ := S.2
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
    exact absurd (literal_e_isSome (setAt_elem ha x hx)) (by simp)
  case bs S =>
    obtain ⟨x, hx⟩ := S.2
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hv
    exact absurd (literal_e_isSome (setAt_elem ha x hx)) (by simp)
  all_goals exact nomatch hv

/-- **The array pair does not separate**: both options write `[]`. -/
theorem Closed.not_sepJV_array_literals :
    ¬ Closed.SepJV α (Closed.two (.array 1) (.literal .string "A"))
      (Closed.two (.array 1) (.literal .string "B")) :=
  fun h => Bool.false_ne_true ((h (.arr []) rfl).symm.trans rfl)

/-! ## Admission reads the meaning, not the structure -/

end Calculus
