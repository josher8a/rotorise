import Calculus.Alg.Retract.Basic

/-!
# The limit of the stages, and the least fixed point

`Retract.limit` reads the solution `Retract.solve` of an operator as a retract. Each stage is below
the limit (`Retract.stage_le_limit`).

* `Retract.limit_le_apply`: the limit is below the operator at the limit. The chain gives it.
* `Retract.limit_le_of`: the limit is below each retract that the operator lowers, so the limit is
  the least fixed point.

The two need only `Retract.Mono` and `Retract.Bounded`. The other half of the fixed point reads the
operator at the limit through finite stages, and that continuity is a fact of the class of the
operators (`Retract.apply_limit_le`).
-/

namespace Calculus.Alg

variable {V M : Type}

namespace Retract

/-- **The order from the graphs**: the inclusion of the graphs of the encodings gives the order by
    restriction. `Retract.Le.graph` is the converse. -/
theorem le_of_graph {r r' : Retract V}
    (h : ∀ o x y, (r.codec (M := M)).f o x = some y → (r'.codec (M := M)).f o x = some y) :
    r.Le r' :=
  ⟨fun v hv => (codec_e.mp (h .host v _ (codec_e.mpr ⟨hv, rfl⟩))).1,
   fun v hv => (codec_e.mp (h .host v _ (codec_e.mpr ⟨hv, rfl⟩))).2,
   fun a ha => (codec_p.mp (h .dual a _ (codec_p.mpr ⟨ha, rfl⟩))).1,
   fun a ha => (codec_p.mp (h .dual a _ (codec_p.mpr ⟨ha, rfl⟩))).2⟩

section Limit
variable {F : Retract V → Retract V} {N : V → Nat}

/-- **The limit** of the stages: the solution under a bound, read as a retract. -/
def limit (hF : Mono F) (hN : Bounded F N) (member : V → M) : Retract V :=
  ofCodec (solve F N (M := M)) (solve_core hF hN member)

variable (hF : Mono F) (hN : Bounded F N) (member : V → M)

/-- The encoding of the limit has the maps of the solution. -/
theorem limit_codec_f : ((limit hF hN member).codec (M := M)).f = (solve F N (M := M)).f :=
  codec_ofCodec _ _

/-- A value of the write domain of the limit is in the write domain of the stage that `N` names. -/
theorem limit_A {w : V} (h : (limit hF hN member).A w = true) : (stage F (N w)).A w = true := by
  have h' : (((stage F (N w)).codec (M := M)).e w).isSome = true := h
  rwa [codec_e_isSome] at h'

/-- An attribute of the read domain of the limit is in the read domain of the stage that `N`
    names. -/
theorem limit_B {a : V} (h : (limit hF hN member).B a = true) : (stage F (N a)).B a = true := by
  have h' : (((stage F (N a)).codec (M := M)).p a).isSome = true := h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h'
  exact (codec_p.mp hy).1

/-- Each stage is below the limit. -/
theorem stage_le_limit (n : Nat) : (stage F n).Le (limit hF hN member) :=
  le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hF hN member]
    exact (solve_union hF hN o x y).mpr ⟨n, h⟩

/-- **The limit is below the operator at the limit**: each stage is below the next stage, and the
    next stage is the operator at a stage below the limit. -/
theorem limit_le_apply : (limit hF hN member).Le (F (limit hF hN member)) :=
  le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hF hN member] at h
    obtain ⟨n, hn⟩ := (solve_union hF hN o x y).mp h
    exact ((stage_succ hF n).trans (hF _ _ (stage_le_limit hF hN member n))).graph hn

/-- **The least fixed point**: the limit is below each retract that the operator lowers. -/
theorem limit_le_of {r : Retract V} (hr : (F r).Le r) : (limit hF hN member).Le r := by
  have hs : ∀ n, (stage F n).Le r := fun n => by
    induction n with
    | zero => exact empty_le r
    | succ n ih => exact (hF _ _ ih).trans hr
  exact le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hF hN member] at h
    obtain ⟨n, hn⟩ := (solve_union hF hN o x y).mp h
    exact (hs n).graph hn

end Limit

end Retract

end Calculus.Alg
