import Calculus.Alg.Retract.Basic

/-!
# The limit of the stages, and the least fixed point

`Retract.limit` reads the solution `Retract.solve` of a system of entries `κ` as an environment of
retracts. Each stage is below the limit (`Retract.stage_le_limit`).

* `Retract.limit_le_apply`: the limit is below the system at the limit. The chain gives it.
* `Retract.limit_le_of`: the limit is below each environment that the system lowers, so the limit is
  the least fixed point.

The two need only `Retract.MonoFormer` at each entry and `Retract.Bounded`. The other half of the
fixed point reads the system at the limit through finite stages, and that continuity is a fact of
the class of the operators (`Retract.apply_limit_le`).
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
variable {κ : Type} {Φ : (κ → Retract V) → κ → Retract V} {N : V → Nat}

/-- **The limit** of the stages: the solution of each entry under a bound, read as a retract. -/
def limit (hΦ : ∀ i, MonoFormer fun s => Φ s i) (hN : Bounded Φ N) (member : V → M) :
    κ → Retract V := fun i =>
  ofCodec (solve Φ N i (M := M)) (solve_core hΦ hN member i)

variable (hΦ : ∀ i, MonoFormer fun s => Φ s i) (hN : Bounded Φ N) (member : V → M)

/-- The encoding of the limit has the maps of the solution. -/
theorem limit_codec_f (i : κ) :
    ((limit hΦ hN member i).codec (M := M)).f = (solve Φ N i (M := M)).f :=
  codec_ofCodec _ _

/-- A value of the write domain of the limit is in the write domain of the stage that `N` names. -/
theorem limit_A {i : κ} {w : V} (h : (limit hΦ hN member i).A w = true) :
    (stage Φ (N w) i).A w = true := by
  have h' : (((stage Φ (N w) i).codec (M := M)).e w).isSome = true := h
  rwa [codec_e_isSome] at h'

/-- An attribute of the read domain of the limit is in the read domain of the stage that `N`
    names. -/
theorem limit_B {i : κ} {a : V} (h : (limit hΦ hN member i).B a = true) :
    (stage Φ (N a) i).B a = true := by
  have h' : (((stage Φ (N a) i).codec (M := M)).p a).isSome = true := h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h'
  exact (codec_p.mp hy).1

/-- Each stage is below the limit. -/
theorem stage_le_limit (n : Nat) (i : κ) : (stage Φ n i).Le (limit hΦ hN member i) :=
  le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hΦ hN member]
    exact (solve_union hΦ hN i o x y).mpr ⟨n, h⟩

/-- **The limit is below the system at the limit**: each stage is below the next stage, and the
    next stage is the system at a stage below the limit. -/
theorem limit_le_apply (i : κ) : (limit hΦ hN member i).Le (Φ (limit hΦ hN member) i) :=
  le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hΦ hN member] at h
    obtain ⟨n, hn⟩ := (solve_union hΦ hN i o x y).mp h
    exact ((stage_succ hΦ n i).trans (hΦ i _ _ (stage_le_limit hΦ hN member n))).graph hn

/-- **The least fixed point**: the limit is below each environment that the system lowers. -/
theorem limit_le_of {r : κ → Retract V} (hr : ∀ i, (Φ r i).Le (r i)) (i : κ) :
    (limit hΦ hN member i).Le (r i) := by
  have hs : ∀ n j, (stage Φ n j).Le (r j) := fun n => by
    induction n with
    | zero => exact fun j => empty_le (r j)
    | succ n ih => exact fun j => (hΦ j _ _ ih).trans (hr j)
  exact le_of_graph (M := M) fun o x y h => by
    rw [limit_codec_f hΦ hN member] at h
    obtain ⟨n, hn⟩ := (solve_union hΦ hN i o x y).mp h
    exact (hs n i).graph hn

end Limit

end Retract

end Calculus.Alg
