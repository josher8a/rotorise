import Calculus.Alg.Retract.Bound
import Calculus.Dynamo.Alg.Retract.Lists
import Calculus.Dynamo.Alg.Retract.Objects
import Calculus.Dynamo.Alg.Recursion

/-!
# The guarded formers at the DynamoDB carrier

Each former here is `Retract.Guarded` at the depth `Attr.depth`: its domains read its children only
below the depth of the value. An operator built from these formers and the primitives is in the
class `Retract.Cls`, so `Retract.bounded_of_cls` gives its bound.

* `listRetract_guarded`: the positional list over a shape of indices. The list and the tuple are
  one primitive, so one theorem covers both.
* `listSelf_bounded`: the scope of a list of itself is bounded at `depth v + 1`.
* `objectRetract_guarded`: the object over a table of fields on indices and a rest. `D` bounds the
  depth of each fill constant.
* `kidsScope_bounded`: an object with a fill field that holds a list of the object itself is
  bounded at `depth v + 2 + 1`, where the fill constant gives `D = 2`.
-/

namespace Calculus

open Alg

namespace listRetract

/-- A test of each position passes to a second test where each position passes it. -/
theorem zipAll_transfer {ι : Type} {sel sel' : Retract Attr → Attr → Bool}
    {rs rs' : ι → Retract Attr} : ∀ (is : List ι) (xs : List Attr),
      (∀ i x, x ∈ xs → sel (rs i) x = true → sel' (rs' i) x = true) →
      zipAll sel (is.map rs) xs = true → zipAll sel' (is.map rs') xs = true
  | i :: is, x :: xs, h, hz => by
    have hz' : (sel (rs i) x && zipAll sel (is.map rs) xs) = true := hz
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hz'
    show (sel' (rs' i) x && zipAll sel' (is.map rs') xs) = true
    exact Bool.and_eq_true_iff.mpr ⟨h i x List.mem_cons_self h₁,
      zipAll_transfer is xs (fun j y hy => h j y (List.mem_cons_of_mem _ hy)) h₂⟩
  | [], [], _, _ => rfl
  | [], _ :: _, _, hz => absurd hz Bool.false_ne_true
  | _ :: _, [], _, hz => absurd hz Bool.false_ne_true

/-- The domain of a shape of indices reads each position only below the depth of the list. -/
theorem dom_transfer {ι : Type} (pre suf : List ι) (sp : Option ι)
    {sel sel' : Retract Attr → Attr → Bool} {rs rs' : ι → Retract Attr} (v : Attr)
    (h : ∀ i w, Attr.depth w < Attr.depth v → sel (rs i) w = true → sel' (rs' i) w = true)
    (hv : dom (pre.map rs) (sp.map rs) (suf.map rs) sel v = true) :
    dom (pre.map rs') (sp.map rs') (suf.map rs') sel' v = true := by
  obtain ⟨xs, bs, rfl, hr, hz⟩ := dom_iff.mp hv
  rw [row_map] at hr
  obtain ⟨is, his, rfl⟩ := Option.map_eq_some_iff.mp hr
  refine dom_iff.mpr ⟨xs, is.map rs', rfl, by rw [row_map, his]; rfl, ?_⟩
  refine zipAll_transfer is xs (fun i x hx => h i x ?_) hz
  have := Attr.depth_le_depthL hx
  have hl : Attr.depth (.l xs) = Attr.depthL xs + 1 := rfl
  omega

end listRetract

/-- **The list is a guarded former** over a shape of indices: each domain reads its positions
    only below the depth of the list. -/
theorem listRetract_guarded {ι : Type} (pre suf : List ι) (sp : Option ι) (D : Nat) :
    Retract.Guarded Attr.depth D fun rs => listRetract (pre.map rs) (sp.map rs) (suf.map rs) where
  A _ _ v h hv := listRetract.dom_transfer pre suf sp (sel := fun b => b.A) (sel' := fun b => b.A)
    v h hv
  B _ _ a h _ ha := listRetract.dom_transfer pre suf sp (sel := fun b => b.B) (sel' := fun b => b.B)
    a h ha

/-- The scope of a list of itself is bounded at `depth v + 1`. -/
theorem listSelf_bounded :
    Retract.Bounded (fun r => listRetract [] (some r) []) fun v => Attr.depth v + 0 + 1 :=
  Retract.bounded_of_cls (d := Attr.depth) (D := 0) (Retract.Cls.guard (ι := Unit)
    (fun rs => listRetract (([] : List Unit).map rs) ((some ()).map rs) (([] : List Unit).map rs))
    (listRetract_guarded [] [] (some ()) 0) (g := fun _ => false) (fun _ => Retract.Cls.ref ()))

namespace objectRetract

/-- A slot reads exactly on its read domain. -/
theorem slot_p_isSome (s : Retract (Option Attr)) (x : Option Attr) :
    ((s.codec (M := Unit)).p x).isSome = s.B x := by
  simp only [Retract.codec, Codec.ofEP_p]
  rcases Bool.eq_false_or_eq_true (s.B x) with h | h <;> simp [h]

/-- **The slot of a name over children `rs`** is the child at a fixed index, or the empty retract,
    at a setting that reads no child. A constant of the setting is the constant of a fill. -/
theorem slotOf_map {ι : Type} (T : MapOf (Field ι)) (rest : Option ι) (k : String) :
    ∃ (j : Option ι) (wa : Bool) (rk : Option Attr),
      (∀ c, rk = some c → ∃ i, T.at k = some (.fill i c)) ∧
      ∀ rs : ι → Retract Attr,
        slotOf (T.map (Field.map rs)) (rest.map rs) k = slotRetract (restOf (j.map rs)) wa rk := by
  cases h : T.at k with
  | none =>
    exact ⟨rest, true, none, (fun _ hc => nomatch hc), fun rs => by
      unfold slotOf; rw [MapOf.at_map, h]; rfl⟩
  | some s =>
    cases s with
    | req i =>
      exact ⟨some i, false, none, (fun _ hc => nomatch hc), fun rs => by
        unfold slotOf; rw [MapOf.at_map, h]; rfl⟩
    | opt i =>
      exact ⟨some i, true, none, (fun _ hc => nomatch hc), fun rs => by
        unfold slotOf; rw [MapOf.at_map, h]; rfl⟩
    | fill i c =>
      exact ⟨some i, false, some c, fun c' hc => ⟨i, by rw [Option.some.inj hc]⟩, fun rs => by
        unfold slotOf; rw [MapOf.at_map, h]; rfl⟩

/-- **The domain of the product reads each slot only below the depth of the map**: where each
    slot that answers at an entry of the map answers in the second family, the product does. -/
theorem dom_transfer {F : Finset String} {L L' : String → Retract (Option Attr)} {o : Orient}
    {v : Attr}
    (h : ∀ k x, (∀ y, x = some y → Attr.depth y < Attr.depth v) →
      (((L k).codec (M := Unit)).f o x).isSome = true →
      (((L' k).codec (M := Unit)).f o x).isSome = true)
    (hv : dom F L o v = true) : dom F L' o v = true := by
  obtain ⟨ks, f, q, rfl, hq⟩ := dom_some hv
  obtain ⟨hall, -⟩ := objP_eq.mp hq
  refine objP_isSome fun k hk => h k _ (fun y hy => ?_) ?_
  · obtain ⟨hk', rfl⟩ := MapOf.at_eq_some.mp hy
    have := Attr.depth_map_entry (f := f) ⟨k, hk'⟩
    show Attr.depth (f ⟨k, hk'⟩) < Attr.depth (.m ks f)
    omega
  · have := hall k hk
    unfold slots at this
    rw [this]; rfl

end objectRetract

open objectRetract in
/-- **The object is a guarded former** over a table of fields on indices and a rest: each domain
    reads its children only below the depth of the map. The read domain reads the write domain of
    a fill at its constant, so `D` bounds the depth of each constant. -/
theorem objectRetract_guarded {ι : Type} (T : MapOf (Field ι)) (rest : Option ι) (D : Nat)
    (hD : ∀ k i c, T.at k = some (.fill i c) → Attr.depth c ≤ D) :
    Retract.Guarded Attr.depth D fun rs => objectRetract (T.map (Field.map rs)) (rest.map rs) where
  A rs rs' v h hv := by
    have hv' : dom T.keys (slotOf (T.map (Field.map rs)) (rest.map rs)) .host v = true := hv
    show dom T.keys (slotOf (T.map (Field.map rs')) (rest.map rs')) .host v = true
    refine dom_transfer (fun k x hx hs => ?_) hv'
    obtain ⟨j, wa, rk, -, hj⟩ := slotOf_map T rest k
    have hs' : (((slotRetract (restOf (j.map rs)) wa rk).codec (M := Unit)).e x).isSome = true := by
      rw [← hj rs]; exact hs
    show (((slotOf (T.map (Field.map rs')) (rest.map rs') k).codec (M := Unit)).e x).isSome = true
    rw [hj rs', Retract.codec_e_isSome]
    rw [Retract.codec_e_isSome] at hs'
    cases x with
    | none => exact hs'
    | some y =>
      cases j with
      | none => exact absurd hs' Bool.false_ne_true
      | some i => exact h i y (hx y rfl) hs'
  B rs rs' a hB hA ha := by
    have ha' : dom T.keys (slotOf (T.map (Field.map rs)) (rest.map rs)) .dual a = true := ha
    show dom T.keys (slotOf (T.map (Field.map rs')) (rest.map rs')) .dual a = true
    refine dom_transfer (fun k x hx hs => ?_) ha'
    obtain ⟨j, wa, rk, hrk, hj⟩ := slotOf_map T rest k
    have hs' : (((slotRetract (restOf (j.map rs)) wa rk).codec (M := Unit)).p x).isSome = true := by
      rw [← hj rs]; exact hs
    show (((slotOf (T.map (Field.map rs')) (rest.map rs') k).codec (M := Unit)).p x).isSome = true
    rw [hj rs', slot_p_isSome]
    rw [slot_p_isSome] at hs'
    cases x with
    | some y =>
      cases j with
      | none => exact absurd hs' Bool.false_ne_true
      | some i => exact hB i y (hx y rfl) hs'
    | none =>
      have hs'' : (wa || slotRetract.constA (restOf (j.map rs)) rk) = true := hs'
      show (wa || slotRetract.constA (restOf (j.map rs')) rk) = true
      rcases Bool.or_eq_true_iff.mp hs'' with hw | hc
      · rw [hw]; rfl
      · cases rk with
        | none => exact absurd hc Bool.false_ne_true
        | some c =>
          obtain ⟨i₀, hi₀⟩ := hrk c rfl
          have hcD := hD k i₀ c hi₀
          have hpos := Attr.depth_pos a
          cases j with
          | none => exact absurd hc Bool.false_ne_true
          | some i =>
            have hc' : (rs i).A c = true := hc
            show (wa || (rs' i).A c) = true
            rw [hA i c (by omega) hc', Bool.or_true]

/-- The table of one fill field `kids` over the one child, with the empty list as its constant. -/
def kidsTable : MapOf (Field Unit) := ⟨{"kids"}, fun _ => .fill () (.l [])⟩

/-- **A recursive object**: one fill field `kids`, a list of the object itself. -/
def kidsScope (r : Retract Attr) : Retract Attr :=
  objectRetract (kidsTable.map (Field.map fun _ => listRetract [] (some r) [])) none

/-- The constant of each fill of the table has depth `2`. -/
theorem kidsTable_fill : ∀ k i c, kidsTable.at k = some (.fill i c) → Attr.depth c ≤ 2 := by
  intro k i c h
  obtain ⟨_, hg⟩ := (MapOf.at_eq_some (m := kidsTable)).mp h
  have hc : Attr.l [] = c := (Field.fill.inj hg).2
  rw [← hc]; exact Nat.le_refl _

/-- **The recursive object is bounded** at `depth v + 2 + 1`: the class holds the object over the
    list of the scope, and the fill constant gives `D = 2`. -/
theorem kidsScope_bounded : Retract.Bounded kidsScope fun v => Attr.depth v + 2 + 1 :=
  Retract.bounded_of_cls (d := Attr.depth) (D := 2)
    (Retract.Cls.guard (ι := Unit)
      (fun rs => objectRetract (kidsTable.map (Field.map rs)) ((none : Option Unit).map rs))
      (objectRetract_guarded kidsTable none 2 kidsTable_fill) (g := fun _ => true)
      (t := fun _ m => listRetract [] (some (Retract.stage kidsScope m)) [])
      (fun _ => Retract.Cls.guard (ι := Unit)
        (fun rs => listRetract (([] : List Unit).map rs) ((some ()).map rs) (([] : List Unit).map rs))
        (listRetract_guarded [] [] (some ()) 2) (g := fun _ => false)
        (fun _ => Retract.Cls.ref ())))

end Calculus
