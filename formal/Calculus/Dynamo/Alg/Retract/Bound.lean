import Calculus.Alg.Retract.Bound
import Calculus.Dynamo.Alg.Retract.Lists
import Calculus.Dynamo.Alg.Recursion

/-!
# The guarded formers at the DynamoDB carrier

Each former here is `Retract.Guarded` at the depth `Attr.depth`: its domains read its children only
below the depth of the value. An operator built from these formers and the primitives is in the
class `Retract.Cls`, so `Retract.bounded_of_cls` gives its bound.

* `listRetract_guarded`: the positional list over a shape of indices. The list and the tuple are
  one primitive, so one theorem covers both.
* `listSelf_bounded`: the scope of a list of itself is bounded at `depth v + 1`.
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

end Calculus
