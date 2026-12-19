import Calculus.Alg.Retract.Bound
import Calculus.Dynamo.Alg.Retract.Lists
import Calculus.Dynamo.Alg.Retract.Objects
import Calculus.Dynamo.Alg.Retract.Sets
import Calculus.Dynamo.Alg.Retract.Grounds
import Calculus.Dynamo.Alg.Recursion

/-!
# The contractive formers at the DynamoDB carrier

Each former here is `Retract.Contractive` at the depth `Attr.depth` and a `Retract.MonoFormer`: its
domains read its children only below the depth of the value. An operator built from these formers
and the primitives is in the class `Retract.Cls`, so one derivation gives its monotonicity and its
bound through `Retract.bounded_of_cls`.

* `listRetract_guarded`: the positional list over a shape of indices is guarded. The list and the
  tuple are one primitive, so one theorem covers both.
* `objectRetract_guarded`: the object over a table of fields on indices and a rest is guarded. `D`
  bounds the depth of each fill constant.
* `setRetract_contractive`: the set is contractive at `D = 0`. Its write domain reads the write map
  of its child, so the set is not guarded at any `D` (`setRetract_not_guarded`).
* `listSelf_bounded`, `kidsScope_bounded` and `listSet_bounded`: a list of itself, an object with a
  fill field that holds a list of the object, and a list of sets of itself, each bounded by one
  derivation.
-/

namespace Calculus

open Alg

namespace listRetract

open Retract.listLift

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

/-- The domain of a shape of indices at a list reads each position only at the elements of the
    list. -/
theorem dom_transfer {ι : Type} (pre suf : List ι) (sp : Option ι)
    {sel sel' : Retract Attr → Attr → Bool} {rs rs' : ι → Retract Attr} (xs : List Attr)
    (h : ∀ i x, x ∈ xs → sel (rs i) x = true → sel' (rs' i) x = true)
    (hv : dom (pre.map rs) (sp.map rs) (suf.map rs) sel xs = true) :
    dom (pre.map rs') (sp.map rs') (suf.map rs') sel' xs = true := by
  obtain ⟨bs, hr, hz⟩ := dom_iff.mp hv
  rw [row_map] at hr
  obtain ⟨is, his, rfl⟩ := Option.map_eq_some_iff.mp hr
  exact dom_iff.mpr ⟨is.map rs', by rw [row_map, his]; rfl, zipAll_transfer is xs h hz⟩

/-- An element of a list is shallower than the list. -/
theorem depth_lt {xs : List Attr} {x : Attr} (hx : x ∈ xs) :
    Attr.depth x < Attr.depth (lS.p.into xs) := by
  have := Attr.depth_le_depthL hx
  have hl : Attr.depth (.l xs) = Attr.depthL xs + 1 := rfl
  show _ < Attr.depth (.l xs)
  omega

end listRetract

/-- **The list is a guarded former** over a shape of indices: each domain reads its positions
    only below the depth of the list. -/
theorem listRetract_guarded {ι : Type} (pre suf : List ι) (sp : Option ι) (D : Nat) :
    Retract.Guarded Attr.depth D fun rs => listRetract (pre.map rs) (sp.map rs) (suf.map rs) where
  A _ _ v h hv := by
    obtain ⟨xs, rfl, hx⟩ := (Retract.pull_prism_A lS.p _ v).mp hv
    exact (Retract.pull_prism_A lS.p _ _).mpr ⟨xs, rfl, listRetract.dom_transfer pre suf sp
      (sel := fun b => b.A) (sel' := fun b => b.A) xs
      (fun i x hx' => h i x (listRetract.depth_lt hx')) hx⟩
  B _ _ a h _ ha := by
    obtain ⟨xs, rfl, hx⟩ := (Retract.pull_prism_B lS.p _ a).mp ha
    exact (Retract.pull_prism_B lS.p _ _).mpr ⟨xs, rfl, listRetract.dom_transfer pre suf sp
      (sel := fun b => b.B) (sel' := fun b => b.B) xs
      (fun i x hx' => h i x (listRetract.depth_lt hx')) hx⟩

/-- Two families of children, in the order of the children, map a list of indices in that order. -/
theorem listRetract.forall₂_map {ι : Type} {rs rs' : ι → Retract Attr}
    (h : ∀ i, (rs i).Le (rs' i)) : ∀ is : List ι, List.Forall₂ Retract.Le (is.map rs) (is.map rs')
  | [] => List.Forall₂.nil
  | i :: is => List.Forall₂.cons (h i) (listRetract.forall₂_map h is)

/-- The list over a shape of indices is monotone in its children. -/
theorem listRetract_monoFormer {ι : Type} (pre suf : List ι) (sp : Option ι) :
    Retract.MonoFormer fun rs => listRetract (pre.map rs) (sp.map rs) (suf.map rs) :=
  fun _ _ h => listRetract_mono (listRetract.forall₂_map h pre)
    (by cases sp with | none => exact Option.Rel.none | some i => exact Option.Rel.some (h i))
    (listRetract.forall₂_map h suf)

/-- **A list of itself** is monotone and bounded at `depth v + 1`, by one derivation. -/
theorem listSelf_bounded :
    (∀ _ : Unit, Retract.MonoFormer fun s => listRetract [] (some (s ())) []) ∧
      Retract.Bounded (fun s (_ : Unit) => listRetract [] (some (s ())) []) fun v =>
        Attr.depth v + 0 + 1 :=
  Retract.bounded_of_cls (d := Attr.depth) (D := 0) fun _ => Retract.Cls.guard (ι := Unit)
    (fun rs => listRetract (([] : List Unit).map rs) ((some ()).map rs) (([] : List Unit).map rs))
    (Retract.contractive_of_guarded (listRetract_guarded [] [] (some ()) 0))
    (listRetract_monoFormer [] [] (some ())) (g := fun _ => false) (fun _ => Retract.Cls.ref ())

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

/-- A table mapped by two families of children, in the order of the children. -/
theorem objectRetract.tableLe_map {ι : Type} (T : MapOf (Field ι)) {rs rs' : ι → Retract Attr}
    (h : ∀ i, (rs i).Le (rs' i)) :
    objectRetract.TableLe (T.map (Field.map rs)) (T.map (Field.map rs')) := by
  intro k
  rw [MapOf.at_map, MapOf.at_map]
  cases T.at k with
  | none => trivial
  | some f =>
    cases f with
    | req i => exact h i
    | opt i => exact h i
    | fill i c => exact ⟨h i, rfl⟩

/-- The object over a table of fields on indices and a rest is monotone in its children. -/
theorem objectRetract_monoFormer {ι : Type} (T : MapOf (Field ι)) (rest : Option ι) :
    Retract.MonoFormer fun rs => objectRetract (T.map (Field.map rs)) (rest.map rs) :=
  fun _ _ h => objectRetract_mono (objectRetract.tableLe_map T h) rfl
    (by cases rest with | none => trivial | some i => exact h i)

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

/-- **The recursive object** is monotone and bounded at `depth v + 2 + 1`, by one derivation: the
    class holds the object over the list of the scope, and the fill constant gives `D = 2`. -/
theorem kidsScope_bounded :
    (∀ _ : Unit, Retract.MonoFormer fun s => kidsScope (s ())) ∧
      Retract.Bounded (fun s (_ : Unit) => kidsScope (s ())) fun v => Attr.depth v + 2 + 1 :=
  Retract.bounded_of_cls (d := Attr.depth) (D := 2) fun _ =>
    (Retract.Cls.guard (ι := Unit)
      (fun rs => objectRetract (kidsTable.map (Field.map rs)) ((none : Option Unit).map rs))
      (Retract.contractive_of_guarded (objectRetract_guarded kidsTable none 2 kidsTable_fill))
      (objectRetract_monoFormer kidsTable none) (g := fun _ => true)
      (E := fun _ s => listRetract [] (some (s ())) [])
      (fun _ => Retract.Cls.guard (ι := Unit)
        (fun rs => listRetract (([] : List Unit).map rs) ((some ()).map rs) (([] : List Unit).map rs))
        (Retract.contractive_of_guarded (listRetract_guarded [] [] (some ()) 2))
        (listRetract_monoFormer [] [] (some ())) (g := fun _ => false)
        (fun _ => Retract.Cls.ref ())))

/-! ## The set -/

namespace setRetract

/-- The elements of a stored set are shallower than the set. -/
theorem projS_depth {v : Attr} {X : Finset Attr} (h : projS v = some X) :
    ∀ w ∈ X, Attr.depth w < Attr.depth v := by
  intro w hw
  cases v with
  | ss S => obtain ⟨x, -, hx⟩ := (mem_setImage h w).mp hw; cases hx; simp [Attr.depth]
  | ns S => obtain ⟨x, -, hx⟩ := (mem_setImage h w).mp hw; cases hx; simp [Attr.depth]
  | bs S => obtain ⟨x, -, hx⟩ := (mem_setImage h w).mp hw; cases hx; simp [Attr.depth]
  | _ => cases h

end setRetract

open setRetract in
/-- **The set is a contractive former** at `D = 0`: an element of a set is shallower than the
    set, and the order `Retract.Le` keeps the maps of the child on its domains. -/
theorem setRetract_contractive :
    Retract.Contractive Attr.depth 0 fun rs : Unit → Retract Attr => setRetract (rs ()) where
  A rs rs' v hle hA hv := by
    have hv' : Retract.pull.writeDom setIso (lift (rs ())) v = true := hv
    show Retract.pull.writeDom setIso (lift (rs' ())) v = true
    unfold Retract.pull.writeDom at hv' ⊢
    cases hp : setIso.proj v with
    | none => rw [hp] at hv'; cases hv'
    | some X =>
      rw [hp] at hv'
      obtain ⟨hl, he⟩ := Bool.and_eq_true_iff.mp hv'
      have hall : ∀ w ∈ X, (rs ()).A w = true := of_decide_eq_true hl
      have hall' : ∀ w ∈ X, (rs' ()).A w = true :=
        fun w hw => hA () w (projS_depth hp w hw) (hall w hw)
      have himg : (lift (rs' ())).et X = (lift (rs ())).et X := by
        rw [lift_et hall', lift_et hall]
        exact Finset.image_congr fun w hw => ((hle ()).e w (hall' w hw)).symm
      refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hall', ?_⟩
      rw [himg]; exact he
  B rs rs' a hle hB _ ha := by
    have ha' : Retract.pull.readDom setIso (lift (rs ())) a = true := ha
    show Retract.pull.readDom setIso (lift (rs' ())) a = true
    unfold Retract.pull.readDom at ha' ⊢
    cases hp : setIso.proj a with
    | none => rw [hp] at ha'; cases ha'
    | some Y =>
      rw [hp] at ha'
      simp only [Bool.and_eq_true] at ha' ⊢
      obtain ⟨⟨hl, hP⟩, hEP⟩ := ha'
      have hall : ∀ y ∈ Y, (rs ()).B y = true := of_decide_eq_true hl
      have hall' : ∀ y ∈ Y, (rs' ()).B y = true :=
        fun y hy => hB () y (projS_depth hp y hy) (hall y hy)
      have hpt : (lift (rs' ())).pt Y = (lift (rs ())).pt Y := by
        rw [lift_pt hall', lift_pt hall]
        exact Finset.image_congr fun y hy => ((hle ()).p y (hall' y hy)).symm
      have hZ : ∀ z ∈ Y.image (rs ()).pt, (rs' ()).A z = true := fun z hz => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rw [(hle ()).p y (hall' y hy)]; exact Retract.pt_A (hall' y hy)
      have het : (lift (rs' ())).et ((lift (rs' ())).pt Y) =
          (lift (rs ())).et ((lift (rs ())).pt Y) := by
        rw [hpt, lift_pt hall, lift_et hZ, lift_et fun z hz => (hle ()).A z (hZ z hz)]
        exact Finset.image_congr fun z hz => ((hle ()).e z (hZ z hz)).symm
      exact ⟨⟨decide_eq_true hall', by rw [hpt]; exact hP⟩, by rw [het]; exact hEP⟩

/-- The set is monotone in its child. -/
theorem setRetract_monoFormer :
    Retract.MonoFormer fun rs : Unit → Retract Attr => setRetract (rs ()) :=
  fun _ _ h => setRetract_mono (h ())

namespace setRetract

/-- The swap of the string `"x"` and the attribute `true`, the identity elsewhere. -/
def swapX (v : Attr) : Attr :=
  if v = .s "x" then .bool true else if v = .bool true then .s "x" else v

/-- The swap as a total retract: its write domain is the write domain of `idRetract`. -/
def swapRetract : Retract Attr :=
  Retract.ofTotal (fun _ => true) (fun _ => true) swapX swapX (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v _ => by
      rcases Decidable.em (v = .s "x") with hx | hx
      · rw [hx]; decide
      · rcases Decidable.em (v = .bool true) with hb | hb
        · rw [hb]; decide
        · unfold swapX; rw [if_neg hx, if_neg hb, if_neg hx, if_neg hb])

/-- The set `{"x"}`. -/
def setX : Attr := .ss (NEFinset.of "x" ∅)

end setRetract

open setRetract in
/-- **The set is not a guarded former** at any `D`: the identity and the swap have one write
    domain, and the set over the identity writes `{"x"}`, where the set over the swap writes no
    set, because `true` is no member of a stored set. -/
theorem setRetract_not_guarded (D : Nat) :
    ¬ Retract.Guarded Attr.depth D fun rs : Unit → Retract Attr => setRetract (rs ()) := fun h => by
  have hdom : (setRetract idRetract).A setX = true ∧ (setRetract swapRetract).A setX = false := by
    decide
  have := h.A (fun _ => idRetract) (fun _ => swapRetract) setX (fun _ _ _ hw => hw) hdom.1
  rw [hdom.2] at this
  exact absurd this Bool.false_ne_true

/-- **A list of sets of itself** is monotone and bounded at `depth v + 1`, by one derivation: a
    system that holds a set. -/
theorem listSet_bounded :
    (∀ _ : Unit, Retract.MonoFormer fun s => listRetract [] (some (setRetract (s ()))) []) ∧
      Retract.Bounded (fun s (_ : Unit) => listRetract [] (some (setRetract (s ()))) []) fun v =>
        Attr.depth v + 0 + 1 :=
  Retract.bounded_of_cls (d := Attr.depth) (D := 0) fun _ =>
    (Retract.Cls.guard (ι := Unit)
      (fun rs => listRetract (([] : List Unit).map rs) ((some ()).map rs) (([] : List Unit).map rs))
      (Retract.contractive_of_guarded (listRetract_guarded [] [] (some ()) 0))
      (listRetract_monoFormer [] [] (some ())) (g := fun _ => true)
      (E := fun _ s => setRetract (s ()))
      (fun _ => Retract.Cls.guard (ι := Unit) (fun rs => setRetract (rs ())) setRetract_contractive
        setRetract_monoFormer (g := fun _ => false) (fun _ => Retract.Cls.ref ())))

end Calculus
