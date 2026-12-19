import Calculus.Alg.Retract.Primitives
import Calculus.Dynamo.Alg.Objects

/-!
# The object on retracts at the DynamoDB carrier

An object is one primitive: a slot on a value or an absence, and the product of the slots over the
names through `objP`.

* `slotRetract r wa rk` is a retract of `Option Attr`. A present value goes through `r`. Absence is
  written where `wa` holds, and is read as the constant `rk` where `r` writes `rk`. A required
  slot, an optional slot, a fill and the slot of a rest are settings of the one slot.
* `objectRetract T rest` is the product of the slots of the table `T` over its names, with the
  slot of the rest at each other name. The rest `none` refuses each other name.

Each is total and monotone with no premise. `objectRetract_square` is the square to `objectCodec`
under the typing of each fill, `FillWrites`: the retract of a fill writes its constant. A fill that
fails the typing reads its constant in `objectCodec` and reads nothing here.
-/

namespace Calculus

open Alg

/-! ## The slot -/

namespace slotRetract

/-- The write domain of a slot. -/
def dA (r : Retract Attr) (wa : Bool) : Option Attr → Bool
  | some x => r.A x
  | none => wa

/-- The constant of a slot is a value of the retract. -/
def constA (r : Retract Attr) : Option Attr → Bool
  | some k => r.A k
  | none => false

/-- The read domain of a slot. -/
def dB (r : Retract Attr) (wa : Bool) (rk : Option Attr) : Option Attr → Bool
  | some y => r.B y
  | none => wa || constA r rk

/-- The write of a slot. -/
def mE (r : Retract Attr) : Option Attr → Option Attr
  | some x => some (r.et x)
  | none => none

/-- The read of a slot. -/
def mP (r : Retract Attr) (wa : Bool) (rk : Option Attr) : Option Attr → Option Attr
  | some y => some (r.pt y)
  | none => if wa = true then none else rk

/-- The read domain at absence grows with the retract. -/
theorem dB_none_mono {r r' : Retract Attr} (h : r.Le r') {wa : Bool} {rk : Option Attr}
    (hy : dB r wa rk none = true) : dB r' wa rk none = true := by
  change (wa || constA r rk) = true at hy
  show (wa || constA r' rk) = true
  cases wa with
  | true => rfl
  | false =>
    cases rk with
    | none => cases hy
    | some k => exact h.A k hy

end slotRetract

open slotRetract in
/-- **A slot**: the retract `r` at a present value; absence written where `wa`, and read as `rk`
    where `rk` is a value of `r`. Total, with no premise. -/
def slotRetract (r : Retract Attr) (wa : Bool) (rk : Option Attr) : Retract (Option Attr) :=
  Retract.ofTotal (dA r wa) (dB r wa rk) (mE r) (mP r wa rk)
    (fun x h => by
      cases x with
      | some x => exact Retract.et_B h
      | none => show (wa || constA r rk) = true; rw [show wa = true from h]; rfl)
    (fun y h => by
      cases y with
      | some y => exact Retract.pt_A h
      | none =>
        cases wa with
        | true => rfl
        | false =>
          cases rk with
          | none => cases h
          | some k => exact h)
    (fun x h => by
      cases x with
      | some x => exact congrArg some (Retract.pt_et h)
      | none => show (if wa = true then none else rk) = none; rw [if_pos (show wa = true from h)])

open slotRetract

/-- **The slot is monotone in its retract**, with no premise. -/
theorem slotRetract_mono {r r' : Retract Attr} (h : r.Le r') (wa : Bool) (rk : Option Attr) :
    (slotRetract r wa rk).Le (slotRetract r' wa rk) := by
  refine Retract.le_ofTotal (fun x hx => ?_) (fun x hx => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · cases x with
    | some x => exact h.A x hx
    | none => exact hx
  · cases x with
    | some x => exact congrArg some (h.e x hx)
    | none => rfl
  · cases y with
    | some y => exact h.B y hy
    | none => exact dB_none_mono h hy
  · cases y with
    | some y => exact congrArg some (h.p y hy)
    | none => rfl

/-- **The slot keeps the bijection exactly where its constant is no value of the retract.** The
    constant is read from absence and written to itself. -/
theorem slotRetract_bij_iff {r : Retract Attr} (hb : r.Bij) (wa : Bool) (rk : Option Attr) :
    (slotRetract r wa rk).Bij ↔ (wa = false → constA r rk = false) := by
  unfold slotRetract; rw [Retract.bij_ofTotal]
  constructor
  · intro h hw
    rcases Bool.eq_false_or_eq_true (constA r rk) with hc | hc
    · exfalso
      subst hw
      cases rk with
      | none => cases hc
      | some k =>
        have := h none (show (false || r.A k) = true by rw [show r.A k = true from hc]; rfl)
        exact nomatch this
    · exact hc
  · intro h y hy
    cases y with
    | some y => exact congrArg some (hb y hy)
    | none =>
      cases wa with
      | true => rfl
      | false =>
        have hc := h rfl
        cases rk with
        | none => cases hy
        | some k => exact absurd (show r.A k = true from hy) (by rw [show r.A k = false from hc]; simp)

/-- A present value goes through the retract of the slot. -/
theorem slotRetract_some (r : Retract Attr) (wa : Bool) (rk : Option Attr) :
    ∀ o v, ((slotRetract r wa rk).codec (M := Unit)).f o (some v) =
      ((r.codec (M := Unit)).f o v).map some :=
  Orient.both
    (fun v => by
      show (if r.A v = true then some ((slotRetract r wa rk).et (some v)) else none) =
        (if r.A v = true then some (r.et v) else none).map some
      rcases Bool.eq_false_or_eq_true (r.A v) with h | h
      · have e : (slotRetract r wa rk).et (some v) = some (r.et v) :=
          Retract.ofTotal_et (A := dA r wa) (show dA r wa (some v) = true from h)
        rw [if_pos h, if_pos h, e]; rfl
      · rw [h]; rfl)
    (fun v => by
      show (if r.B v = true then some ((slotRetract r wa rk).pt (some v)) else none) =
        (if r.B v = true then some (r.pt v) else none).map some
      rcases Bool.eq_false_or_eq_true (r.B v) with h | h
      · have e : (slotRetract r wa rk).pt (some v) = some (r.pt v) :=
          Retract.ofTotal_pt (B := dB r wa rk) (show dB r wa rk (some v) = true from h)
        rw [if_pos h, if_pos h, e]; rfl
      · rw [h]; rfl)

/-- An open slot keeps absence at both orientations. -/
theorem slotRetract_open (r : Retract Attr) :
    ∀ o, ((slotRetract r true none).codec (M := Unit)).f o none = some none :=
  Orient.both rfl rfl

/-- A closed slot sends no absence. -/
theorem slotRetract_closed (r : Retract Attr) :
    ∀ o, ((slotRetract r false none).codec (M := Unit)).f o none = none :=
  Orient.both rfl rfl

/-- A fill reads absence as its constant where the retract writes the constant. -/
theorem slotRetract_fill_dual (r : Retract Attr) (c : Attr) (h : r.A c = true) :
    ((slotRetract r false (some c)).codec (M := Unit)).p none = some (some c) := by
  have hB : (slotRetract r false (some c)).B none = true := by
    show (false || r.A c) = true; rw [h]; rfl
  show (if (slotRetract r false (some c)).B none = true then
    some ((slotRetract r false (some c)).pt none) else none) = _
  have e : (slotRetract r false (some c)).pt none = some c :=
    Retract.ofTotal_pt (B := dB r false (some c)) hB
  rw [if_pos hB, e]

/-! ## The product over the names -/

namespace objectRetract

/-- The slots as the partial maps that `objP` reads. -/
def slots (L : String → Retract (Option Attr)) :
    String → Orient → Option Attr → Option (Option Attr) :=
  fun k o x => ((L k).codec (M := Unit)).f o x

/-- The domain of the product at an orientation. -/
def dom (F : Finset String) (L : String → Retract (Option Attr)) (o : Orient) : Attr → Bool
  | .m ks f => (objP (slots L) F o ⟨ks, f⟩).isSome
  | _ => false

/-- The map of the product at an orientation. -/
def map (F : Finset String) (L : String → Retract (Option Attr)) (o : Orient) : Attr → Attr
  | .m ks f => match objP (slots L) F o ⟨ks, f⟩ with
    | some q => .m q.keys q.get
    | none => .m ks f
  | v => v

variable {F : Finset String} {L : String → Retract (Option Attr)} {o : Orient}

/-- The map of the product at a map that the product sends. -/
theorem map_of {ks : Finset String} {f : {k // k ∈ ks} → Attr} {q : MapOf Attr}
    (h : objP (slots L) F o ⟨ks, f⟩ = some q) : map F L o (.m ks f) = .m q.keys q.get := by
  simp only [map, h]

/-- The domain of the product holds the maps that the product sends. -/
theorem dom_some {v : Attr} (h : dom F L o v = true) :
    ∃ ks f q, v = .m ks f ∧ objP (slots L) F o ⟨ks, f⟩ = some q := by
  cases v with
  | m ks f =>
    change (objP (slots L) F o ⟨ks, f⟩).isSome = true at h
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
    exact ⟨ks, f, q, rfl, hq⟩
  | _ => cases h

/-- **The product of the slots over the names `F`**: a retract, where a name outside `F` reads
    absence as absence. -/
def prod (F : Finset String) (L : String → Retract (Option Attr))
    (hout : ∀ k, k ∉ F → ((L k).codec (M := Unit)).p none = some none) : Retract Attr :=
  Retract.ofTotal (dom F L .host) (dom F L .dual) (map F L .host) (map F L .dual)
    (fun v h => by
      obtain ⟨ks, f, q, rfl, hq⟩ := dom_some h
      rw [map_of hq]
      have := objP_back (L := slots L) (F := F) (o := .host) (o' := .dual)
        (fun k _ _ hx => ((L k).codec_core (fun _ => ())).retract hx) hout ⟨ks, f⟩ q hq
      show (objP (slots L) F .dual ⟨q.keys, q.get⟩).isSome = true
      rw [this]; rfl)
    (fun v h => by
      obtain ⟨ks, f, q, rfl, hq⟩ := dom_some h
      rw [map_of hq]
      obtain ⟨hall, hsub⟩ := objP_eq.mp hq
      show (objP (slots L) F .host ⟨q.keys, q.get⟩).isSome = true
      refine objP_isSome fun k hk => ?_
      have hk' : k ∈ F ∪ ks := by
        rcases Finset.mem_union.mp hk with hF | hq'
        · exact Finset.mem_union.mpr (Or.inl hF)
        · exact hsub hq'
      exact ((L k).codec_core (fun _ => ())).canon (hall k hk'))
    (fun v h => by
      obtain ⟨ks, f, q, rfl, hq⟩ := dom_some h
      rw [map_of hq]
      have := objP_back (L := slots L) (F := F) (o := .host) (o' := .dual)
        (fun k _ _ hx => ((L k).codec_core (fun _ => ())).retract hx) hout ⟨ks, f⟩ q hq
      rw [map_of (show objP (slots L) F .dual ⟨q.keys, q.get⟩ = some ⟨ks, f⟩ from this)])

/-- A smaller family of slots sends nothing that a larger family sends differently. -/
theorem objP_le {L L' : String → Retract (Option Attr)} (h : ∀ k, (L k).Le (L' k))
    {p q : MapOf Attr} (hq : objP (slots L) F o p = some q) : objP (slots L') F o p = some q := by
  obtain ⟨hall, hsub⟩ := objP_eq.mp hq
  exact objP_eq.mpr ⟨fun k hk => Retract.Le.graph (h k) (hall k hk), hsub⟩

/-- **The product is monotone in each slot**, with no premise. -/
theorem prod_mono {L L' : String → Retract (Option Attr)} {hL hL'} (h : ∀ k, (L k).Le (L' k)) :
    (prod F L hL).Le (prod F L' hL') := by
  have hA : ∀ o v, dom F L o v = true → dom F L' o v = true := fun o v hv => by
    obtain ⟨ks, f, q, rfl, hq⟩ := dom_some hv
    show (objP (slots L') F o ⟨ks, f⟩).isSome = true
    rw [objP_le h hq]; rfl
  have hM : ∀ o v, dom F L o v = true → map F L' o v = map F L o v := fun o v hv => by
    obtain ⟨ks, f, q, rfl, hq⟩ := dom_some hv
    rw [map_of hq, map_of (objP_le h hq)]
  exact Retract.le_ofTotal (hA .host) (hM .host) (hA .dual) (hM .dual)

end objectRetract

/-! ## The table -/

/-- **A field over a child**: a required slot, an optional slot, or a fill with its constant. The
    field is a functor in its child, so a former can vary the children of a table and keep each
    setting. -/
inductive Field (α : Type) where
  | req (r : α)
  | opt (r : α)
  | fill (r : α) (c : Attr)

/-- The field with its child sent through `f`, at the same setting. -/
def Field.map {α β : Type} (f : α → β) : Field α → Field β
  | .req r => .req (f r)
  | .opt r => .opt (f r)
  | .fill r c => .fill (f r) c

/-- **A field on retracts.** -/
abbrev FieldRetract : Type := Field (Retract Attr)

namespace FieldRetract

/-- The slot of a field. -/
def slot : FieldRetract → Retract (Option Attr)
  | .req r => slotRetract r false none
  | .opt r => slotRetract r true none
  | .fill r c => slotRetract r false (some c)

/-- The field of `objectCodec` that a field on retracts encodes. -/
def sem : FieldRetract → FieldSem
  | .req r => .req r.codec
  | .opt r => .opt r.codec
  | .fill r c => .fill r.codec c

/-- Two fields of one setting, the retract of each below the other. -/
def Le : FieldRetract → FieldRetract → Prop
  | .req r, .req r' => r.Le r'
  | .opt r, .opt r' => r.Le r'
  | .fill r c, .fill r' c' => r.Le r' ∧ c = c'
  | _, _ => False

/-- The slot is monotone in the field. -/
theorem slot_mono : ∀ {s s' : FieldRetract}, s.Le s' → s.slot.Le s'.slot
  | .req _, .req _, h => slotRetract_mono h _ _
  | .opt _, .opt _, h => slotRetract_mono h _ _
  | .fill _ _, .fill _ _, ⟨h, rfl⟩ => slotRetract_mono h _ _

end FieldRetract

namespace objectRetract

/-- The retract of the rest: the empty retract refuses each other name. -/
def restOf : Option (Retract Attr) → Retract Attr
  | some r => r
  | none => Retract.empty

/-- The slot of a name: the slot of its field, or the open slot of the rest. -/
def slotOf (T : MapOf FieldRetract) (rest : Option (Retract Attr)) (k : String) :
    Retract (Option Attr) :=
  match T.at k with
  | some s => s.slot
  | none => slotRetract (restOf rest) true none

/-- A name outside the table reads absence as absence. -/
theorem slotOf_out {T : MapOf FieldRetract} {rest : Option (Retract Attr)} :
    ∀ k, k ∉ T.keys → ((slotOf T rest k).codec (M := Unit)).p none = some none := fun k hk => by
  unfold slotOf; rw [MapOf.at_none hk]; exact slotRetract_open _ .dual

end objectRetract

open objectRetract

/-- **The object**: the product over the names of a table of fields, and a rest that refuses
    (`none`) or a retract. -/
def objectRetract (T : MapOf FieldRetract) (rest : Option (Retract Attr)) : Retract Attr :=
  prod T.keys (slotOf T rest) slotOf_out

namespace objectRetract

/-- Two tables of one name set, field by field. -/
def TableLe (T T' : MapOf FieldRetract) : Prop := ∀ k, match T.at k, T'.at k with
  | some s, some s' => s.Le s'
  | none, none => True
  | _, _ => False

/-- Two rests of one setting, the retract of the first below the second. -/
def RestLe : Option (Retract Attr) → Option (Retract Attr) → Prop
  | some r, some r' => r.Le r'
  | none, none => True
  | _, _ => False

/-- The retract of the rest is monotone in the rest. -/
theorem restOf_le : ∀ {r r' : Option (Retract Attr)}, RestLe r r' → (restOf r).Le (restOf r')
  | some _, some _, h => h
  | none, none, _ => Retract.Le.refl _

end objectRetract

/-- **The object is monotone in each field and in the rest**, with no premise. -/
theorem objectRetract_mono {T T' : MapOf FieldRetract} {r r' : Option (Retract Attr)}
    (hT : TableLe T T') (hk : T.keys = T'.keys) (hr : RestLe r r') :
    (objectRetract T r).Le (objectRetract T' r') := by
  have key : ∀ (F F' : Finset String), F = F' → ∀ (L L' : String → Retract (Option Attr)) hL hL',
      (∀ k, (L k).Le (L' k)) → (prod F L hL).Le (prod F' L' hL') := by
    intro F F' e; subst e; intro L L' hL hL' h; exact prod_mono h
  refine key _ _ hk _ _ _ _ fun k => ?_
  have h := hT k
  unfold slotOf
  revert h
  cases T.at k <;> cases T'.at k <;> intro h
  · exact slotRetract_mono (restOf_le hr) _ _
  · exact h.elim
  · exact h.elim
  · exact FieldRetract.slot_mono h

/-! ## The square to `objectCodec` -/

namespace objectRetract

/-- The table of `objectCodec` that a table of fields encodes. -/
def semT (T : MapOf FieldRetract) : MapOf FieldSem := ⟨T.keys, fun k => (T.get k).sem⟩

/-- The rest of `objectCodec` that a rest encodes. -/
def restSem : Option (Retract Attr) → RestSem
  | some r => .codec r.codec
  | none => .refuse

/-- The lookup of the encoded table is the encoding of the lookup. -/
theorem semT_at (T : MapOf FieldRetract) (k : String) :
    (semT T).at k = (T.at k).map FieldRetract.sem := by
  unfold MapOf.at
  rcases Decidable.em (k ∈ T.keys) with h | h
  · rw [dif_pos (show k ∈ (semT T).keys from h), dif_pos h]; rfl
  · rw [dif_neg (show k ∉ (semT T).keys from h), dif_neg h]; rfl

/-- **The square of a slot**: the slot of the retract is the slot of `objectCodec` at each
    orientation and each lookup, under the typing of each fill. -/
theorem slot_square (T : MapOf FieldRetract) (rest : Option (Retract Attr))
    (hty : FillWrites (semT T)) (k : String) :
    ∀ o y, slots (slotOf T rest) k o y = liftTable (semT T) (rcOf (restSem rest)) k o y := by
  intro o y
  have hs := semT_at T k
  unfold slots slotOf
  cases hT : T.at k with
  | none =>
    rw [hT] at hs
    cases y with
    | some v =>
      show ((slotRetract (restOf rest) true none).codec (M := Unit)).f o (some v) =
        ((entryCodec (semT T) (rcOf (restSem rest)) k).bind fun c => c.f o v).map some
      rw [slotRetract_some]
      unfold entryCodec; rw [hs]
      cases rest with
      | some r => rfl
      | none =>
        show (((Retract.empty : Retract Attr).codec (M := Unit)).f o v).map some = none
        revert o; exact Orient.both rfl rfl
    | none =>
      show ((slotRetract (restOf rest) true none).codec (M := Unit)).f o none =
        absentOf o ((semT T).at k)
      rw [slotRetract_open, hs]; rfl
  | some s =>
    rw [hT] at hs
    cases y with
    | some v =>
      show (s.slot.codec (M := Unit)).f o (some v) =
        ((entryCodec (semT T) (rcOf (restSem rest)) k).bind fun c => c.f o v).map some
      unfold entryCodec; rw [hs]
      cases s <;> exact slotRetract_some _ _ _ o v
    | none =>
      show (s.slot.codec (M := Unit)).f o none = absentOf o ((semT T).at k)
      rw [hs]
      cases s with
      | req r => exact slotRetract_closed r o
      | opt r => exact slotRetract_open r o
      | fill r c =>
        show ((slotRetract r false (some c)).codec (M := Unit)).f o none =
          bif o.c then some (some c) else none
        have hc : r.A c = true := by
          have := hty k r.codec c (by rw [hs]; rfl)
          rwa [Retract.codec_e_isSome] at this
        revert o
        exact Orient.both rfl (slotRetract_fill_dual r c hc)

/-- The encoding of the object at a map: the product of the slots, through `objP`. -/
theorem codec_f_m (T : MapOf FieldRetract) (rest : Option (Retract Attr)) (o : Orient)
    (ks : Finset String) (f : {k // k ∈ ks} → Attr) :
    ((objectRetract T rest).codec (M := Member)).f o (.m ks f) =
      (objP (slots (slotOf T rest)) T.keys o ⟨ks, f⟩).map (fun q => Attr.m q.keys q.get) := by
  revert o
  refine Orient.both ?_ ?_
  · show (if dom T.keys (slotOf T rest) .host (.m ks f) = true then
      some ((objectRetract T rest).et (.m ks f)) else none) = _
    cases h : objP (slots (slotOf T rest)) T.keys .host ⟨ks, f⟩ with
    | none =>
      have hA : dom T.keys (slotOf T rest) .host (.m ks f) = false := by
        show (objP (slots (slotOf T rest)) T.keys .host ⟨ks, f⟩).isSome = false; rw [h]; rfl
      rw [hA]; rfl
    | some q =>
      have hA : dom T.keys (slotOf T rest) .host (.m ks f) = true := by
        show (objP (slots (slotOf T rest)) T.keys .host ⟨ks, f⟩).isSome = true; rw [h]; rfl
      have e : (objectRetract T rest).et (.m ks f) = map T.keys (slotOf T rest) .host (.m ks f) :=
        by unfold objectRetract prod; exact Retract.ofTotal_et hA
      rw [if_pos hA, e, map_of h]; rfl
  · show (if dom T.keys (slotOf T rest) .dual (.m ks f) = true then
      some ((objectRetract T rest).pt (.m ks f)) else none) = _
    cases h : objP (slots (slotOf T rest)) T.keys .dual ⟨ks, f⟩ with
    | none =>
      have hB : dom T.keys (slotOf T rest) .dual (.m ks f) = false := by
        show (objP (slots (slotOf T rest)) T.keys .dual ⟨ks, f⟩).isSome = false; rw [h]; rfl
      rw [hB]; rfl
    | some q =>
      have hB : dom T.keys (slotOf T rest) .dual (.m ks f) = true := by
        show (objP (slots (slotOf T rest)) T.keys .dual ⟨ks, f⟩).isSome = true; rw [h]; rfl
      have e : (objectRetract T rest).pt (.m ks f) = map T.keys (slotOf T rest) .dual (.m ks f) :=
        by unfold objectRetract prod; exact Retract.ofTotal_pt hB
      rw [if_pos hB, e, map_of h]; rfl

end objectRetract

/-- **The square of the object**: `objectCodec`, at each orientation, under the typing of each
    fill. -/
theorem objectRetract_square (T : MapOf FieldRetract) (rest : Option (Retract Attr))
    (hty : FillWrites (semT T)) :
    ((objectRetract T rest).codec (M := Member)).f = (objectCodec (semT T) (restSem rest)).f := by
  funext o x
  cases x with
  | m ks f =>
    rw [codec_f_m]
    show _ = (objP (liftTable (semT T) (rcOf (restSem rest))) T.keys o ⟨ks, f⟩).map
      (fun q => Attr.m q.1 q.2)
    rw [objP_congr (fun k _ => slot_square T rest hty k o _)]
  | _ => revert o; exact Orient.both rfl rfl

end Calculus
