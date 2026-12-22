import Calculus.Alg.Positions
import Calculus.Alg.Maps
import Calculus.Alg.Lifting

/-!
# The list and the object, over any carriers

A container reads a universe through one summand onto a canonical carrier: a list summand onto
`List`, and a keyed-map summand onto `MapOf`. Each container is `carriedCodec` at its summand. So
the laws of the payload map are proved one time here, and a universe supplies only its summands.
-/

namespace Calculus.Alg

variable {V M : Type} {member : V → M}

/-! ## `list`: one prefix, at most one spread, one suffix -/

section List
variable (sL : Summand (List V) V M member)

/-- The rule `(list)`: the positional product over a prefix, a spread and a suffix, carried by the
    list prism. Each position goes through its own codec at the orientation. -/
abbrev listCodec (pre : List (Codec V M)) (spread : Option (Codec V M))
    (suf : List (Codec V M)) : Codec V M :=
  carriedCodec sL
    (fun vs => ∃ ps, alignL pre spread suf vs = some ps ∧ ∀ p ∈ ps, p.1.T p.2)
    (fun o vs => (alignL pre spread suf vs).bind (traverse fun cv => cv.1.f o cv.2))

variable {sL} {pre : List (Codec V M)} {sp : Option (Codec V M)}
  {suf : List (Codec V M)}

/-- The elements of a list: the index is the length and the place. -/
def listElems (sL : Summand (List V) V M member) : Elems V V (Nat × Nat) where
  dom v := ∃ xs, v = sL.p.into xs
  elem k u v := ∃ xs, v = sL.p.into xs ∧ xs.length = k.1 ∧ xs[k.2]? = some u
  ext := by
    rintro _ _ ⟨xs, rfl⟩ ⟨ys, rfl⟩ h
    refine congrArg _ (List.ext_getElem? fun i => Option.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩)
    · obtain ⟨zs, hz, -, hu'⟩ := (h (_, i) u).1 ⟨xs, rfl, rfl, hu⟩; cases sL.p.into_inj hz; exact hu'
    · obtain ⟨zs, hz, -, hu'⟩ := (h (_, i) u).2 ⟨ys, rfl, rfl, hu⟩; cases sL.p.into_inj hz; exact hu'

/-- The lists whose length the shape admits. -/
def listAdmits (sL : Summand (List V) V M member) (pre : List (Codec V M)) (sp : Option (Codec V M))
    (suf : List (Codec V M)) (v : V) : Prop :=
  ∃ xs ds, v = sL.p.into xs ∧ slotsL pre sp suf xs.length = some ds
/-- The relation of a place: the codec that the shape assigns to the place. -/
def listRel (pre : List (Codec V M)) (sp : Option (Codec V M)) (suf : List (Codec V M)) (o : Orient)
    (k : Nat × Nat) (u w : V) : Prop :=
  ∃ ds c, slotsL pre sp suf k.1 = some ds ∧ ds[k.2]? = some c ∧ c.f o u = some w

/-- **The list is a lifting**: the codec of each place relates the elements at the place. -/
theorem list_isLift : IsLift (listElems sL) (listAdmits sL pre sp suf) (listRel pre sp suf) (listCodec sL pre sp suf) := by
  intro o x y
  refine carried_f.trans ⟨?_, ?_⟩
  · rintro ⟨xs, ys, hx, hF, rfl⟩
    obtain ⟨ps, hal, htr⟩ := Option.bind_eq_some_iff.mp hF
    obtain ⟨ds, hs, hl, rfl⟩ := alignL_eq_some.mp hal
    obtain ⟨hn, hi⟩ := (forall₂_idx _ _).1 (traverse_eq_some.mp htr)
    rw [List.length_zip, hl, Nat.min_self] at hn
    obtain rfl := sL.p.into_out hx
    refine ⟨⟨⟨⟨xs, rfl⟩, xs, ds, rfl, hs⟩, ⟨ys, rfl⟩, ys, ds, rfl, hn ▸ hs⟩, ?_, ?_⟩
    · rintro ⟨L, i⟩ u ⟨zs, hz, rfl, hu⟩
      cases sL.p.into_inj hz
      obtain ⟨hix, -⟩ := List.getElem?_eq_some_iff.mp hu
      have hy := List.getElem?_eq_getElem (l := ys) (i := i) (hn ▸ hix)
      have hd := List.getElem?_eq_getElem (l := ds) (i := i) (hl ▸ hix)
      exact ⟨_, ⟨ys, rfl, hn.symm, hy⟩, ds, _, hs, hd, hi i (_, u) _ (List.getElem?_zip_eq_some.2 ⟨hd, hu⟩) hy⟩
    · rintro ⟨L, i⟩ w ⟨zs, hz, rfl, hw⟩
      cases sL.p.into_inj hz
      obtain ⟨hiy, -⟩ := List.getElem?_eq_some_iff.mp hw
      have hx' := List.getElem?_eq_getElem (l := xs) (i := i) (hn ▸ hiy)
      have hd := List.getElem?_eq_getElem (l := ds) (i := i) (by omega)
      exact ⟨_, ⟨xs, rfl, hn, hx'⟩, ds, _, hn ▸ hs, hd, hi i (_, _) w (List.getElem?_zip_eq_some.2 ⟨hd, hx'⟩) hw⟩
  · rintro ⟨⟨⟨-, xs, ds, rfl, hs⟩, ⟨ys, rfl⟩, -⟩, h1, h2⟩
    have hl := slotsL_length _ _ _ _ _ hs
    have hat : ∀ (i : Nat) u, xs[i]? = some u → ys.length = xs.length ∧ ∀ c w, ds[i]? = some c → ys[i]? = some w → c.f o u = some w := fun i u hu => by
      obtain ⟨w, ⟨zs, hz, hlz, hw⟩, ds', c, hs', hc, hf⟩ := h1 (_, i) u ⟨xs, rfl, rfl, hu⟩
      cases sL.p.into_inj hz
      cases hs.symm.trans hs'
      exact ⟨hlz, fun c' w' hc' hw' => by cases hc.symm.trans hc'; cases hw.symm.trans hw'; exact hf⟩
    have hn : ys.length = xs.length := by
      cases xs with
      | cons a xs => exact (hat 0 a rfl).1
      | nil => cases ys with
        | nil => rfl
        | cons b ys => obtain ⟨_, ⟨zs, hz, -, hu⟩, -⟩ := h2 (_, 0) b ⟨_, rfl, rfl, rfl⟩; cases sL.p.into_inj hz; exact nomatch hu
    refine ⟨xs, ys, sL.p.out_into xs, ?_, rfl⟩
    rw [alignL_of_slotsL hs rfl]
    refine traverse_eq_some.mpr ((forall₂_idx _ _).2 ⟨by rw [List.length_zip]; omega, fun i p w hp hw => ?_⟩)
    obtain ⟨hc, hu⟩ := List.getElem?_zip_eq_some.1 hp
    exact (hat i _ hu).2 _ _ hc hw

/-- The list answers where the codec of each place answers. -/
theorem list_total : Total (listElems sL) (listAdmits sL pre sp suf) (listRel pre sp suf) (listCodec sL pre sp suf) := by
  rintro o _ - ⟨xs, ds, rfl, hs⟩ h
  simp only [listCodec, carriedCodec, sL.p.out_into, Option.bind_some, Option.isSome_map, alignL_of_slotsL hs rfl]
  refine traverse_isSome_of_all fun p hp => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨hc, hu⟩ := List.getElem?_zip_eq_some.1 hi
  obtain ⟨w, ds', c, hs', hc', hf⟩ := h (_, i) p.2 ⟨xs, rfl, rfl, hu⟩
  cases hs.symm.trans hs'; cases hc.symm.trans hc'; rw [hf]; rfl

end List

/-! ## Objects

An object is the product of its slots over the names. A slot reads the lookup `p.at k`, so a
slot is a codec on the presence lift `Option V`: a present value goes through the entry's codec,
and absence takes the slot's behavior (`absentOf`). The product runs over the declared names and
the present names; every other name is absent and stays absent. `objectCodecCore` is
`carriedCodec` at the keyed-map prism, so the prism halves of the codec laws are the ones already discharged. -/

section Product
variable {L : String → Orient → Option V → Option (Option V)} {F : Finset String}

/-- **The product of slots** over the names `F` and the present names. -/
def objP (L : String → Orient → Option V → Option (Option V)) (F : Finset String)
    (o : Orient) (p : MapOf V) : Option (MapOf V) :=
  if ∀ k ∈ F ∪ p.keys, (L k o (p.at k)).isSome then
    some (MapOf.ofFun (F ∪ p.keys) fun k => if k ∈ F ∪ p.keys then (L k o (p.at k)).join else none)
  else none

/-- **What the product sends**: each slot sends its lookup, and nothing outside the names. -/
theorem objP_eq {o p q} :
    objP L F o p = some q ↔
      (∀ k ∈ F ∪ p.keys, L k o (p.at k) = some (q.at k)) ∧ q.keys ⊆ F ∪ p.keys := by
  have hout : ∀ g : String → Option V, ∀ k, k ∉ F ∪ p.keys →
      (fun k => if k ∈ F ∪ p.keys then g k else none) k = none :=
    fun g k hk => by simp only [hk, if_false]
  unfold objP
  constructor
  · intro h
    split at h
    · next hall =>
      cases h
      refine ⟨fun k hk => ?_, fun k hk => (Finset.mem_filter.mp hk).1⟩
      rw [MapOf.at_ofFun (hout _)]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall k hk)
      simp only [hk, if_true, hy, Option.join_some]
    · exact nomatch h
  · rintro ⟨hq, hsub⟩
    rw [if_pos fun k hk => by rw [hq k hk]; rfl]
    refine congrArg some (MapOf.ext_at fun k => ?_)
    rw [MapOf.at_ofFun (hout _)]
    rcases Decidable.em (k ∈ F ∪ p.keys) with hk | hk
    · simp only [hk, if_true, hq k hk, Option.join_some]
    · simp only [hk, if_false]
      exact (MapOf.at_none fun h' => hk (hsub h')).symm

/-- A slot of the product, where a name outside `F` keeps absence. -/
def padSlot (F : Finset String) (l : String → Option V → Option (Option V)) (k : String) :
    Option V → Option (Option V)
  | none => if k ∈ F then l k none else some none
  | some v => l k (some v)

/-- A slot that keeps absence outside `F` is its padded slot. -/
theorem padSlot_eq {l : String → Option V → Option (Option V)}
    (hA : ∀ k, k ∉ F → l k none = some none) (k : String) (u : Option V) :
    padSlot F l k u = l k u := by
  cases u with
  | some _ => rfl
  | none =>
    rcases Decidable.em (k ∈ F) with h | h
    · exact if_pos h
    · exact (if_neg h).trans (hA k h).symm

/-- **What the product sends, at every name**: each padded slot sends its lookup. -/
theorem objP_at {o : Orient} {p q : MapOf V} :
    objP L F o p = some q ↔ ∀ k, padSlot F (L · o) k (p.at k) = some (q.at k) := by
  have hin : ∀ {k}, k ∈ F ∪ p.keys → padSlot F (L · o) k (p.at k) = L k o (p.at k) := fun {k} hk => by
    cases hp : p.at k with
    | some _ => rfl
    | none => exact if_pos ((Finset.mem_union.mp hk).resolve_right fun h => by
        rw [MapOf.at_of_mem ⟨k, h⟩] at hp; exact nomatch hp)
  have hout : ∀ {k}, k ∉ F ∪ p.keys → padSlot F (L · o) k (p.at k) = some none := fun {k} hk => by
    rw [MapOf.at_none fun h => hk (Finset.mem_union.mpr (.inr h))]
    exact if_neg fun h => hk (Finset.mem_union.mpr (.inl h))
  rw [objP_eq]
  constructor
  · rintro ⟨hq, hsub⟩ k
    rcases Decidable.em (k ∈ F ∪ p.keys) with hk | hk
    · exact (hin hk).trans (hq k hk)
    · rw [hout hk, MapOf.at_none fun h => hk (hsub h)]
  · refine fun h => ⟨fun k hk => (hin hk).symm.trans (h k), fun k hk => Decidable.byContradiction fun hn => ?_⟩
    have := (hout hn).symm.trans (h k)
    rw [MapOf.at_of_mem ⟨k, hk⟩] at this; exact nomatch this

/-- The product sends at `o` where each slot of the names sends. -/
theorem objP_isSome {o p} (h : ∀ k ∈ F ∪ p.keys, (L k o (p.at k)).isSome) :
    (objP L F o p).isSome := by
  unfold objP; rw [if_pos h]; rfl

end Product

section Object

/-- The per-name half of the object's held set: a declared name holds its field's set, an
    undeclared one falls to the open part `R(ρ)`. -/
def objEntryT (sems : MapOf (FieldSem V M)) (rc? : Option (Codec V M)) :
    String × V → Prop := fun kv =>
  match sems.at kv.1 with
  | some fs => fs.codec.T kv.2
  | none => ∃ rc, rc? = some rc ∧ rc.T kv.2

/-- The codec one entry goes through: the field its name declares, or else the rest
    policy's. `none` is an undeclared name under `refuse`. -/
def entryCodec (sems : MapOf (FieldSem V M)) (rc? : Option (Codec V M)) (k : String) :
    Option (Codec V M) :=
  match sems.at k with
  | some fs => some fs.codec
  | none => rc?

/-- **The slot of a name** on the presence lift: a present value goes through the entry's
    codec, and absence takes the slot's behavior at the orientation. -/
def liftTable (sems : MapOf (FieldSem V M)) (rc? : Option (Codec V M)) :
    String → Orient → Option V → Option (Option V)
  | k, o, some v => ((entryCodec sems rc? k).bind fun c => c.f o v).map some
  | k, o, none => absentOf o (sems.at k)

/-- The held set of a slot: a present value is in its entry's set, and an absent name is one
    the slot lets be absent on the write. -/
def slotT (sems : MapOf (FieldSem V M)) (rc? : Option (Codec V M)) (k : String) :
    Option V → Prop
  | some v => objEntryT sems rc? (k, v)
  | none => (absentOf .host (sems.at k)).isSome

variable {sems : MapOf (FieldSem V M)} {rc? : Option (Codec V M)}

/-- An undeclared name keeps absence at every orientation. -/
theorem liftTable_absent {k : String} (hk : k ∉ sems.keys) (o : Orient) :
    liftTable sems rc? k o none = some none := by
  simp only [liftTable, MapOf.at_none hk, absentOf]

/-- **The object's payload map at an orientation**: the product of the slots over the declared
    names and the present names. -/
def objAt (sems : MapOf (FieldSem V M)) (rc? : Option (Codec V M)) (o : Orient) :
    MapOf V → Option (MapOf V) :=
  objP (liftTable sems rc?) sems.keys o

/-- **The domain of the payload map**: every absent declared name answers at absence, and every
    present entry goes through its codec. -/
theorem objAt_isSome {o : Orient} {p : MapOf V} :
    (objAt sems rc? o p).isSome ↔
      (∀ k ∈ sems.keys, k ∉ p.keys → (absentOf o (sems.at k)).isSome) ∧
        ∀ k : {k // k ∈ p.keys}, ((entryCodec sems rc? k.1).bind fun c => c.f o (p.get k)).isSome := by
  unfold objAt objP
  split
  · next hall =>
    simp only [Option.isSome_some, true_iff]
    refine ⟨fun k hk hkp => ?_, fun k => ?_⟩
    · have := hall k (Finset.mem_union.mpr (Or.inl hk))
      rwa [MapOf.at_none hkp] at this
    · have := hall k.1 (Finset.mem_union.mpr (Or.inr k.2))
      rw [MapOf.at_of_mem k] at this
      simpa only [liftTable, Option.isSome_map] using this
  · next hall =>
    refine ⟨fun h => (nomatch h), fun ⟨ha, he⟩ => absurd (fun k hk => ?_) hall⟩
    rcases Decidable.em (k ∈ p.keys) with hkp | hkp
    · rw [MapOf.at_of_mem ⟨k, hkp⟩]
      simpa only [liftTable, Option.isSome_map] using he ⟨k, hkp⟩
    · rw [MapOf.at_none hkp]
      exact ha k ((Finset.mem_union.mp hk).resolve_right hkp) hkp

/-! ### The product of two closed objects

A closed object refuses a name that it does not declare. So the product of two closed objects
that declare disjoint names reads each name through the one factor that declares it: the payload
map of the merged table is the pairing of the two payload maps. -/

variable (sM : Summand (MapOf V) V M member)

/-- The object is `carriedCodec` at the keyed-map prism, with the payload map `objAt`. -/
abbrev objectCodecCore (sems : MapOf (FieldSem V M)) (rc? : Option (Codec V M)) :
    Codec V M :=
  carriedCodec sM (fun p => ∀ k, slotT sems rc? k (p.at k)) (objAt sems rc?)

/-- The `object`: the core at the rest policy's codec. -/
abbrev objectCodec (sems : MapOf (FieldSem V M)) (rest : RestSem V M) :
    Codec V M :=
  objectCodecCore sM sems (rcOf rest)

variable {sM}

/-! ### The object is a lifting -/

/-- The elements of an object: the index is the name, and an absent name holds `none`. -/
def mapElems (sM : Summand (MapOf V) V M member) : Elems V (Option V) String where
  dom v := ∃ m, v = sM.p.into m
  elem k u v := ∃ m, v = sM.p.into m ∧ m.at k = u
  ext := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ h
    refine congrArg _ (MapOf.ext_at fun k => ?_)
    obtain ⟨m, hm, hk⟩ := (h k (p.at k)).1 ⟨p, rfl, rfl⟩
    cases sM.p.into_inj hm; exact hk.symm

/-- The relation of a name: the slot of the name. -/
def objRel (sems : MapOf (FieldSem V M)) (rc : Option (Codec V M)) (o : Orient) (k : String)
    (u w : Option V) : Prop := liftTable sems rc k o u = some w

/-- **A product of slots, carried by the map prism, is a lifting**: the padded slot of each name
    relates the lookups at the name. -/
theorem objP_lift {L : String → Orient → Option V → Option (Option V)} {F : Finset String} {o : Orient}
    {x y : V} : ((sM.p.out x).bind (objP L F o)).map sM.p.into = some y ↔
      (mapElems sM).lift (fun _ => True) (fun k u w => padSlot F (L · o) k u = some w) x y := by
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q, ⟨p, hx, hq⟩, rfl⟩
    obtain rfl := sM.p.into_out hx
    refine ⟨⟨⟨⟨p, rfl⟩, trivial⟩, ⟨q, rfl⟩, trivial⟩, ?_, ?_⟩ <;> rintro k _ ⟨m, hm, rfl⟩ <;>
      cases sM.p.into_inj hm
    · exact ⟨_, ⟨q, rfl, rfl⟩, objP_at.mp hq k⟩
    · exact ⟨_, ⟨p, rfl, rfl⟩, objP_at.mp hq k⟩
  · rintro ⟨⟨⟨⟨p, rfl⟩, -⟩, ⟨q, rfl⟩, -⟩, h, -⟩
    refine ⟨q, ⟨p, sM.p.out_into p, objP_at.mpr fun k => ?_⟩, rfl⟩
    obtain ⟨_, ⟨m, hm, rfl⟩, hr⟩ := h k _ ⟨p, rfl, rfl⟩
    cases sM.p.into_inj hm; exact hr

/-- **The object is a lifting**: the slot of each name relates the lookups at the name. -/
theorem obj_isLift :
    IsLift (mapElems sM) (fun _ => True) (objRel sems rc?) (objectCodecCore sM sems rc?) := fun o _ _ =>
  (objP_lift (L := liftTable sems rc?) (F := sems.keys)).trans (Elems.lift_iff (fun _ => Iff.rfl) fun k u w => by
    rw [padSlot_eq fun k hk => liftTable_absent hk o]; exact Iff.rfl)

/-- The object answers where the slot of each name answers. -/
theorem obj_total :
    Total (mapElems sM) (fun _ => True) (objRel sems rc?) (objectCodecCore sM sems rc?) := by
  rintro o _ ⟨p, rfl⟩ - h
  simp only [objectCodecCore, carriedCodec, sM.p.out_into, Option.bind_some, Option.isSome_map]
  exact objP_isSome fun k _ =>
    let ⟨w, hw⟩ := h k _ ⟨p, rfl, rfl⟩; Option.isSome_iff_exists.mpr ⟨w, hw⟩

/-- **The square of the object**: an object migrates slot by slot, at each name of its table and
    each present name. An undeclared name keeps absence, so the square has no premise. -/
theorem mig_objectCodecCore (a : V) :
    (objectCodecCore sM sems rc?).mig a =
      ((sM.p.out a).bind (objP (fun k _ x => (liftTable sems rc? k .dual x).bind
        (liftTable sems rc? k .host)) sems.keys .dual)).map sM.p.into := by
  refine Option.ext fun b => (obj_isLift.mig (fun _ _ _ _ h h' => Option.some.inj (h.symm.trans h')) fun h =>
    obj_total .dual a h.1.1.1 trivial fun k u hu => let ⟨_, _, v, hv, _⟩ := h.2.1 k u hu; ⟨v, hv⟩).trans
    ((Elems.lift_iff (fun _ => Iff.rfl) fun k u w => ?_).trans objP_lift.symm)
  rw [padSlot_eq fun k hk => by rw [liftTable_absent hk, Option.bind_some, liftTable_absent hk]]
  exact Option.bind_eq_some_iff.symm

end Object

end Calculus.Alg
