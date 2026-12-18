import Calculus.Alg.Positions
import Calculus.Alg.Maps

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

/-- A list is lawful: the alignment puts each position on its own codec. -/
theorem lawful_listCodec
    (hpre : ∀ c ∈ pre, Lawful member c) (hsp : ∀ c ∈ sp, Lawful member c)
    (hsuf : ∀ c ∈ suf, Lawful member c) : Lawful member (listCodec sL pre sp suf) := by
  refine lawful_carried (Orient.both
    (P := fun o => ∀ x y, (alignL pre sp suf x).bind (traverse fun cv => cv.1.f o cv.2) = some y →
      (alignL pre sp suf y).bind (traverse fun cv => cv.1.f o.op cv.2) = some x)
    (list_retract (fun c h _ _ => (hpre c h).core.retract) (fun c h _ _ => (hsp c h).core.retract)
      (fun c h _ _ => (hsuf c h).core.retract)) ?_)
  intro as vs hD
  obtain ⟨ps, hal, htr⟩ := Option.bind_eq_some_iff.mp hD
  obtain ⟨ds, hs, hlen, rfl⟩ := alignL_eq_some.mp hal
  have hn : vs.length = as.length := by
    rw [← traverse_length _ _ htr, List.length_zip, hlen, Nat.min_self]
  rw [alignL_of_slotsL hs hn]
  exact zip_canonS ds as vs (slotsL_all hpre hsp hsuf hs) hlen htr

/-- **The square of the list**: a list migrates position by position, each position through its
    own codec. -/
theorem mig_listCodec (a : V) :
    (listCodec sL pre sp suf).mig a =
      ((sL.p.out a).bind fun vs => (alignL pre sp suf vs).bind
        (traverse fun cv => cv.1.mig cv.2)).map sL.p.into := by
  rw [mig_carried]
  refine congrArg (Option.map _) (congrArg (Option.bind _) (funext fun vs => ?_))
  simp only [alignL, Option.bind_map]
  rcases (slotsL pre sp suf vs.length).eq_none_or_eq_some with hd | ⟨ds, hd⟩
  · simp [hd]
  · have hl := slotsL_length pre sp suf _ ds hd
    simp only [hd, Option.bind_some, Function.comp_def]
    refine Eq.trans ?_
      (traverse_zip_bind (fun c v => c.f .dual v) (fun c v => c.f .host v) ds vs hl)
    rcases (traverse (fun cv => cv.1.f Orient.dual cv.2) (ds.zip vs)).eq_none_or_eq_some
      with ht | ⟨ws, ht⟩
    · simp [ht]
    · have hw : ws.length = vs.length :=
        ((traverse_length _ _ ht).symm.trans (by simp [hl])).trans rfl
      simp [ht, hw, hd]

/-- A list keeps the core laws of its positions: each read position is writable. The graded form
    `LawfulLe.listCodec` needs the depth law of the list prism, which a summand does not carry. -/
theorem lawfulCore_listCodec
    (hpre : ∀ c ∈ pre, LawfulCore member c) (hsp : ∀ c ∈ sp, LawfulCore member c)
    (hsuf : ∀ c ∈ suf, LawfulCore member c) : LawfulCore member (listCodec sL pre sp suf) := by
  refine lawfulCore_carried (list_retract (fun c h _ _ => (hpre c h).retract)
    (fun c h _ _ => (hsp c h).retract) (fun c h _ _ => (hsuf c h).retract)) ?_
  intro as vs hD
  obtain ⟨ps, hal, htr⟩ := Option.bind_eq_some_iff.mp hD
  obtain ⟨ds, hs, hlen, rfl⟩ := alignL_eq_some.mp hal
  have hn : vs.length = as.length := by
    rw [← traverse_length _ _ htr, List.length_zip, hlen, Nat.min_self]
  rw [alignL_of_slotsL hs hn]
  exact zip_canon ds as vs (slotsL_all hpre hsp hsuf hs) htr

/-- Writing and reading a `list` puts every position on its own carrier. -/
theorem carrier_listCodec (hpre : ∀ c ∈ pre, Carrier c) (hsp : ∀ c ∈ sp, Carrier c)
    (hsuf : ∀ c ∈ suf, Carrier c) : Carrier (listCodec sL pre sp suf) := by
  refine carrier_carried ?_ ?_
  · intro vs as hE
    obtain ⟨ps, hal, htr⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨ds, hs, hlen, rfl⟩ := alignL_eq_some.mp hal
    exact ⟨_, hal, zip_domE ds vs as (slotsL_all hpre hsp hsuf hs) htr⟩
  · intro as vs hD
    obtain ⟨ps, hal, htr⟩ := Option.bind_eq_some_iff.mp hD
    obtain ⟨ds, hs, hlen, rfl⟩ := alignL_eq_some.mp hal
    have hn : vs.length = as.length := by
      rw [← traverse_length _ _ htr, List.length_zip, hlen, Nat.min_self]
    exact ⟨_, alignL_of_slotsL hs hn, zip_ranP ds as vs (slotsL_all hpre hsp hsuf hs) htr⟩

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

/-- **The back law of the product** from `o` to `o'`, from each slot's: a name outside `F`
    keeps absence at `o'`. -/
theorem objP_back {o o' : Orient} (hL : ∀ k x y, L k o x = some y → L k o' y = some x)
    (hA : ∀ k, k ∉ F → L k o' none = some none) :
    ∀ p q, objP L F o p = some q → objP L F o' q = some p := by
  intro p q h
  obtain ⟨hq, hsub⟩ := objP_eq.mp h
  have back : ∀ k, L k o' (q.at k) = some (p.at k) := by
    intro k
    rcases Decidable.em (k ∈ F ∪ p.keys) with hk | hk
    · exact hL k _ _ (hq k hk)
    · rw [MapOf.at_none fun h' => hk (hsub h'),
        MapOf.at_none fun h' => hk (Finset.mem_union.mpr (Or.inr h'))]
      exact hA k fun h' => hk (Finset.mem_union.mpr (Or.inl h'))
  refine objP_eq.mpr ⟨fun k _ => back k, fun k hk => ?_⟩
  refine Finset.mem_union.mpr (Decidable.byContradiction fun hn => ?_)
  have hqk : q.at k = none := MapOf.at_none fun h' => hn (Or.inr h')
  have := back k
  rw [hqk, hA k fun h' => hn (Or.inl h'), MapOf.at_of_mem ⟨k, hk⟩] at this
  exact nomatch this

/-- **The inverse law of the product**, from each slot's: a name outside `F` keeps absence. -/
theorem objP_inv (hL : ∀ k o x y, L k o x = some y → L k o.op y = some x)
    (hA : ∀ k o, k ∉ F → L k o none = some none) :
    ∀ o p q, objP L F o p = some q → objP L F o.op q = some p :=
  fun o => objP_back (hL · o) fun k => hA k o.op

/-- **Two products over one set of names compose slot by slot**, where a name outside the names
    keeps absence at the second orientation. -/
theorem objP_comp {o o' : Orient} (hA : ∀ k, k ∉ F → L k o' none = some none) (p : MapOf V) :
    (objP L F o p).bind (objP L F o') = objP (fun k _ x => (L k o x).bind (L k o')) F o p := by
  refine Option.ext fun r => ?_
  rw [Option.bind_eq_some_iff, objP_eq]
  constructor
  · rintro ⟨q, hq, hr⟩
    obtain ⟨hq, hqs⟩ := objP_eq.mp hq
    obtain ⟨hr, hrs⟩ := objP_eq.mp hr
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [hq k hk, Option.bind_some]
      rcases Decidable.em (k ∈ F ∪ q.keys) with hk' | hk'
      · exact hr k hk'
      · have hF : k ∉ F := fun h => hk' (Finset.mem_union.mpr (Or.inl h))
        rw [MapOf.at_none fun h => hk' (Finset.mem_union.mpr (Or.inr h)), hA k hF,
          MapOf.at_none fun h => hk' (hrs h)]
    · rcases Finset.mem_union.mp (hrs hk) with h | h
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact hqs h
  · rintro ⟨hr, hrs⟩
    have hsome : ∀ k ∈ F ∪ p.keys, (L k o (p.at k)).isSome := fun k hk => by
      rcases (L k o (p.at k)).eq_none_or_eq_some with h | ⟨_, h⟩
      · have := hr k hk; rw [h] at this; exact nomatch this
      · rw [h]; rfl
    obtain ⟨q, hq⟩ : ∃ q, objP L F o p = some q := by
      unfold objP; rw [if_pos hsome]; exact ⟨_, rfl⟩
    obtain ⟨hq', hqs⟩ := objP_eq.mp hq
    refine ⟨q, hq, objP_eq.mpr ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
    · have hk' : k ∈ F ∪ p.keys := by
        rcases Finset.mem_union.mp hk with h | h
        · exact Finset.mem_union.mpr (Or.inl h)
        · exact hqs h
      have := hr k hk'; rwa [hq' k hk', Option.bind_some] at this
    · refine Finset.mem_union.mpr (Decidable.byContradiction fun hn => ?_)
      have hF : k ∉ F := fun h => hn (Or.inl h)
      have hk' := hrs hk
      have := hr k hk'
      rw [hq' k hk', Option.bind_some, MapOf.at_none fun h => hn (Or.inr h), hA k hF,
        MapOf.at_of_mem ⟨k, hk⟩] at this
      exact nomatch this

/-- The product sends at `o` where each slot of the names sends. -/
theorem objP_isSome {o p} (h : ∀ k ∈ F ∪ p.keys, (L k o (p.at k)).isSome) :
    (objP L F o p).isSome := by
  unfold objP; rw [if_pos h]; rfl

/-- Two products whose slots agree on the names send one map alike. -/
theorem objP_congr {L₁ L₂ : String → Orient → Option V → Option (Option V)} {o p}
    (h : ∀ k ∈ F ∪ p.keys, L₁ k o (p.at k) = L₂ k o (p.at k)) :
    objP L₁ F o p = objP L₂ F o p := by
  have hf : (fun k => if k ∈ F ∪ p.keys then (L₁ k o (p.at k)).join else none) =
      fun k => if k ∈ F ∪ p.keys then (L₂ k o (p.at k)).join else none := funext fun k => by
    rcases Decidable.em (k ∈ F ∪ p.keys) with hk | hk
    · simp only [hk, if_true, h k hk]
    · simp only [hk, if_false]
  unfold objP
  rw [hf]
  exact if_congr (forall₂_congr fun k hk => by rw [h k hk]) rfl rfl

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

/-- Whether no field of a table fills an absent name. -/
def noFill (sems : MapOf (FieldSem V M)) : Bool :=
  decide (∀ k : {k // k ∈ sems.keys}, (sems.2 k).isFill = false)

variable {sems : MapOf (FieldSem V M)} {rc? : Option (Codec V M)}

/-- A property of every field and of the rest codec is a property of every entry's
    codec — which is how the object's per-entry laws are discharged, once each. -/
theorem entryCodec_of {Q : Codec V M → Prop} (hf : ∀ k, Q (sems.2 k).codec)
    (hrc : ∀ c ∈ rc?, Q c) {k c} (h : entryCodec sems rc? k = some c) : Q c := by
  simp only [entryCodec] at h
  cases hsp : sems.at k with
  | some fs => rw [hsp] at h; cases h; exact MapOf.at_forall (Q := fun fs => Q fs.codec) hf hsp
  | none => rw [hsp] at h; exact hrc c h

/-- The object's held set, per entry, in the same vocabulary. -/
theorem objEntryT_eq {kv} :
    objEntryT sems rc? kv ↔ ∃ c, entryCodec sems rc? kv.1 = some c ∧ c.T kv.2 := by
  simp only [objEntryT, entryCodec]
  cases sems.at kv.1 <;> simp

/-- A table with no fill holds no fill at any name. -/
theorem noFill_at (h : noFill sems = true) : ∀ k fs, sems.at k = some fs → fs.isFill = false :=
  fun k _ hs => by obtain ⟨hk, rfl⟩ := MapOf.at_eq_some.mp hs; exact of_decide_eq_true h ⟨k, hk⟩

/-- **The typing of a fill**: the codec of each fill slot writes the constant of the slot. -/
def FillWrites (sems : MapOf (FieldSem V M)) : Prop :=
  ∀ k c v, sems.at k = some (.fill c v) → (c.e v).isSome = true

/-- A table with no fill meets the typing of a fill. -/
theorem fillWrites_of_noFill (h : noFill sems = true) : FillWrites sems :=
  fun k _ _ hs => nomatch noFill_at h k _ hs

/-- An undeclared name keeps absence at every orientation. -/
theorem liftTable_absent {k : String} (hk : k ∉ sems.keys) (o : Orient) :
    liftTable sems rc? k o none = some none := by
  simp only [liftTable, MapOf.at_none hk, absentOf]

/-- At absence a slot that is not a fill answers absence or refuses. -/
theorem liftTable_none {k : String} {o : Orient} {y : Option V}
    (hk : ∀ fs, sems.at k = some fs → fs.isFill = false)
    (h : liftTable sems rc? k o none = some y) : y = none := by
  revert h
  simp only [liftTable]
  match hs : sems.at k with
  | none => intro h; exact (Option.some.inj h).symm
  | some (.req _) => intro h; cases h
  | some (.opt _) => intro h; cases h; rfl
  | some (.fill _ _) => exact absurd (hk _ hs) (by simp [FieldSem.isFill])

/-- A slot that is not a fill acts alike at absence at every orientation. -/
theorem absentOf_of_notFill {o o' : Orient} {x : Option (FieldSem V M)}
    (hx : ∀ fs, x = some fs → fs.isFill = false) : absentOf o x = absentOf o' x := by
  match x, hx with
  | none, _ => rfl
  | some (.req _), _ => rfl
  | some (.opt _), _ => rfl
  | some (.fill _ _), hx => exact absurd (hx _ rfl) (by simp [FieldSem.isFill])

/-- **The object's payload map at an orientation**: the product of the slots over the declared
    names and the present names. -/
def objAt (sems : MapOf (FieldSem V M)) (rc? : Option (Codec V M)) (o : Orient) :
    MapOf V → Option (MapOf V) :=
  objP (liftTable sems rc?) sems.keys o

/-- What the payload map sends at an orientation: each slot sends its lookup, and nothing
    outside the names. -/
theorem objAt_eq {o : Orient} {p q : MapOf V} :
    objAt sems rc? o p = some q ↔
      (∀ k ∈ sems.keys ∪ p.keys, liftTable sems rc? k o (p.at k) = some (q.at k)) ∧
        q.keys ⊆ sems.keys ∪ p.keys :=
  objP_eq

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

/-- **The held set of the slot product**: every absent declared name lets absence be on the
    write, and every present entry is in its entry's set. -/
theorem slotT_all_iff {p : MapOf V} :
    (∀ k, slotT sems rc? k (p.at k)) ↔
      (∀ k ∈ sems.keys, k ∉ p.keys → (absentOf .host (sems.at k)).isSome) ∧
        ∀ k : {k // k ∈ p.keys}, objEntryT sems rc? (k.1, p.get k) := by
  constructor
  · intro h
    refine ⟨fun k _ hkp => ?_, fun k => ?_⟩
    · have := h k; rwa [MapOf.at_none hkp] at this
    · have := h k.1; rwa [MapOf.at_of_mem k] at this
  · rintro ⟨ha, he⟩ k
    rcases Decidable.em (k ∈ p.keys) with hkp | hkp
    · rw [MapOf.at_of_mem ⟨k, hkp⟩]; exact he ⟨k, hkp⟩
    · rw [MapOf.at_none hkp]
      rcases Decidable.em (k ∈ sems.keys) with hk | hk
      · exact ha k hk hkp
      · simp only [slotT, MapOf.at_none hk, absentOf, Option.isSome_some]

/-- Every name, declared or not, sends its lookup. -/
theorem objAt_at {o : Orient} {p q : MapOf V} (h : objAt sems rc? o p = some q) (k : String) :
    liftTable sems rc? k o (p.at k) = some (q.at k) := by
  obtain ⟨hq, hsub⟩ := objAt_eq.mp h
  rcases Decidable.em (k ∈ sems.keys ∪ p.keys) with hk | hk
  · exact hq k hk
  · rw [MapOf.at_none fun h' => hk (hsub h'),
      MapOf.at_none fun h' => hk (Finset.mem_union.mpr (Or.inr h'))]
    exact liftTable_absent (fun h' => hk (Finset.mem_union.mpr (Or.inl h'))) o

/-- **The payload map is the product of the slots over every name**: it sends `p` to `q` exactly
    where the slot of each name sends its lookup. -/
theorem objAt_iff {o : Orient} {p q : MapOf V} :
    objAt sems rc? o p = some q ↔ ∀ k, liftTable sems rc? k o (p.at k) = some (q.at k) :=
  ⟨objAt_at, fun h => objAt_eq.mpr ⟨fun k _ => h k, fun k hk =>
    Finset.mem_union.mpr (Decidable.byContradiction fun hn => by
      have e := h k
      rw [MapOf.at_none fun h' => hn (Or.inr h'), liftTable_absent (fun h' => hn (Or.inl h')) o,
        MapOf.at_of_mem ⟨k, hk⟩] at e
      exact nomatch Option.some.inj e)⟩⟩

/-- A slot reads its table at its own name only. -/
theorem liftTable_at {sems' : MapOf (FieldSem V M)} {k : String} (h : sems.at k = sems'.at k) :
    liftTable sems rc? k = liftTable sems' rc? k := by
  funext o x
  cases x <;> simp only [liftTable, entryCodec, h]

/-! ### The product of two closed objects

A closed object refuses a name that it does not declare. So the product of two closed objects
that declare disjoint names reads each name through the one factor that declares it: the payload
map of the merged table is the pairing of the two payload maps. -/

/-- **Two payload maps side by side**: the first reads the names of `A`, the second reads the
    other names, and the two results join. -/
def objPair (fA fB : MapOf V → Option (MapOf V)) (A : Finset String) (p : MapOf V) :
    Option (MapOf V) :=
  (fA (p.keep fun k => decide (k ∈ A))).bind fun qa =>
    (fB (p.keep fun k => !decide (k ∈ A))).map qa.union

/-- **The payload map of the merged table is the pairing of the two payload maps**, where two
    closed objects declare disjoint names. -/
theorem objAt_union {sa sb : MapOf (FieldSem V M)} (h : Disjoint sa.keys sb.keys) (o : Orient) :
    objAt (sa.union sb) none o = objPair (objAt sa none o) (objAt sb none o) sa.keys := by
  funext p
  have hl : ∀ k, k ∈ sa.keys → liftTable (sa.union sb) none k = liftTable sa none k := fun k hk =>
    liftTable_at (by rw [MapOf.at_union, MapOf.at_of_mem ⟨k, hk⟩]; rfl)
  have hr : ∀ k, k ∉ sa.keys → liftTable (sa.union sb) none k = liftTable sb none k := fun k hk =>
    liftTable_at (by rw [MapOf.at_union, MapOf.at_none hk]; rfl)
  have hb : ∀ k, k ∈ sa.keys → liftTable sb none k o none = some none := fun k hk =>
    liftTable_absent (Finset.disjoint_left.mp h hk) o
  have pos : ∀ k, k ∈ sa.keys → decide (k ∈ sa.keys) = true := fun _ => decide_eq_true
  have neg : ∀ k, k ∉ sa.keys → (!decide (k ∈ sa.keys)) = true := fun _ hk => by simp [hk]
  refine Option.ext fun q => ?_
  simp only [objPair, Option.bind_eq_some_iff, Option.map_eq_some_iff, objAt_iff]
  constructor
  · intro hq
    refine ⟨q.keep fun k => decide (k ∈ sa.keys), fun k => ?_,
      q.keep fun k => !decide (k ∈ sa.keys), fun k => ?_, MapOf.ext_at fun k => ?_⟩
    all_goals rcases Decidable.em (k ∈ sa.keys) with hk | hk
    · rw [MapOf.at_keep_pos _ (pos k hk), MapOf.at_keep_pos _ (pos k hk), ← hl k hk, hq k]
    · rw [MapOf.at_keep_neg _ (decide_eq_false hk), MapOf.at_keep_neg _ (decide_eq_false hk),
        liftTable_absent hk]
    · rw [MapOf.at_keep_neg _ (by simp [hk]), MapOf.at_keep_neg _ (by simp [hk]), hb k hk]
    · rw [MapOf.at_keep_pos _ (neg k hk), MapOf.at_keep_pos _ (neg k hk), ← hr k hk, hq k]
    · rw [MapOf.at_union, MapOf.at_keep_pos _ (pos k hk), MapOf.at_keep_neg _ (by simp [hk]),
        Option.or_none]
    · rw [MapOf.at_union, MapOf.at_keep_neg _ (decide_eq_false hk),
        MapOf.at_keep_pos _ (neg k hk), Option.none_or]
  · rintro ⟨qa, ha, qb, hq, rfl⟩ k
    rw [MapOf.at_union]
    rcases Decidable.em (k ∈ sa.keys) with hk | hk
    · have hq' := hq k
      rw [MapOf.at_keep_neg _ (by simp [hk]), hb k hk] at hq'
      rw [hl k hk, ← MapOf.at_keep_pos p (P := fun k => decide (k ∈ sa.keys)) (pos k hk), ha k,
        ← Option.some.inj hq', Option.or_none]
    · have ha' := ha k
      rw [MapOf.at_keep_neg _ (decide_eq_false hk), liftTable_absent hk] at ha'
      rw [hr k hk, ← MapOf.at_keep_pos p (P := fun k => !decide (k ∈ sa.keys)) (neg k hk), hq k,
        ← Option.some.inj ha', Option.none_or]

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

/-! ### The clauses of the codec laws for the object's payload map -/

/-- The object's held set follows from the entry carriers, slot by slot, where every fill's constant is
    in its codec's held set. The host refuses at construction a constant that its codec cannot
    write. -/
theorem carrier_objectCodec {rest : RestSem V M}
    (hsems : ∀ k, Carrier (sems.2 k).codec)
    (hrc : ∀ rc, rcOf rest = some rc → Carrier rc)
    (hfill : ∀ k c v, sems.2 k = .fill c v → c.T v) :
    Carrier (objectCodec sM sems rest) := by
  -- presence: the entry's codec holds the value it writes, and the value it reads
  have present : ∀ {k o v w}, liftTable sems (rcOf rest) k o (some v) = some w →
      ∃ c a, entryCodec sems (rcOf rest) k = some c ∧ c.f o v = some a ∧ w = some a ∧
        Carrier c := fun h => by
    simp only [liftTable, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨c, hc, hca⟩ := Option.bind_eq_some_iff.mp ha
    exact ⟨c, a, hc, hca, rfl, entryCodec_of hsems hrc hc⟩
  -- absence on the read: the slot answers absence, or a fill answers its constant
  have absentRead : ∀ {k y}, liftTable sems (rcOf rest) k .dual none = some y →
      slotT sems (rcOf rest) k y := by
    intro k y h
    simp only [liftTable] at h
    match hs : sems.at k with
    | none => rw [hs] at h; cases h; simp only [slotT, hs, absentOf, Option.isSome_some]
    | some (.req c) => rw [hs] at h; exact nomatch h
    | some (.opt c) => rw [hs] at h; cases h; simp only [slotT, hs, absentOf, Option.isSome_some]
    | some (.fill c v) =>
      rw [hs] at h
      simp only [absentOf, Orient.c, cond_true] at h
      cases h
      obtain ⟨hk, hget⟩ := MapOf.at_eq_some.mp hs
      exact objEntryT_eq.mpr ⟨c, by simp only [entryCodec, hs, FieldSem.codec], hfill ⟨k, hk⟩ c v hget⟩
  refine carrier_carried (fun {p _} h k => ?_) (fun {q _} h k => ?_)
  · have hk := objAt_at h k
    rcases (p.at k).eq_none_or_eq_some with hx | ⟨v, hx⟩ <;> rw [hx] at hk ⊢
    · simp only [liftTable] at hk
      simp only [slotT, hk, Option.isSome_some]
    · obtain ⟨c, a, hc, hca, -, hC⟩ := present hk
      exact objEntryT_eq.mpr ⟨c, hc, hC.domE hca⟩
  · have hk := objAt_at h k
    rcases (q.at k).eq_none_or_eq_some with hx | ⟨a, hx⟩ <;> rw [hx] at hk
    · exact absentRead hk
    · obtain ⟨c, v, hc, hcv, hv, hC⟩ := present hk
      rw [hv]
      exact objEntryT_eq.mpr ⟨c, hc, hC.ranP hcv⟩

/-- **The inverse law of the payload map**, at every orientation, for a table with no fill:
    each slot inverts its own map, and an undeclared name keeps absence. A fill reads an absent
    name as a value that the write sends to a present name, so a fill is not an inverse. -/
theorem object_inv {rest : RestSem V M} (hnf : noFill sems = true)
    (hf : ∀ k, Lawful member (sems.2 k).codec)
    (hrc : ∀ c ∈ rcOf rest, Lawful member c) (o : Orient) :
    ∀ p q, objAt sems (rcOf rest) o p = some q → objAt sems (rcOf rest) o.op q = some p := by
  intro p q h
  refine objP_inv (L := liftTable sems (rcOf rest)) (fun k o x y h => ?_)
    (fun k o hk => liftTable_absent hk o) o p q h
  cases x with
  | none =>
    obtain rfl := liftTable_none (noFill_at hnf k) h
    simp only [liftTable] at h ⊢
    rwa [absentOf_of_notFill (o' := o) (noFill_at hnf k)]
  | some v =>
    simp only [liftTable, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨c, hc, hcw⟩ := Option.bind_eq_some_iff.mp hw
    simp only [liftTable, hc, Option.bind_some, (entryCodec_of hf hrc hc).inv hcw, Option.map_some]

/-- The keyed product: the doc's current-schema `object`, for a table with no fill. -/
theorem lawful_objectCodec {rest : RestSem V M} (hnf : noFill sems = true)
    (hf : ∀ k, Lawful member (sems.2 k).codec)
    (hrest : ∀ c, rest = .codec c → Lawful member c) :
    Lawful member (objectCodec sM sems rest) :=
  lawful_carried (object_inv hnf hf (rcOf_forall hrest))

/-! The premise `noFill` of the full laws has one exception: a table that reads and writes no map
meets every law, whatever its fill. A required slot of the empty codec gives such a table. -/

/-- A table with a required slot of the empty codec reads and writes no map. -/
theorem objAt_none_of_emptyReq {rest : RestSem V M} {kb : String} (hb : sems.at kb = some (.req Codec.empty))
    (o : Orient) (q : MapOf V) : objAt sems (rcOf rest) o q = none := by
  cases h : objAt sems (rcOf rest) o q with
  | none => rfl
  | some p =>
    have hk := objAt_at h kb
    cases hq : q.at kb with
    | none => rw [hq] at hk; simp [liftTable, hb, absentOf] at hk
    | some w =>
      rw [hq] at hk
      simp [liftTable, entryCodec, hb, FieldSem.codec, Codec.empty] at hk

/-- The table of the exception: a fill at `"a"`, and a required slot of the empty codec at `"b"`. -/
def fillEmptyTable (c : Codec V M) (v : V) : MapOf (FieldSem V M) :=
  ⟨{"a", "b"}, fun k => if k.1 = "a" then .fill c v else .req Codec.empty⟩

/-- The slot at `"b"` of the table of the exception is the required slot of the empty codec. -/
theorem fillEmptyTable_b (c : Codec V M) (v : V) :
    (fillEmptyTable c v).at "b" = some (.req Codec.empty) := rfl

/-- **The object of the table of the exception meets the full laws**, whatever its fill. -/
theorem lawful_fillEmptyTable (c : Codec V M) (v : V) :
    Lawful member (objectCodec sM (fillEmptyTable c v) .refuse) :=
  lawful_carried fun o _ _ h => by
    rw [objAt_none_of_emptyReq (fillEmptyTable_b c v)] at h
    cases h

/-- **A fill whose object meets the full laws**: at the identity codec, the fill slot writes its
    constant. So the full laws do not give `noFill`. -/
theorem fillEmptyTable_id (v : V) :
    Lawful member (objectCodec sM (fillEmptyTable idCodec v) .refuse) ∧
      ((idCodec : Codec V M).e v).isSome = true :=
  ⟨lawful_fillEmptyTable idCodec v, rfl⟩

/-- **A fill that does not write its constant, in an object with the core laws**: at the empty
    codec. So the core laws do not give the typing of a fill. -/
theorem fillEmptyTable_empty (v : V) :
    LawfulCore member (objectCodec sM (fillEmptyTable Codec.empty v) .refuse) ∧
      ((Codec.empty : Codec V M).e v).isSome = false :=
  ⟨(lawful_fillEmptyTable Codec.empty v).core, by simp [Codec.empty]⟩

/-- **The square of the object**: an object migrates slot by slot, at each name of its table and
    each present name. An undeclared name keeps absence, so the square has no premise. -/
theorem mig_objectCodecCore (a : V) :
    (objectCodecCore sM sems rc?).mig a =
      ((sM.p.out a).bind (objP (fun k _ x => (liftTable sems rc? k .dual x).bind
        (liftTable sems rc? k .host)) sems.keys .dual)).map sM.p.into := by
  rw [mig_carried]
  refine congrArg (Option.map _) (congrArg (Option.bind _) (funext fun p => ?_))
  exact objP_comp (fun k hk => liftTable_absent hk .host) p

/-- **The payload map of an object reads back its write**, where the codec of each field and the
    rest codec read back their writes. A fill slot refuses absence at the write. -/
theorem objAt_retract {rest : RestSem V M}
    (hf : ∀ k t a, (sems.2 k).codec.e t = some a → (sems.2 k).codec.p a = some t)
    (hrest : ∀ c, rest = .codec c → ∀ t a, c.e t = some a → c.p a = some t) :
    ∀ x y, objAt sems (rcOf rest) .host x = some y → objAt sems (rcOf rest) .dual y = some x := by
  have hrc := rcOf_forall hrest
  refine objP_back (fun k x y h => ?_) fun k hk => liftTable_absent hk .dual
  cases x with
  | none =>
    simp only [liftTable] at h
    cases hs : sems.at k with
    | none => rw [hs] at h; cases h; simp [liftTable, hs, absentOf]
    | some fs =>
      rw [hs] at h
      cases fs with
      | req c => simp [absentOf] at h
      | opt c => simp only [absentOf, Option.some.injEq] at h; subst h; simp [liftTable, hs, absentOf]
      | fill c v => exact nomatch (h : (none : Option (Option V)) = some y)
  | some v =>
    simp only [liftTable, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨c, hc, hcw⟩ := Option.bind_eq_some_iff.mp hw
    simp only [liftTable, hc, Option.bind_some,
      entryCodec_of (Q := fun c => ∀ t a, c.e t = some a → c.p a = some t) hf hrc hc _ _ hcw,
      Option.map_some]

/-- **The keyed product keeps the core laws** of its fields and its rest codec, where the codec of
    each fill slot writes the constant of the slot. A fill slot refuses absence at the write, and its
    read sends absence to the constant, which the codec of the slot writes. The graded form
    `LawfulLe.objectCodec` needs the depth law of the keyed-map prism, which a summand does not
    carry. -/
theorem lawfulCore_objectCodec {rest : RestSem V M} (hW : FillWrites sems)
    (hf : ∀ k, LawfulCore member (sems.2 k).codec)
    (hrest : ∀ c, rest = .codec c → LawfulCore member c) :
    LawfulCore member (objectCodec sM sems rest) := by
  have hrc := rcOf_forall hrest
  refine lawfulCore_carried (objAt_retract (fun k _ _ h => (hf k).retract h)
    fun c hc _ _ h => (hrest c hc).retract h) fun q p h => objP_isSome fun k _ => ?_
  have hk := objAt_at h k
  rcases (q.at k).eq_none_or_eq_some with hx | ⟨a, hx⟩ <;> rw [hx] at hk
  · simp only [liftTable] at hk
    cases hs : sems.at k with
    | none =>
      rw [hs] at hk; simp only [absentOf, Option.some.injEq] at hk; rw [← hk]
      simp [liftTable, hs, absentOf]
    | some fs =>
      rw [hs] at hk
      cases fs with
      | req c => simp [absentOf] at hk
      | opt c =>
        simp only [absentOf, Option.some.injEq] at hk; rw [← hk]; simp [liftTable, hs, absentOf]
      | fill c v =>
        have hk' : some v = p.at k := Option.some.inj (hk : some (some v) = some (p.at k))
        rw [← hk']
        simp only [liftTable, entryCodec, hs, FieldSem.codec, Option.bind_some, Option.isSome_map]
        exact hW k c v hs
  · simp only [liftTable, Option.map_eq_some_iff] at hk
    obtain ⟨w, hw, hpw⟩ := hk
    obtain ⟨c, hc, hcw⟩ := Option.bind_eq_some_iff.mp hw
    rw [← hpw]
    simp only [liftTable, hc, Option.bind_some, Option.isSome_map]
    exact (entryCodec_of hf hrc hc).canon hcw

end Object

end Calculus.Alg
