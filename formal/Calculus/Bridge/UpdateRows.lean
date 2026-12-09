import Calculus.Bridge.Verdicts
import Calculus.Dynamo.Alg.KeyUpdate
import Calculus.Bridge.ItemRows

/-!
# The rows of a key update

The emitter runs keyUpdates and keyComponents of `src/` on the keys of a schema, the values that
the codec decides, and a change. A row holds the keys as trees with the member of each key (a string
or a number) and the footprint that the host read at the given item, the decided values, the change,
the separator, and what the host gave: a refusal of one of three kinds, or a patch of the touched
keys, where each written key is the attribute at a member with a text, and a removed key has no
value. The comparator reads the footprint of each key at the given item (`Tree.foot`), and states
that the update of the model (`update`) gives the result of the host. The update prints each key at
the member of the key, as `DerivedItem.keyPartOf` does, so a row with a number key holds the host
to the member that the item writer of `src/` writes. The update and the item agree on the key
part: where `update` gives a patch, each entry is the rendered component of the key part of the
changed item (`update_keyPart`), at the member of the key name.

A part of a row names the attribute that it reads, and prints the value as the plain component of
the host does: the upper case name, then the value. A change writes a value or removes the attribute.
A part with a transform or a tag is outside the rows. A name is a path, a list of names, and a name may hold a `.`. The model reads a path through
`PathName`: a write to a path reaches the paths above it and the paths below it, as the host reads it.

A slice row reads the update of a slice of a tagged codec. The row holds the tag and the literals
of the slice, and the host gives no verdict where two variants of the slice disagree. The model of
the row is `updateSlice`.
-/

namespace Calculus

namespace DerivedKey

/-- **The order of the names of a row.** A name is a path, a list of names, and a name may hold a `.`.
    A path is above another where the list of the first is a prefix of the list of the second. -/
instance : PathName (List String) where
  pre m n := m.isPrefixOf n
  pre_refl n := by simp

/-- The key of an item as the host gives it to a patch: a printed key at the member of the key
    (`false` for a string, `true` for a number), no key, or a throw. The host throws where a segment
    holds the separator, where the spec selects nothing, and where the text of a number key is no
    numeral. -/
def Out.written (c : Char) (numeric : Bool) (o : Out) : Option (Option (Bool × String)) :=
  (DerivedItem.carrierOf libraryView c (memberOfNumeric numeric) (memberOfNumeric_ne_b numeric) o).map
    (renderKey (memberOfNumeric numeric))

/-- A key of the schema: the name, whether the member is a number, the tree of the spec, and whether
    the key addresses the table. -/
structure SchemaKey where
  name : String
  numeric : Bool
  tree : Tree (List String)
  ofTable : Bool

/-- The key of the model for a key of the schema. -/
def SchemaKey.keyDef (k : SchemaKey) : KeyDef (List String) Bool :=
  KeyDef.ofTree k.name k.numeric k.tree k.ofTable

/-- A key of the schema, as the host read it: the key, and the footprint that the host read at the
    given item. -/
structure UpdateKey extends SchemaKey where
  footprint : List (List String)

/-- What the host did with an update. A refusal is of one kind: the change writes a decided
    attribute at another value, the change touches a key that it cannot rewrite, or the build of a
    key throws. A patch holds, for a key that it writes, the attribute at a member (`false` for a
    string, `true` for a number) with a text, or none where the key is removed. -/
inductive HostUpdate where
  | decided
  | rewrite
  | unbuilt
  | patch (entries : List (String × Option (Bool × String)))
  deriving DecidableEq

/-- A row of the key update. -/
structure UpdateRow where
  name : String
  keys : List UpdateKey
  decided : List (List String × String)
  changed : List (List String × Option String)
  sep : Char
  host : HostUpdate

/-- The keys of a row, as the model reads them. -/
def UpdateRow.keyDefs (r : UpdateRow) : List (KeyDef (List String) Bool) :=
  r.keys.map (·.keyDef)

/-- A verdict of the model, as the host states it: the kind of a refusal, or the patch. -/
def HostUpdate.ofVerdict : Verdict (Bool × String) → HostUpdate
  | .refused .decided => .decided
  | .refused (.rewrite _) => .rewrite
  | .refused (.unbuilt _) => .unbuilt
  | .patch p => .patch p

/-- What the model gives for a row. -/
def UpdateRow.model (r : UpdateRow) : HostUpdate :=
  .ofVerdict (update (Out.written r.sep) r.keyDefs r.decided r.changed)

/-- The names of two lists are the same set. -/
def sameNames {α : Type} [BEq α] (a b : List α) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- The decided value at a path, as `update` reads it: by the equality of the decidable order of the
    names. The list instance `BEq` of a path is another instance, so a statement names this one. -/
def lookupAt (dec : List (List String × String)) (n : List String) : Option String :=
  @List.lookup _ _ instBEqOfDecidableEq n dec

/-- The footprint that the host read at the given item, against the footprint of the model. -/
def UpdateRow.footOk (r : UpdateRow) : Bool :=
  let g : Item (List String) := given (lookupAt r.decided) ⟨r.changed⟩
  r.keys.all fun k => sameNames k.footprint (k.tree.foot g)

/-- The comparator of a row: the footprints are the host's, and the result is the host's. -/
def updateRowOk (r : UpdateRow) : Bool := r.footOk && decide (r.model = r.host)

/-- **A row that passes states what the host did.** The footprint of each key at the given item is
    the set that the host read, and the update of the model gives the result of the host. -/
theorem updateRowOk_iff (r : UpdateRow) : updateRowOk r = true ↔
    r.footOk = true ∧ r.model = r.host := by
  simp [updateRowOk]

/-- The names of the rows that fail. -/
def failingUpdates (rows : List UpdateRow) : List String :=
  (rows.filter fun r => !updateRowOk r).map UpdateRow.name

/-- **A list with no failing row passes at each row.** -/
theorem updateRowOk_of_failing {rows : List UpdateRow} (h : failingUpdates rows = []) :
    ∀ r ∈ rows, updateRowOk r = true := fun r hr =>
  Bool.eq_false_imp_eq_true.mp fun hq => absurd
    ((congrArg (r.name ∈ ·) h).mp
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, by rw [hq]; rfl⟩)))
    List.not_mem_nil

/-- A row of the key update over a slice: the keys, the values that every variant decides, the
    tag and the literals of the slice, the change, and what the host gave. The host gives `none`
    where two variants of the slice give different updates. A row reads one footprint for each
    literal, so the row holds no footprint, and the rows of `UpdateRow` check the footprint. -/
structure SliceUpdateRow where
  name : String
  keys : List SchemaKey
  decided : List (List String × String)
  tag : List String
  literals : List String
  changed : List (List String × Option String)
  sep : Char
  host : Option HostUpdate

/-- What the model gives for a slice row: the verdict that every literal gives, or `none`. -/
def SliceUpdateRow.model (r : SliceUpdateRow) : Option HostUpdate :=
  (updateSlice (Out.written r.sep) (r.keys.map (·.keyDef)) r.decided r.tag r.literals
    r.changed).map HostUpdate.ofVerdict

/-- The names of the slice rows that fail. -/
def failingSlices (rows : List SliceUpdateRow) : List String :=
  (rows.filter fun r => !decide (r.model = r.host)).map SliceUpdateRow.name

/-- **A slice row that passes states what the host did.** -/
theorem sliceUpdateRow_of_failing {rows : List SliceUpdateRow} (h : failingSlices rows = []) :
    ∀ r ∈ rows, r.model = r.host := fun r hr =>
  of_decide_eq_true (Bool.eq_false_imp_eq_true.mp fun hq => absurd
    ((congrArg (r.name ∈ ·) h).mp
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, by rw [hq]; rfl⟩)))
    List.not_mem_nil)

section Connect

variable {KS : Finset String} {mem : {k // k ∈ KS} → DerivedItem.Member}
  (hb : ∀ k, mem k ≠ DerivedItem.Member.b) (c : Char) (specs : {k // k ∈ KS} → KeySpec (List String))

/-- **A key of the schema is at a key name of the key part.** The name is a key name, the spec of
    the name is the spec of the key, and the member of the name is the member of the key. -/
def KeyDef.AtKeyName (k : KeyDef (List String) Bool) : Prop :=
  ∃ h : k.name ∈ KS, specs ⟨k.name, h⟩ = k.spec ∧ mem ⟨k.name, h⟩ = memberOfNumeric k.mem

/-- **Two reads at one member are one read.** The printed key at the member `m`, and the component
    of the key part at the member `m'`, agree where `m = m'`. -/
theorem render_get_eq {m m' : DerivedItem.Member} (e : m = m') (hm : m ≠ DerivedItem.Member.b)
    (hm' : m' ≠ DerivedItem.Member.b) (o : Out) {w : Option (Bool × String)}
    (hh : (DerivedItem.carrierOf libraryView c m' hm' o).isSome = true)
    (h : (DerivedItem.carrierOf libraryView c m hm o).map (renderKey m) = some w) :
    renderKey m' ((DerivedItem.carrierOf libraryView c m' hm' o).get hh) = w := by
  subst e
  have e' : hm' = hm := rfl
  subst e'
  revert hh
  cases hc : DerivedItem.carrierOf libraryView c m hm' o with
  | none => rw [hc] at h; cases h
  | some z =>
      rw [hc] at h
      intro hh
      simpa [Option.map] using Option.some.inj h

/-- **The patch is the key part of the changed item.** Where `update` gives the patch `P`, and the
    key part of the changed item exists, each entry of `P` is the rendered component of the key part at
    the name of its key. A key outside `P` has the component of the key part of the first item. The
    premises are those of `update_commute`, and that each key of the schema is at a key name of
    the key part (`KeyDef.AtKeyName`). -/
theorem update_keyPart {keys : List (KeyDef (List String) Bool)} {dec : List (List String × String)}
    {ch : List (List String × Option String)} {P : List (String × Option (Bool × String))}
    (hnd : (keys.map KeyDef.name).Nodup) (hP : update (Out.written c) keys dec ch = .patch P)
    {x : Item (List String)} (hx : ∀ n v, lookupAt dec n = some v → x n = some v)
    (ht : ∀ k ∈ keys, KeyDef.AtKeyName (mem := mem) specs k)
    {kp : DerivedItem.KeyPart KS mem}
    (hk : DerivedItem.keyPartOf libraryView hb c specs
      (applied (lookupAt dec) ⟨ch⟩ x) = some kp) :
    ∀ k ∈ keys, ∀ h : k.name ∈ KS,
      (∀ v, (k.name, v) ∈ P → v = renderKey (mem ⟨k.name, h⟩) (kp ⟨k.name, h⟩)) ∧
      ((∀ v, (k.name, v) ∉ P) → ∀ kx, DerivedItem.keyPartOf libraryView hb c specs x = some kx →
        kp ⟨k.name, h⟩ = kx ⟨k.name, h⟩) := by
  intro k hkk h
  obtain ⟨h', hsp, hmem⟩ := ht k hkk
  have e0 : h' = h := rfl
  subst e0
  have hcom := update_commute hnd hP hx k hkk
  unfold DerivedItem.keyPartOf at hk
  split at hk
  next hall =>
    have hkp := congrFun (Option.some.inj hk) ⟨k.name, h'⟩
    refine ⟨fun v hv => ?_, fun hnot kx hkx => ?_⟩
    · have this := hcom.1 v hv
      rw [← hsp] at this
      unfold Out.written at this
      rw [← hkp]
      exact (render_get_eq c hmem.symm (memberOfNumeric_ne_b _) (hb _) _ (hall _) this).symm
    · unfold DerivedItem.keyPartOf at hkx
      split at hkx
      next hall' =>
        have hkx' := congrFun (Option.some.inj hkx) ⟨k.name, h'⟩
        have e : keyOf false false (applied (lookupAt dec) ⟨ch⟩ x) (specs ⟨k.name, h'⟩) =
            keyOf false false x (specs ⟨k.name, h'⟩) := by
          rw [hsp]; exact hcom.2 hnot
        rw [← hkp, ← hkx']
        have key : ∀ o o' : Out, o = o' →
            ∀ (h1 : (DerivedItem.carrierOf libraryView c (mem ⟨k.name, h'⟩) (hb _) o).isSome = true)
              (h2 : (DerivedItem.carrierOf libraryView c (mem ⟨k.name, h'⟩) (hb _) o').isSome = true),
            (DerivedItem.carrierOf libraryView c (mem ⟨k.name, h'⟩) (hb _) o).get h1 =
              (DerivedItem.carrierOf libraryView c (mem ⟨k.name, h'⟩) (hb _) o').get h2 := by
          intro o o' e'; subst e'; intros; rfl
        exact key _ _ e _ _
      next => cases hkx
  next => cases hk

end Connect

end DerivedKey

end Calculus
