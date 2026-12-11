import Calculus.Lang.ScopeBelow
import Calculus.Dynamo.Analysis.ScopeDisjoint
import Calculus.Dynamo.Lang.ScopeSound

/-!
# Containment of closed codecs at DynamoDB

`Closed.below` is the scoped decision of containment over the graph at DynamoDB. DynamoDB supplies
the order of two primitives (`dynLeafLe`, through `Ground.le`). The law that the decision reads
holds at each orientation (`dynSLaws`), so each datum that the left meaning accepts, the right
meaning accepts too (`Closed.below_sound`).

The kernel checks the verdict of `Closed.below` on concrete pairs at the end of this file. An
object is below an object where, at each name, the left slot is below the right slot at presence
and at absence, and the left block is below the right block. The open block of a pattern is `opaq`,
as the host opens a pattern.
-/

namespace Calculus

/-- **The order of two primitives.** A base is below its own base. A literal is below its own base,
    and below the literal of the same value. A base is below no literal. -/
def Ground.le : Ground → Ground → Bool
  | .base k, .base k' => decide (k' = k)
  | .base _, .literal _ _ => false
  | .literal k _, .base k' => decide (k' = k)
  | .literal k v, .literal k' v' => if h : k' = k then decide (v = h ▸ v') else false

/-- **The order of DynamoDB primitives**: `Ground.le`. -/
instance dynLeafLe : Alg.Scoped.LeafLe dynSig where
  primLe := Ground.le

/-- **A primitive below another writes no value outside the other**, at the primitive rows. -/
theorem admV_prim_le : ∀ g g' : Ground, Ground.le g g' = true →
    ∀ v, Alg.PrimAdm.admV (S := dynSyn) g v = true → Alg.PrimAdm.admV (S := dynSyn) g' v = true
  | .base _, .base _, hp, _, h => by
      obtain rfl := of_decide_eq_true hp; exact h
  | .base _, .literal _ _, hp, _, _ => nomatch hp
  | .literal _ x, .base _, hp, v, h => by
      obtain rfl := of_decide_eq_true hp; exact inBase_of_inL (h : inL _ x v = true)
  | .literal k x, .literal k' x', hp, _, h => by
      simp only [Ground.le] at hp
      split at hp
      · next he =>
        subst he
        obtain rfl := of_decide_eq_true hp
        exact h
      · exact nomatch hp

open Alg in
/-- **The law that containment reads holds at DynamoDB**, at each orientation. -/
theorem dynSLaws (o : Orient) : Alg.Scoped.SLaws dynSyn o where
  prim g g' hp v := by
    have e : ∀ g'' : Ground, PrimAdm.admV (S := dynSyn) g'' v =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome := fun g'' =>
      Bool.eq_iff_iff.mpr (PrimAdm.admV_exact (S := dynSyn) g'' v)
    have h := admV_prim_le g g' hp v
    rw [e, e] at h
    clear e
    revert v
    refine Orient.both (P := fun o => ∀ v, (((Mean.ground (B := dynSig) g).f .host v).isSome = true →
      ((Mean.ground (B := dynSig) g').f .host v).isSome = true) →
        ((Mean.ground (B := dynSig) g).f o v).isSome = true →
          ((Mean.ground (B := dynSig) g').f o v).isSome = true)
      (fun _ h => h) (fun v h => ?_) o
    have h1 : (Mean.ground (B := dynSig) g).f .host v = (Mean.ground (B := dynSig) g).f .dual v :=
      congrFun (ground_selfdual g) v
    have h2 : (Mean.ground (B := dynSig) g').f .host v = (Mean.ground (B := dynSig) g').f .dual v :=
      congrFun (ground_selfdual g') v
    rw [← h1, ← h2]; exact h
  top := Ω_topLaws .host

/-- **Whether each datum of a closed codec is a datum of another**: the decision over the graphs. -/
def Closed.below (x y : Closed) : Bool := Alg.Scoped.below x.scope x.root y.scope y.root

/-- **The decision is sound**: where it answers `true`, each datum that the left meaning accepts at
    an orientation, the right meaning accepts too. -/
theorem Closed.below_sound {x y : Closed} (h : x.below y = true) (α : Table) (o : Alg.Orient)
    (v : Value) : ((x.meaning α).f o v).isSome = true → ((y.meaning α).f o v).isSome = true :=
  Alg.Scoped.below_sound (S := dynSyn) (dynSLaws o) h v

/-- **Whether each datum of a closed codec is a datum of another at one orientation**: the
    decision over the graphs. -/
def Closed.belowAt (o : Alg.Orient) (x y : Closed) : Bool :=
  Alg.Scoped.belowAt o x.scope x.root y.scope y.root

/-- **The decision at one orientation is sound**: where it answers `true`, each datum that the left
    meaning accepts at that orientation, the right meaning accepts too. -/
theorem Closed.belowAt_sound {o : Alg.Orient} {x y : Closed} (h : x.belowAt o y = true) (α : Table)
    (v : Value) : ((x.meaning α).f o v).isSome = true → ((y.meaning α).f o v).isSome = true :=
  Alg.Scoped.belowAt_sound (S := dynSyn) (dynSLaws o) h v

/-! ## Worked pairs -/

/-- An object with one required name `"k"` that holds the literal `"a"`. -/
def objKA : Closed :=
  Closed.two (.object (Scoped.Body.mk {"k"} (fun _ => .req 1) none)) (.literal .string "a")

/-- **A literal text is below the text base.** -/
theorem Closed.below_literal_base :
    (Closed.one (.literal .string "a")).below (Closed.one .string) = true := by
  decide

/-- **The text base is not below a literal text**: the base writes texts that the literal does not
    write. -/
theorem Closed.not_below_base_literal :
    (Closed.one .string).below (Closed.one (.literal .string "a")) = false := by
  decide

/-- **A union of two literal texts is below the text base**: each option is below the base. -/
theorem Closed.below_unionLiterals_base :
    (Closed.one (.union [.literal .string "a", .literal .string "b"])).below
      (Closed.one .string) = true := by
  decide

/-- An object with one required name `"k"` that holds a text. -/
def objKS : Closed :=
  Closed.two (.object (Scoped.Body.mk {"k"} (fun _ => .req 1) none)) .string

/-- An object with one optional name `"k"` that holds the literal `"a"`. -/
def objKAopt : Closed :=
  Closed.two (.object (Scoped.Body.mk {"k"} (fun _ => .optional 1) none)) (.literal .string "a")

/-- An object with the required names `"k"`, which holds the literal `"a"`, and `"j"`, which holds a
    text. The object has no open block. -/
def objKAJS : Closed :=
  ⟨3, (fun i => match i with
    | ⟨0, _⟩ => (.object (Scoped.Body.mk {"k", "j"} (fun x => if x.1 = "k" then .req 1 else .req 2)
        none) : Scoped.Term 3 0)
    | ⟨1, _⟩ => (.literal .string "a" : Scoped.Term 3 1)
    | ⟨2, _⟩ => (.string : Scoped.Term 3 2)), 0⟩

/-- An object with one required name `"k"` that holds a text, and an open block of `opaq`: the
    pattern `{k: string}` as the host opens it. -/
def objKSopen : Closed :=
  ⟨3, (fun i => match i with
    | ⟨0, _⟩ => (.object (Scoped.Body.mk {"k"} (fun _ => .req 1) (some 2)) : Scoped.Term 3 0)
    | ⟨1, _⟩ => (.string : Scoped.Term 3 1)
    | ⟨2, _⟩ => (.opaq : Scoped.Term 3 2)), 0⟩

/-- **An object is below `opaq`**, the top. -/
theorem Closed.below_object_opaq : objKA.below (Closed.one .opaq) = true := by
  decide

/-- **An object is below the same object.** -/
theorem Closed.below_object_self : objKA.below objKA = true := by
  decide

/-- **An object is below an object whose slot is above its slot**: the literal `"a"` is below the
    text base. -/
theorem Closed.below_object_literal_base : objKA.below objKS = true := by
  decide

/-- **An object is not below an object whose slot is below its slot**: the text base writes texts
    that the literal does not write. -/
theorem Closed.not_below_object_base_literal : objKS.below objKA = false := by
  decide

/-- **An optional name is not below a required name**: the left object accepts a map without the
    name, and the right object refuses the map. -/
theorem Closed.not_below_object_optional_required : objKAopt.below objKA = false := by
  decide

/-- An object with one name `"k"` that a `fill` reads as the text `"a"` where the name is absent,
    and that holds the literal `"a"` where the name is present. -/
def objKAfill : Closed :=
  Closed.two (.object (Scoped.Body.mk {"k"} (fun _ => .fill 1 (.str "a")) none))
    (.literal .string "a")

/-- **A `fill` slot is below a required slot at the write**: the write of a `fill` requires the
    name, as the write of a required slot does. -/
theorem Closed.belowAt_host_fill_required : objKAfill.belowAt .host objKA = true := by
  decide

/-- **A `fill` slot is not below a required slot at both orientations**: the read of a `fill`
    accepts an absent name, and the read of a required slot refuses the name. -/
theorem Closed.not_below_fill_required : objKAfill.below objKA = false := by
  decide

/-- **A closed object is below an open pattern**: the name `"k"` is below its slot, and the name
    `"j"` is below the open block `opaq`. -/
theorem Closed.below_object_openPattern : objKAJS.below objKSopen = true := by
  decide

/-- **A set of the literal `"a"` is below a set of texts**: the literal is below the text base,
    and the text base reaches no adapter. -/
theorem Closed.below_set_literal_base :
    (Closed.two (.set 1) (.literal .string "a")).below (Closed.two (.set 1) .string) = true := by
  decide

/-- **A set of texts is not below a set of the literal `"a"`**: the text base writes texts that the
    literal does not write. -/
theorem Closed.not_below_set_base_literal :
    (Closed.two (.set 1) .string).below (Closed.two (.set 1) (.literal .string "a")) = false := by
  decide

/-- **A list `[literal "a"]` is below a list `[string]`**: one length, and the position is below. -/
theorem Closed.below_list_literal_base :
    (Closed.two (.list [1] none []) (.literal .string "a")).below
      (Closed.two (.list [1] none []) .string) = true := by
  decide

/-- **A list `[string]` is not below a list `[literal "a"]`**: the text base writes texts that the
    literal does not write. -/
theorem Closed.not_below_list_base_literal :
    (Closed.two (.list [1] none []) .string).below
      (Closed.two (.list [1] none []) (.literal .string "a")) = false := by
  decide

/-- **A list `[string]` is not below a list `[string, string]`**: the right list writes no list of
    length one. -/
theorem Closed.not_below_list_shortLong :
    (Closed.two (.list [1] none []) .string).below
      (Closed.two (.list [1, 1] none []) .string) = false := by
  decide

/-- **A list `[string, ...string]` is below a list `[...string]`**: the left list writes each length
    from one up, and the right list writes each length from zero up. -/
theorem Closed.below_list_prefixSpread_spread :
    (Closed.two (.list [1] (some 1) []) .string).below
      (Closed.two (.list [] (some 1) []) .string) = true := by
  decide

/-- **A list `[...string]` is not below a list `[string, ...string]`**: the left list writes the
    empty list, and the right list refuses the empty list. -/
theorem Closed.not_below_list_spread_prefixSpread :
    (Closed.two (.list [] (some 1) []) .string).below
      (Closed.two (.list [1] (some 1) []) .string) = false := by
  decide

end Calculus
