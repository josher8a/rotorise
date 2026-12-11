import Calculus.Lang.ScopeBelow
import Calculus.Dynamo.Analysis.ScopeDisjoint
import Calculus.Dynamo.Lang.ScopeSound

/-!
# Containment of closed codecs at DynamoDB

`Closed.below` is the scoped decision of containment over the graph at DynamoDB. DynamoDB supplies
the order of two primitives (`dynLeafLe`, through `Ground.le`), and the split of the boolean base
into its two literals (`Ground.split`), as the host normal form splits it. The law that the
decision reads holds at each orientation (`dynSLaws`), so each datum that the left meaning accepts,
the right meaning accepts too (`Closed.below_sound`).

The kernel checks the verdict of `Closed.below` on concrete pairs at the end of this file. An
object is below an object where, at each name, the left slot is below the right slot at presence
and at absence, and the left block is below the right block. The open block of a pattern is `opaq`,
as the host opens a pattern. An object or a tuple whose positions hold the boolean base is also
below a union where each choice of a literal at those positions is below one option.
-/

namespace Calculus

/-- **The order of two primitives.** A base is below its own base. A literal is below its own base,
    and below the literal of the same value. A base is below no literal. -/
def Ground.le : Ground → Ground → Bool
  | .base k, .base k' => decide (k' = k)
  | .base _, .literal _ _ => false
  | .literal k _, .base k' => decide (k' = k)
  | .literal k v, .literal k' v' => if h : k' = k then decide (v = h ▸ v') else false

/-- **The split of a primitive**, as the host normal form splits it: the boolean base is the join
    of its two literals. The host splits no other base. -/
def Ground.split : Ground → Option (List Ground)
  | .base .boolean => some [.literal .boolean true, .literal .boolean false]
  | _ => none

/-- **The order of DynamoDB primitives**: `Ground.le`, and the split `Ground.split`. -/
instance dynLeafLe : Alg.Scoped.LeafLe dynSig where
  primLe := Ground.le
  split := Ground.split

/-- **The order is antisymmetric**: two primitives that the order puts each below the other are
    one primitive. -/
theorem Ground.le_antisymm : ∀ g g' : Ground, Ground.le g g' = true → Ground.le g' g = true → g = g'
  | .base _, .base _, h, _ => by obtain rfl := of_decide_eq_true h; rfl
  | .base _, .literal _ _, h, _ => nomatch h
  | .literal _ _, .base _, _, h => nomatch h
  | .literal k x, .literal k' x', h, _ => by
      simp only [Ground.le] at h
      split at h
      · next he =>
        subst he
        obtain rfl := of_decide_eq_true h
        rfl
      · exact nomatch h

/-- **The boolean base is the join of its two literals**: each value of the base is one of the two
    literals, at the primitive rows. -/
theorem admV_split : ∀ g gs, Ground.split g = some gs → ∀ v,
    Alg.PrimAdm.admV (S := dynSyn) g v = true →
      ∃ g' ∈ gs, Alg.PrimAdm.admV (S := dynSyn) g' v = true
  | .base .boolean, _, rfl, v, h => by
      cases v with
      | bool b =>
        cases b
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · exact ⟨_, List.mem_cons_self, rfl⟩
      | _ => exact nomatch h
  | .base .string, _, h, _, _ | .base .number, _, h, _, _ | .base .binary, _, h, _, _
  | .base .null, _, h, _, _ | .literal _ _, _, h, _, _ => nomatch h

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
  primEq g g' h h' := by rw [Ground.le_antisymm g g' h h']
  split g gs hs v := by
    have e : ∀ g'' : Ground, PrimAdm.admV (S := dynSyn) g'' v =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome := fun g'' =>
      Bool.eq_iff_iff.mpr (PrimAdm.admV_exact (S := dynSyn) g'' v)
    have hd : ∀ g'' : Ground, ((Mean.ground (B := dynSig) g'').f o v).isSome =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome := fun g'' =>
      Orient.both (P := fun o => ((Mean.ground (B := dynSig) g'').f o v).isSome =
        ((Mean.ground (B := dynSig) g'').f .host v).isSome) rfl
        (congrArg Option.isSome (congrFun (ground_selfdual g'') v).symm) o
    intro hg
    rw [hd, ← e] at hg
    obtain ⟨g', hg', h⟩ := admV_split g gs hs v hg
    exact ⟨g', hg', by rw [hd, ← e]; exact h⟩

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

/-- **The boolean base is below the union of its two literals**: the split of the base gives the
    two literals, and each literal is one option of the union. -/
theorem Closed.below_boolean_unionLiterals :
    (Closed.one .boolean).below
      (Closed.one (.union [.literal .boolean true, .literal .boolean false])) = true := by
  decide

/-- **The boolean base is not below the literal `true`**: the literal `false` of the split is below
    no option. -/
theorem Closed.not_below_boolean_literal :
    (Closed.one .boolean).below (Closed.one (.literal .boolean true)) = false := by
  decide

/-- A set of one `held` at the caller side: the inner term `number`, the outer term `string`, and
    the text adapter `decimalText`. -/
def setHeldNS : Closed :=
  Closed.two (.set 1)
    (.held false Scoped.Graph.Term.number Scoped.Graph.Term.string (.decimalText, false) [])

/-- **A set of a `held` is below the same set**: the two elements are one term (`sameG`), so the two
    sets are one set. -/
theorem Closed.below_setHeld_self : setHeldNS.below setHeldNS = true := by
  decide

/-- A `held` at the caller side over the union of the numbers `1` and `2.5`, with the outer union
    of the texts `"1"` and `"2.5"`, and the text adapter. -/
def heldLits : Closed :=
  Closed.one (.held false
    (Scoped.Graph.Term.union [Scoped.Graph.Term.literal .number (WFNumeral.of "1"),
      Scoped.Graph.Term.literal .number (WFNumeral.of "2.5")])
    (Scoped.Graph.Term.union [Scoped.Graph.Term.literal .string "1",
      Scoped.Graph.Term.literal .string "2.5"]) (.decimalText, false) [])

/-- A `held` at the caller side over `number`, with the outer `string`, and the text adapter. -/
def heldNS : Closed :=
  Closed.one
    (.held false Scoped.Graph.Term.number Scoped.Graph.Term.string (.decimalText, false) [])

/-- **A `held` over less is below a `held` over more at the write**: at the host the caller side is
    the side of the `held`, so the inner and the outer are each below at the host. -/
theorem Closed.belowAt_host_heldLits_heldNS : heldLits.belowAt .host heldNS = true := by
  decide

/-- **A `held` over more is not below a `held` over less at the write**: the inner `number` writes
    numbers that the union of two literals does not write. -/
theorem Closed.not_belowAt_host_heldNS_heldLits : heldNS.belowAt .host heldLits = false := by
  decide

/-- **At both orientations the decision refuses the two `held`s**: at the read, the `held` reads the
    outer at the host on the value that the inner writes, and the row of containment reads one
    orientation, so only the same term is below. The refusal is a gap of completeness. -/
theorem Closed.not_below_heldLits_heldNS : heldLits.below heldNS = false := by
  decide

/-- An object with two required names `"a"` and `"b"` that each hold the boolean base. -/
def objBB : Closed :=
  ⟨2, (fun i => match i with
    | ⟨0, _⟩ => (.object (Scoped.Body.mk {"a", "b"} (fun _ => .req 1) none) : Scoped.Term 2 0)
    | ⟨1, _⟩ => (.boolean : Scoped.Term 2 1)), 0⟩

/-- An object with the names `"a"` and `"b"` that hold the literal booleans `x` and `y`. -/
def objLitBB (x y : Bool) : Scoped.Term 3 0 :=
  .object (Scoped.Body.mk {"a", "b"} (fun k => if k.1 = "a" then .req (if x then 1 else 2)
    else .req (if y then 1 else 2)) none)

/-- A union of objects of literal booleans, one option for each pair of the list. -/
def unionLitBB (l : List (Bool × Bool)) : Closed :=
  ⟨3, (fun i => match i with
    | ⟨0, _⟩ => (.union (l.map fun p => objLitBB p.1 p.2) : Scoped.Term 3 0)
    | ⟨1, _⟩ => (.literal .boolean true : Scoped.Term 3 1)
    | ⟨2, _⟩ => (.literal .boolean false : Scoped.Term 3 2)), 0⟩

/-- **An object of two booleans is below the union of its four parts**: each choice of a literal
    at each name is one option of the union. -/
theorem Closed.below_objBB_unionLiterals :
    objBB.below (unionLitBB [(true, true), (true, false), (false, true), (false, false)]) =
      true := by
  decide

/-- **An object of two booleans is not below the union of three of its parts**: the choice of
    `false` at both names is below no option. -/
theorem Closed.not_below_objBB_threeLiterals :
    objBB.below (unionLitBB [(true, true), (true, false), (false, true)]) = false := by
  decide

/-- **A tuple `[boolean, string]` is below the union of `[true, string]` and `[false, string]`**:
    the choice of a literal at the first position picks one option of the union. -/
theorem Closed.below_tupleBS_unionLiterals :
    (⟨3, (fun i => match i with
      | ⟨0, _⟩ => (.tuple [1, 2] none : Scoped.Term 3 0)
      | ⟨1, _⟩ => (.boolean : Scoped.Term 3 1)
      | ⟨2, _⟩ => (.string : Scoped.Term 3 2)), 0⟩ : Closed).below
    ⟨4, (fun i => match i with
      | ⟨0, _⟩ => (.union [.tuple [1, 2] none, .tuple [3, 2] none] : Scoped.Term 4 0)
      | ⟨1, _⟩ => (.literal .boolean true : Scoped.Term 4 1)
      | ⟨2, _⟩ => (.string : Scoped.Term 4 2)
      | ⟨3, _⟩ => (.literal .boolean false : Scoped.Term 4 3)), 0⟩ = true := by
  decide

end Calculus
