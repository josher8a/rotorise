import Calculus.Lang.ScopeCompat

/-!
# Containment over the graph of a closed codec

`Scoped.below` decides the containment of two closed codecs: at the orientation, each datum that
the left meaning accepts, the right meaning accepts too. This is extraction (`extractF`) read on
two closed codecs. The decision reads the flat graph of each closed codec, with one row per
operation of the left operand (`rowSpecS`). The bottom is below each term. A union is below a term
where each option is, and a refinement is below a term where its inner term is. Any other left
term reads the right operand through `rightS`: a union on the right accepts what one option
accepts, and an `opaq` on the right accepts each datum. An object is below an object where, at each
name, the left slot is below the right slot at presence and at absence (`famObjS`). The absence of
a name depends on the orientation, so the row reads the orientation, and `below` runs the walk at
both orientations. The walk is the walk of `Scoped.disjoint`. A fuel bounds the walk, and an empty
fuel answers `false`.

A set is below a set where the left element is below the right element, and the right element
reaches no adapter (`famSetS`). The lift of a set is not monotone in its element at DynamoDB:
an element codec outside the top can send two elements of one set to two kinds of set. A set over
a restriction of the top is monotone (`TopLaws.set_mono`), so the row reads `belowTop`. A list is
below a list where the right shape writes each length that the left shape writes, and each pair of
positions at a common length is below (`listLeG`).

A term is below the same term in the other scope (`sameG`): a leaf unfolds to its entry, and two
nodes have one operation and the same term at each position. A set reads `sameG` on its element,
and a `held` and a `legacy` read `sameG` on the node. A `held` is also below a `held` of the same
side and adapter at an orientation whose caller side is the side of the `held`, where the inner
and the outer are each below (`famHeldS`). A primitive that the signature splits is below a term
where each part is (`LeafLe.split`).

An object is also below a term where each choice of parts is (`splitObjS`). A choice picks one
part at each declared name whose term is a primitive that the signature splits, directly or
through one leaf. Each choice reads the right operand through `rightS`, so two choices can match
two options of a right union. A tuple, a list with no spread, splits at each position in the same
way (`splitListS`). The open block and a spread read many names or elements, so they do not split.
Past a bound on the number of choices (`partsLimit`), the row reads the container as one part. The
proof follows the datum: at each name, the entry of the datum picks a part that accepts the entry
(`obj_step`, `list_step`). The part of a choice is no subterm of the left system, so the row reads
a part against the right term directly (`primBelowG`), and not through the walk.

`Scoped.below_sound` states the soundness against `Closed.meaning`. The pairs that the walk visits
form one relation (`Vis`), and the relation is post-fixed up to the unfolding of two entries
(`vis_postW`). The proof is a rule induction on the derivation of the left answer (`Eval`). The
right side has no derivation, because the proof must produce the right answer. So the proof reads
the right operand by a strong induction on the index of the right entry: an unguarded edge of a
closed codec lowers the entry (`SSys.order`), and `rightS` unfolds an entry at an unguarded
position only. A set, a list and an object read their positions one layer down, so the proof
cuts each position at the depth (`trunc`), as the proof of `Scoped.compat` does.
-/

namespace Calculus.Alg.Scoped

/-- **The order of two primitives**, a fact of the signature: each datum that the left primitive
    accepts, the right primitive accepts too. -/
class LeafLe (B : Sig) where
  /-- Whether each datum of the left primitive is a datum of the right primitive. -/
  primLe : B.Ground → B.Ground → Bool
  /-- **A finite split of a primitive**: the primitives whose join is the primitive, where the
      signature names one. A left primitive is below a right term where each part is. -/
  split : B.Ground → Option (List B.Ground)

variable {B : Sig}

/-! ## One term -/

/-- Whether a graph has no leaf. -/
def noLeafB {N : Nat} (t : Graph B N) : Bool := (List.finRange N).all fun j => !t.lv (TSig B) j

/-- **One operation beside a node**, at the test `f` of each position: the same operation, and
    each position passes `f` against the position of the node. Two primitives are one where the
    order puts each below the other. A refinement, a `legacy` with a reader, a list and an object
    have no test, because the signature decides no equality of a predicate or of a reader. -/
def sameN [LeafLe B] {NR : Nat} : (op : TOp B) → (op.Pos → Graph B NR → Bool) → Graph B NR → Bool
  | .prim g, _, .node (.prim g') _ => LeafLe.primLe g g' && LeafLe.primLe g' g
  | .opaq, _, .node .opaq _ => true
  | .never, _, .node .never _ => true
  | .set, f, .node .set b => f () (b ())
  | .union m, f, .node (.union m') b =>
      if h : m = m' then (List.finRange m).all fun p => f p (b (Fin.cast h p)) else false
  | .held s k₀ ks, f, .node (.held s' k₀' ks') b =>
      decide ((⟨s, k₀ :: ks⟩ : (s : Bool) × List (B.G s × Bool)) = ⟨s', k₀' :: ks'⟩) &&
        f true (b true) && f false (b false)
  | .legacy none, f, .node (.legacy none) b => f true (b true) && f false (b false)
  | _, _, _ => false

/-- **One term in two scopes**, at a fuel: a leaf unfolds to its entry, and two nodes have the same
    operation and the same term at each position. Two such terms have one map in any two systems
    of the scopes (`sameG_f`). An empty fuel answers `false`. -/
def sameG [LeafLe B] {NL NR : Nat} (sL : Fin NL → Graph B NL) (sR : Fin NR → Graph B NR) :
    Nat → Graph B NL → Graph B NR → Bool
  | 0, _, _ => false
  | n + 1, .leaf i, y => sameG sL sR n (sL i) y
  | n + 1, .node op a, .leaf j => sameG sL sR n (.node op a) (sR j)
  | n + 1, .node op a, .node op' b => sameN op (fun p => sameG sL sR n (a p)) (.node op' b)

/-! ## The split of a container -/

/-- **The bound on the choices of a split**, the bound of the host normal form. Past the bound,
    the row reads the container as one part. -/
def partsLimit : Nat := 1024

/-- A primitive node. -/
def primG {N : Nat} (g : B.Ground) : Graph B N := .node (.prim g) fun p => nomatch p

/-- **The primitive of a term**: a primitive node, or a leaf whose entry is a primitive node. -/
def primOfG {N : Nat} (s : Fin N → Graph B N) : Graph B N → Option B.Ground
  | .node (.prim g) _ => some g
  | .leaf i => match s i with
    | .node (.prim g) _ => some g
    | _ => none
  | _ => none

/-- **The parts of a term**: the parts of its primitive, where the signature splits the primitive
    into at least one part. -/
def partsG [LeafLe B] {N : Nat} (s : Fin N → Graph B N) (t : Graph B N) :
    Option (List B.Ground) :=
  match (primOfG s t).bind LeafLe.split with
  | some (g :: gs) => some (g :: gs)
  | _ => none

/-- **A choice of parts at the positions of a node**: a position that the choice names holds the
    primitive of its part, and each other position holds its term. -/
def pickG {N : Nat} {P : Type} (a : P → Graph B N) (sel : P → Option B.Ground) (p : P) :
    Graph B N :=
  match sel p with
  | some g => primG g
  | none => a p

/-- **Each choice of parts passes `k`**: the choice `sel`, extended at each position of the list
    by each part of the position. -/
def splitAll {P : Type} [DecidableEq P] (cand : P → Option (List B.Ground))
    (k : (P → Option B.Ground) → Bool) : List P → (P → Option B.Ground) → Bool
  | [], sel => k sel
  | p :: ps, sel => match cand p with
    | some gs => gs.all fun g => splitAll cand k ps fun q => if q = p then some g else sel q
    | none => splitAll cand k ps sel

/-- The number of choices of parts over a list of positions. -/
def partsN {P : Type} (cand : P → Option (List B.Ground)) : List P → Nat
  | [] => 1
  | p :: ps => (cand p).elim 1 List.length * partsN cand ps

/-- **The split row of a node**: a position of the list splits, the number of choices is within
    the bound, and each choice passes `k`. -/
def splitRowN {P : Type} [DecidableEq P] (cand : P → Option (List B.Ground)) (ps : List P)
    (k : (P → Option B.Ground) → Bool) : Bool :=
  ps.any (fun p => (cand p).isSome) && decide (partsN cand ps ≤ partsLimit) &&
    splitAll cand k ps fun _ => none

instance instDecEqObjPos {fs : Finset String} {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2} :
    DecidableEq (TOp.obj fs md s).Pos :=
  inferInstanceAs (DecidableEq ({x // x ∈ fs} ⊕ Fin s))

instance instDecEqListPos {n m : Nat} {s : Fin 2} : DecidableEq (TOp.list n s m (B := B)).Pos :=
  inferInstanceAs (DecidableEq (Fin n ⊕ Fin s ⊕ Fin m))

/-- **The positions of an object that split**: the declared names. The open block reads many
    names, so the block does not split. -/
def objSplitPos {fs : Finset String} {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2} :
    List (TOp.obj fs md s).Pos :=
  (keyPos fs).map Sum.inl

/-- **The positions of a list that split**: each position of a tuple, a list with no spread. A
    spread reads many elements, so a list with a spread does not split. -/
def tuplePos {n m : Nat} : (s : Fin 2) → List (TOp.list n s m (B := B)).Pos
  | ⟨0, _⟩ => (List.finRange n).map Sum.inl ++ (List.finRange m).map fun i => Sum.inr (Sum.inr i)
  | ⟨1, _⟩ => []

/-- **A choice of parts names a part of each position that it names.** -/
def ChoiceOk {P : Type} (cand : P → Option (List B.Ground)) (sel : P → Option B.Ground) : Prop :=
  ∀ q g, sel q = some g → ∃ gs, cand q = some gs ∧ g ∈ gs

/-- **A choice that `splitAll` reads holds a property**, where the property holds at the start,
    and each position of the list keeps the property for one of its parts. The proof follows the
    choice through the positions, so the part of each position is the part that the property
    picks. -/
theorem splitAll_sound {P : Type} [DecidableEq P] {cand : P → Option (List B.Ground)}
    {k : (P → Option B.Ground) → Bool} (Q : P → Prop) (Acc : (P → Option B.Ground) → Prop)
    (step : ∀ sel p gs, Q p → cand p = some gs → Acc sel → ChoiceOk cand sel →
      ∃ g ∈ gs, Acc fun q => if q = p then some g else sel q) :
    ∀ ps sel, (∀ p ∈ ps, Q p) → splitAll cand k ps sel = true → Acc sel → ChoiceOk cand sel →
      ∃ sel', k sel' = true ∧ Acc sel'
  | [], sel, _, h, hA, _ => ⟨sel, h, hA⟩
  | p :: ps, sel, hQ, h, hA, hI => by
    have hQ' : ∀ q ∈ ps, Q q := fun q hq => hQ q (List.mem_cons_of_mem _ hq)
    simp only [splitAll] at h
    split at h
    · next gs hgs =>
      obtain ⟨g, hg, hA'⟩ := step sel p gs (hQ p List.mem_cons_self) hgs hA hI
      refine splitAll_sound Q Acc step ps _ hQ' (List.all_eq_true.mp h g hg) hA' fun q g' hq => ?_
      rcases Decidable.em (q = p) with hqp | hqp
      · subst hqp
        rw [if_pos rfl] at hq
        cases hq
        exact ⟨gs, hgs, hg⟩
      · rw [if_neg hqp] at hq
        exact hI q g' hq
    · exact splitAll_sound Q Acc step ps sel hQ' h hA hI

/-- **A split row holds a choice with the property**, where the property holds with no part, and
    each position of the list keeps the property for one of its parts. -/
theorem splitRowN_sound {P : Type} [DecidableEq P] {cand : P → Option (List B.Ground)}
    {ps : List P} {k : (P → Option B.Ground) → Bool} (Q : P → Prop) (hQ : ∀ p ∈ ps, Q p)
    (Acc : (P → Option B.Ground) → Prop)
    (step : ∀ sel p gs, Q p → cand p = some gs → Acc sel → ChoiceOk cand sel →
      ∃ g ∈ gs, Acc fun q => if q = p then some g else sel q)
    (h : splitRowN cand ps k = true) (h0 : Acc fun _ => none) : ∃ sel, k sel = true ∧ Acc sel := by
  simp only [splitRowN, Bool.and_eq_true] at h
  exact splitAll_sound Q Acc step ps _ hQ h.2 h0 fun _ _ h => nomatch h

/-! ## The rows -/

section Rows
variable {NL NR : Nat} (sL : Fin NL → Graph B NL) (sR : Fin NR → Graph B NR)

/-- **The rows of the right operand that accept a datum**, the dual of `rightC`. `fam` answers
    each term first. The bottom accepts nothing. A union accepts what one option accepts. An older
    reader accepts what its current term accepts: it writes as the current term, and it reads where
    the current term reads. The current term is behind a wall, so its entries do not unfold. An entry
    unfolds through `restart`. -/
def rightS (restart fam : Graph B NR → Bool) : Graph B NR → Bool
  | .leaf j => fam (.leaf j) || restart (sR j)
  | .node .never _ => false
  | .node (.union m) a => fam (.node (.union m) a) ||
      (List.finRange m).any fun p => rightS restart fam (a p)
  | .node (.legacy r) a => fam (.node (.legacy r) a) || rightS (fun _ => false) fam (a false)
  | y => fam y

/-- The family of the top: an `opaq` on the right accepts each datum. -/
def famTop : Graph B NR → Bool
  | .node .opaq _ => true
  | _ => false

/-- The family of a primitive: a primitive that the order puts above it, or an `opaq`. -/
def famPrimS [LeafLe B] (g : B.Ground) : Graph B NR → Bool
  | .node (.prim g') _ => LeafLe.primLe g g'
  | .node .opaq _ => true
  | _ => false

/-- **Whether a slot accepts the absence of its name** at the orientation: an `optional` slot
    always, a `fill` where the orientation reads (`o.c`), and a required slot never. -/
def absentOkG (o : Orient) : SlotMode B → Bool
  | .req => false
  | .opt => true
  | .fill _ => o.c

/-- **A slot below another at absence**: where the left slot accepts the absence of the name, the
    right slot accepts it too. -/
def absentLeG (o : Orient) (m m' : SlotMode B) : Bool := !absentOkG o m || absentOkG o m'

/-- **A list shape below another**, at the pair test `T`: the right shape writes each length that
    the left shape writes, and each pair of positions at a common length passes `T`. A left shape
    with no spread writes one length. A left spread writes each length from its arity up, so the
    right shape has a spread and an arity at most the left arity. -/
def listLeG {X Y : Type} (T : X → Y → Bool) (pre : List X) (sp : Option X) (suf : List X)
    (pre₂ : List Y) (sp₂ : Option Y) (suf₂ : List Y) : Bool :=
  (match sp, sp₂ with
    | none, _ => (rowOfG pre₂ sp₂ suf₂ (pre.length + suf.length)).isSome
    | some _, some _ => decide (pre₂.length + suf₂.length ≤ pre.length + suf.length)
    | some _, none => false) &&
    alignedAll (allZipT T) pre sp suf pre₂ sp₂ suf₂

/-- **The family of a left object**: a right object where, at each name, the left slot is below the
    right slot at presence and at absence, and the left block is below the right block; or an
    `opaq`. `kid` is the test of a position of the left object below a guard. -/
def famObjS (o : Orient) {fs : Finset String} {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2}
    (a : (TOp.obj fs md s).Pos → Graph B NL) (kid : (TOp.obj fs md s).Pos → Graph B NR → Bool) :
    Graph B NR → Bool
  | .node (.obj fs' md' s') b =>
      (keyPos fs).all (fun x => absentLeG o (md x) (slotAtG (md := md') b x.1).1 &&
        kid (.inl x) (slotAtG (md := md') b x.1).2) &&
      (keyPos fs').all (fun x => absentLeG o (slotAtG (md := md) a x.1).1 (md' x) &&
        slotK kid x.1 (b (.inl x))) &&
      blockX (md := md) s kid (blockG (md := md') s' b)
  | .node .opaq _ => true
  | _ => false

/-- **The family of a left set**: a right set whose element reaches no adapter (`belowTop`), where
    the left element is below the right element at the pair test `kid` below a guard; or an `opaq`.
    A set over an element outside the top can refuse a set whose elements the element accepts, so
    the family reads `belowTop`. A right element of the same term as the left element `x` gives
    the same set. -/
def famSetS [LeafLe B] (x : Graph B NL) (kid : Graph B NR → Bool) : Graph B NR → Bool
  | .node .set b => (belowTop sR (b ()) && kid (b ())) || sameG sL sR (fuel NL NR) x (b ())
  | .node .opaq _ => true
  | _ => false

/-- **The family of a left `held`**: the same term (`sameG`); or, at an orientation whose caller
    side is the side of the `held`, a right `held` with the same side and adapter word, where the
    inner and the outer of the left `held` hold no leaf and are below the inner and the outer of
    the right `held`; or an `opaq`. At the other orientation the `held` reads the outer at the
    dual orientation, on the value that the inner writes, so only the same term is below. -/
def famHeldS [LeafLe B] (o : Orient) {s : Bool} {k₀ : B.G s × Bool} {ks : List (B.G s × Bool)}
    (a : (TOp.held s k₀ ks (B := B)).Pos → Graph B NL)
    (kid : (TOp.held s k₀ ks (B := B)).Pos → Graph B NR → Bool) : Graph B NR → Bool
  | .node (.held s' k₀' ks') b =>
      sameG sL sR (fuel NL NR) (.node (.held s k₀ ks) a) (.node (.held s' k₀' ks') b) ||
        (o.c == s &&
          decide ((⟨s, k₀ :: ks⟩ : (s : Bool) × List (B.G s × Bool)) = ⟨s', k₀' :: ks'⟩) &&
          noLeafB (a true) && noLeafB (a false) && kid true (b true) && kid false (b false))
  | .node .opaq _ => true
  | _ => false

/-- **The family of the same term**: a right term that `sameG` reads as the left term `x`, or an
    `opaq`. -/
def famSameS [LeafLe B] (x : Graph B NL) (y : Graph B NR) : Bool :=
  famTop y || sameG sL sR (fuel NL NR) x y

/-- **The split row of a left primitive**: where the signature splits the primitive, each part
    reads the right operand through `rightS`. -/
def splitRowS [LeafLe B] (restart : Graph B NR → Bool) (g : B.Ground) (y : Graph B NR) : Bool :=
  match LeafLe.split g with
  | some gs => gs.all fun g' => rightS sR restart (famPrimS g') y
  | none => false

/-- **The family of a left list**: a right list that writes each length that the left list writes,
    where each pair of positions at a common length passes the pair test `kid`; or an `opaq`. -/
def famListS {n m : Nat} {s : Fin 2} (kid : (TOp.list n s m (B := B)).Pos → Graph B NR → Bool) :
    Graph B NR → Bool
  | .node (.list _ _ _) b =>
      listLeG kid (listPartsX (B := B) (a := n) (s := s) (b := m) fun p => p).1
        (listPartsX (B := B) (a := n) (s := s) (b := m) fun p => p).2.1
        (listPartsX (B := B) (a := n) (s := s) (b := m) fun p => p).2.2
        (listParts b).1 (listParts b).2.1 (listParts b).2.2
  | .node .opaq _ => true
  | _ => false

/-- **A primitive below a right term**, at a fuel: a leaf unfolds to its entry, a union holds
    where one option does, and any other term reads the family of the primitive. -/
def primBelowG [LeafLe B] (g : B.Ground) : Nat → Graph B NR → Bool
  | 0, _ => false
  | n + 1, .leaf j => primBelowG g n (sR j)
  | n + 1, .node (.union m) b => (List.finRange m).any fun p => primBelowG g n (b p)
  | _ + 1, y => famPrimS g y

/-- **The pair test of a choice of parts**: a position that the choice names reads its part
    through `primBelowG` at the fuel `n`, and each other position reads `kid`. -/
def kidS [LeafLe B] {P : Type} (n : Nat) (kid : P → Graph B NR → Bool)
    (sel : P → Option B.Ground) (p : P) : Graph B NR → Bool :=
  match sel p with
  | some g => primBelowG sR g n
  | none => kid p

/-- **The split row of a left object**: each choice of parts at the declared names reads the
    right operand through `rightS`, with the family of the object at the choice. -/
def splitObjS [LeafLe B] (o : Orient) (restart : Graph B NR → Bool) {fs : Finset String}
    {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2} (a : (TOp.obj fs md s).Pos → Graph B NL)
    (kid : (TOp.obj fs md s).Pos → Graph B NR → Bool) (y : Graph B NR) : Bool :=
  splitRowN (fun p => partsG sL (a p)) (objSplitPos (md := md) (s := s)) fun sel =>
    rightS sR restart (famObjS o (pickG a sel) (kidS sR (fuel NL NR) kid sel)) y

/-- **The split row of a left tuple**: each choice of parts at the positions reads the right
    operand through `rightS`, with the family of the list at the choice. -/
def splitListS [LeafLe B] (restart : Graph B NR → Bool) {n m : Nat} {s : Fin 2}
    (a : (TOp.list n s m (B := B)).Pos → Graph B NL)
    (kid : (TOp.list n s m (B := B)).Pos → Graph B NR → Bool) (y : Graph B NR) : Bool :=
  splitRowN (fun p => partsG sL (a p)) (tuplePos s) fun sel =>
    rightS sR restart (famListS (kidS sR (fuel NL NR) kid sel)) y

/-- **The row of containment** at the orientation, one case for each operation of the left
    operand. -/
def rowSpecS [LeafLe B] (o : Orient) : Row sL sR where
  leaf rs j y := rs (sL j) y
  node rs op a self kid y := match op, a, self, kid with
    | .never, _, _, _ => true
    | .refine _ _, _, self, _ => self () y
    | .union m, _, self, _ => (List.finRange m).all fun p => self p y
    | .prim g, a, _, _ => rightS sR (rs (.node (.prim g) a)) (famPrimS g) y ||
        splitRowS sR (rs (.node (.prim g) a)) g y
    | .obj fs md s, a, _, kid => rightS sR (rs (.node (.obj fs md s) a)) (famObjS o a kid) y ||
        splitObjS sL sR o (rs (.node (.obj fs md s) a)) a kid y
    | .set, a, _, kid => rightS sR (rs (.node .set a)) (famSetS sL sR (a ()) (kid ())) y
    | .list n s m, a, _, kid => rightS sR (rs (.node (.list n s m) a)) (famListS kid) y ||
        splitListS sL sR (rs (.node (.list n s m) a)) a kid y
    | .held s k₀ ks, a, _, kid =>
      rightS sR (rs (.node (.held s k₀ ks) a)) (famHeldS sL sR o a kid) y
    | .legacy r, a, _, _ =>
      rightS sR (rs (.node (.legacy r) a)) (famSameS sL sR (.node (.legacy r) a)) y
    | op, a, _, _ => rightS sR (rs (.node op a)) famTop y

/-- **The walk at a fuel**, the walk of the row of containment at the orientation. -/
def belowG [LeafLe B] (o : Orient) : Nat → Tbl NL NR → Graph B NL → Graph B NR → Bool :=
  walk (rowSpecS sL sR o)

end Rows

/-- **Whether each datum of the left closed codec is a datum of the right closed codec** at one
    orientation, at their roots. This is extraction, which reads one leg. The fuel is the fuel of
    `disjoint`. -/
def belowAt [LeafLe B] {NL NR : Nat} (o : Orient) (dL : Closed B NL) (rL : Fin NL)
    (dR : Closed B NR) (rR : Fin NR) : Bool :=
  belowG dL.graph dR.graph o (fuel NL NR) [] (.leaf rL) (.leaf rR)

/-- **Whether each datum of the left closed codec is a datum of the right closed codec**, at
    their roots and at both orientations. -/
def below [LeafLe B] {NL NR : Nat} (dL : Closed B NL) (rL : Fin NL) (dR : Closed B NR)
    (rR : Fin NR) : Bool :=
  belowAt .host dL rL dR rR && belowAt .dual dL rL dR rR

/-! ## Two objects -/

section Objects
variable {V M : Type} {member : V → M} {sM : Summand (MapOf V) V M member} {o : Orient}

/-- **An object below another**: where the right codec of each name accepts each entry that the
    left codec of the name accepts, and the right slot accepts each absence that the left slot
    accepts, the right object accepts each map that the left object accepts. -/
theorem objectCodec_below {sems₁ sems₂ : MapOf (FieldSem V M)} {rest₁ rest₂ : RestSem V M}
    (hpres : ∀ k c₁ w, entryCodec sems₁ (rcOf rest₁) k = some c₁ → (c₁.f o w).isSome = true →
      ∃ c₂, entryCodec sems₂ (rcOf rest₂) k = some c₂ ∧ (c₂.f o w).isSome = true)
    (habs : ∀ k, (absentOf o (sems₁.at k)).isSome = true → (absentOf o (sems₂.at k)).isSome = true) :
    ∀ v, ((objectCodec sM sems₁ rest₁).f o v).isSome = true →
      ((objectCodec sM sems₂ rest₂).f o v).isSome = true := by
  intro v hv
  simp only [objectCodec, objectCodecCore, carriedCodec, Option.isSome_map] at hv ⊢
  rcases (sM.p.out v).eq_none_or_eq_some with h0 | ⟨x, h0⟩
  · rw [h0] at hv; exact nomatch hv
  rw [h0, Option.bind_some] at hv ⊢
  obtain ⟨ha, he⟩ := objAt_isSome.mp hv
  refine objAt_isSome.mpr ⟨fun k _ hkp => habs k ?_, fun k => ?_⟩
  · rcases Decidable.em (k ∈ sems₁.keys) with h1 | h1
    · exact ha k h1 hkp
    · rw [MapOf.at_none h1]; rfl
  · have h := he k
    rcases (entryCodec sems₁ (rcOf rest₁) k.1).eq_none_or_eq_some with h1 | ⟨c₁, h1⟩
    · rw [h1] at h; exact nomatch h
    · rw [h1, Option.bind_some] at h
      obtain ⟨c₂, h2, hc₂⟩ := hpres k.1 c₁ _ h1 h
      rw [h2, Option.bind_some]; exact hc₂

end Objects

/-- An undeclared name of an object node reads the open block as an `optional` slot. -/
theorem slotAtG_out {N : Nat} {fs : Finset String} {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2}
    (a : (TOp.obj fs md s).Pos → Graph B N) {n : String} (hn : n ∉ fs) :
    slotAtG (md := md) a n = (.opt, blockG (md := md) s a) := by
  unfold slotAtG; rw [dif_neg hn]
  match s, a with
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, _ => rfl

/-- At an undeclared name, the test of the slot is the test of the open block. -/
theorem slotK_out {NR : Nat} {fs : Finset String} {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2}
    (kid : (TOp.obj fs md s).Pos → Graph B NR → Bool) {n : String} (hn : n ∉ fs)
    (u : Graph B NR) : slotK kid n u = blockX (md := md) s kid u := by
  unfold slotK; rw [dif_neg hn]
  match s, kid with
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, _ => rfl

/-- **The laws of a universe that containment reads**, at one orientation, over codecs. -/
structure SLaws (S : Syn) [Sem S] [LeafLe S.sig] (o : Orient) : Prop where
  /-- A primitive that the order puts above another accepts each datum of the other. -/
  prim : ∀ g g', LeafLe.primLe g g' = true → ∀ v,
    ((Mean.ground (B := S.sig) g).f o v).isSome = true →
      ((Mean.ground (B := S.sig) g').f o v).isSome = true
  /-- The laws of the top. The row of a set reads the monotonicity of a set over a restriction of
      the top (`TopLaws.set_mono`). -/
  top : TopLaws S
  /-- Two primitives that the order puts each below the other have one codec. -/
  primEq : ∀ g g', LeafLe.primLe g g' = true → LeafLe.primLe g' g = true →
    Mean.ground (B := S.sig) g = Mean.ground (B := S.sig) g'
  /-- **A split covers its primitive**: each datum that the primitive accepts, one part accepts. -/
  split : ∀ g gs, LeafLe.split g = some gs → ∀ v,
    ((Mean.ground (B := S.sig) g).f o v).isSome = true →
    ∃ g' ∈ gs, ((Mean.ground (B := S.sig) g').f o v).isSome = true

/-! ## Soundness -/

section Sound
variable {S : Syn} [Sem S] {τ : (s : Bool) → TableAt S.sig s} {o : Orient}
  {v : Mean.V (B := S.sig)}

/-- **A union accepts what one of its options accepts.** -/
theorem union_of_acc {N : Nat} (d : GSys τ N) :
    ∀ {m : Nat} (a : Fin m → Graph S.sig N) (p : Fin m), ((mng τ d (a p)).f o v).isSome = true →
      ((mng τ d (.node (TOp.union m) a)).f o v).isSome = true
  | 0, _, p, _ => p.elim0
  | m + 1, a, p, h => by
    rw [mng_union_succ]
    rcases Bool.eq_false_or_eq_true ((mng τ d (a 0)).f o v).isSome with h0 | h0
    · rw [if_pos h0]; exact h0
    · rw [if_neg (fun h' => Bool.false_ne_true (h0.symm.trans h'))]
      revert h
      refine Fin.cases (motive := fun p => ((mng τ d (a p)).f o v).isSome = true → _)
        (fun h => absurd (h0.symm.trans h) Bool.false_ne_true) (fun q h => ?_) p
      exact union_of_acc d (fun q : Fin m => a q.succ) q h

/-- **An older reader accepts what its current term accepts**: it writes as the current term, and
    it reads where the current term reads. -/
theorem extendRead_acc {V M : Type} (c : Codec V M) (r : V → Option V) :
    ∀ o : Orient, ∀ v, (c.f o v).isSome = true → ((c.extendRead r).f o v).isSome = true :=
  Orient.both (P := fun o => ∀ v, (c.f o v).isSome = true → ((c.extendRead r).f o v).isSome = true)
    (fun _ h => h) (fun v h => by
      show (match c.p v with
        | some w => some w
        | none => (r v).filter fun w => (c.e w).isSome).isSome = true
      revert h
      show (c.p v).isSome = true → _
      cases c.p v <;> simp)

/-- **The rows of the right operand accept the datum**, by structural induction on the right term:
    a term of the family accepts it, and each entry that the rows unfold below the bound `n`
    accepts it. -/
theorem rightS_acc {NR : Nat} (dR : GSys τ NR) {restart fam : Graph S.sig NR → Bool} (n : Nat)
    (hfam : ∀ y, fam y = true → ((mng τ dR y).f o v).isSome = true)
    (hres : ∀ j : Fin NR, j.val < n → restart (dR.sys j) = true →
      ((mng τ dR (.leaf j)).f o v).isSome = true) :
    ∀ y : Graph S.sig NR, (∀ k : Fin NR, y.ulv (TSig S.sig) k = true → k.val < n) →
      rightS dR.sys restart fam y = true → ((mng τ dR y).f o v).isSome = true := by
  intro y
  induction y generalizing n restart with
  | leaf j =>
    intro hn h
    simp only [rightS, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hfam _ h
    · exact hres j (hn j (decide_eq_true rfl)) h
  | node op a ih =>
    intro hn h
    cases op with
    | never => exact nomatch h
    | union m =>
      simp only [rightS, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and] at h
      rcases h with h | ⟨p, hp⟩
      · exact hfam _ h
      · exact union_of_acc dR a p
          (ih p n hres (fun k hk => hn k (Flat.ulv_node_iff.mpr ⟨rfl, p, hk⟩)) hp)
    | legacy r =>
      simp only [rightS, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hfam _ h
      · exact extendRead_acc _ _ o v
          (ih false NR (fun _ _ h => by simp at h) (fun k _ => k.isLt) h)
    | prim _ | opaq | set | list _ _ _ | refine _ _ | held _ _ _ | obj _ _ _ =>
      exact hfam _ h

/-- An `opaq` accepts each datum, so the family of the top accepts the datum. -/
theorem famTop_acc {N : Nat} (d : GSys τ N) :
    ∀ y : Graph S.sig N, famTop y = true → ((mng τ d y).f o v).isSome = true
  | .node .opaq _, _ => by rw [mng_of_eval d Eval.opaq]; rfl
  | .leaf _, h => nomatch h
  | .node (.prim _) _, h | .node .never _, h | .node .set _, h | .node (.list _ _ _) _, h
  | .node (.refine _ _) _, h | .node (.held _ _ _) _, h | .node (.legacy _) _, h
  | .node (.obj _ _ _) _, h | .node (.union _) _, h => nomatch h

/-- **A slot accepts the absence of its name** exactly where `absentOkG` says so. -/
theorem absentOf_mkField (m : SlotMode S.sig) (c : Mean.C S.sig) :
    (absentOf o (some (mkField m c))).isSome = absentOkG o m := by
  cases m with
  | req => rfl
  | opt => rfl
  | fill _ => simp only [mkField, absentOf, absentOkG]; cases o.c <;> rfl

/-- **A slot below another at absence accepts the absence where the other does.** -/
theorem absentLe_sound {m m' : SlotMode S.sig} {c c' : Mean.C S.sig} (h : absentLeG o m m' = true)
    (e : (absentOf o (some (mkField m c))).isSome = true) :
    (absentOf o (some (mkField m' c'))).isSome = true := by
  rw [absentOf_mkField] at e ⊢
  simpa only [absentLeG, e, Bool.not_true, Bool.false_or] using h

/-- A cut of the bottom accepts nothing. -/
theorem trunc_never {N : Nat} (d : GSys τ N) (j : Nat) (w : Mean.V (B := S.sig)) :
    ((trunc j (mng τ d Graph.never)).f o w).isSome = false := by
  simp only [Calculus.Alg.Scoped.trunc]; split <;> rfl

/-- **The open block of a left object is below a term** where `blockX` admits the term: the
    bottom where the object has no block, and the block through the pair test otherwise. -/
theorem blockX_below {N N' : Nat} (φL : Graph S.sig N → Mean.C S.sig)
    (φR : Graph S.sig N' → Mean.C S.sig) {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig}
    (s : Fin 2) (a : (TOp.obj fs md s).Pos → Graph S.sig N)
    {kid : (TOp.obj fs md s).Pos → Graph S.sig N' → Bool}
    (hpair : ∀ p u, kid p u = true →
      ∀ w, ((φL (a p)).f o w).isSome = true → ((φR u).f o w).isSome = true)
    (hnevL : ∀ w, ((φL Graph.never).f o w).isSome = false) (u : Graph S.sig N')
    (h : blockX (md := md) s kid u = true) :
    ∀ w, ((φL (blockG (md := md) s a)).f o w).isSome = true → ((φR u).f o w).isSome = true := by
  match s, a, kid, hpair, h with
  | ⟨0, _⟩, _, _, _, _ => exact fun w hw => absurd ((hnevL w).symm.trans hw) Bool.false_ne_true
  | ⟨1, _⟩, _, _, hpair, h => exact hpair _ _ h

/-- **A left object below a right object**, at the codecs of the positions: where `famObjS`
    admits the right object, and each pair of positions that it tests is below, the right object
    accepts each map that the left object accepts. -/
theorem obj_below {N N' : Nat} (φL : Graph S.sig N → Mean.C S.sig)
    (φR : Graph S.sig N' → Mean.C S.sig) {fs fs' : Finset String}
    {md : {x // x ∈ fs} → SlotMode S.sig} {md' : {x // x ∈ fs'} → SlotMode S.sig} {s s' : Fin 2}
    (a : (TOp.obj fs md s).Pos → Graph S.sig N) (b : (TOp.obj fs' md' s').Pos → Graph S.sig N')
    {kid : (TOp.obj fs md s).Pos → Graph S.sig N' → Bool}
    (h : famObjS o a kid (.node (.obj fs' md' s') b) = true)
    (hpair : ∀ p u, kid p u = true →
      ∀ w, ((φL (a p)).f o w).isSome = true → ((φR u).f o w).isSome = true)
    (hnevL : ∀ w, ((φL Graph.never).f o w).isSome = false)
    (hnevR : ∀ w, ((φR Graph.never).f o w).isSome = false) :
    ∀ v, ((TOp.run τ (.obj fs md s) fun p => φL (a p)).f o v).isSome = true →
      ((TOp.run τ (.obj fs' md' s') fun q => φR (b q)).f o v).isSome = true := by
  simp only [famObjS, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨H1, H2⟩, H3⟩ := h
  have hslot : ∀ n w, ((φL (slotAtG (md := md) a n).2).f o w).isSome = true →
      ((φR (slotAtG (md := md') b n).2).f o w).isSome = true := by
    intro n w hw
    rcases Decidable.em (n ∈ fs) with hn | hn
    · rw [slotAtG_mem a ⟨n, hn⟩] at hw
      exact hpair _ _ (H1 ⟨n, hn⟩ (keyPos_complete fs _)).2 w hw
    rw [slotAtG_out a hn] at hw
    rcases Decidable.em (n ∈ fs') with hn' | hn'
    · rw [slotAtG_mem b ⟨n, hn'⟩]
      have h2 := (H2 ⟨n, hn'⟩ (keyPos_complete fs' _)).2
      rw [slotK_out _ hn] at h2
      exact blockX_below φL φR s a hpair hnevL _ h2 w hw
    · rw [slotAtG_out b hn']
      exact blockX_below φL φR s a hpair hnevL _ H3 w hw
  have hmode : ∀ n, absentLeG o (slotAtG (md := md) a n).1 (slotAtG (md := md') b n).1 = true := by
    intro n
    rcases Decidable.em (n ∈ fs) with hn | hn
    · rw [slotAtG_mem a ⟨n, hn⟩]; exact (H1 ⟨n, hn⟩ (keyPos_complete fs _)).1
    rcases Decidable.em (n ∈ fs') with hn' | hn'
    · rw [slotAtG_mem b ⟨n, hn'⟩]; exact (H2 ⟨n, hn'⟩ (keyPos_complete fs' _)).1
    · rw [slotAtG_out a hn, slotAtG_out b hn']; rfl
  simp only [TOp.run]
  split
  · refine objectCodec_below (fun n c₁ w h1 hw => ?_) (fun n e => ?_)
    · obtain ⟨rfl, _⟩ := entry_of_slot φL a n h1
      have hr := hslot n w hw
      rcases Decidable.em (n ∈ fs') with hn' | hn'
      · rw [slotAtG_mem b ⟨n, hn'⟩] at hr
        refine ⟨_, ?_, hr⟩
        unfold entryCodec
        rw [MapOf.at_of_mem (m := ⟨fs', _⟩) ⟨n, hn'⟩]
        exact congrArg some (fieldCodec_mkField _ _)
      · rw [slotAtG_out b hn'] at hr
        unfold entryCodec
        rw [MapOf.at_none (m := ⟨fs', _⟩) hn']
        match s', b, hr with
        | ⟨0, _⟩, _, hr => exact absurd ((hnevR w).symm.trans hr) Bool.false_ne_true
        | ⟨1, _⟩, _, hr => exact ⟨_, rfl, hr⟩
    · rw [absentOf_slot a _ .empty n] at e
      rw [absentOf_slot b _ .empty n]
      exact absentLe_sound (hmode n) e
  · exact fun _ hv => nomatch hv

/-- **A list shape below another gives a covering row**: at each length that the left shape
    writes, the right shape writes a row, and each pair of positions stands in the relation that
    the test implies. -/
theorem listLeG_sound {X Y : Type} {Ag : X → Y → Prop} {T : X → Y → Bool}
    (hT : ∀ x y, T x y = true → Ag x y) {pre suf : List X} {sp : Option X}
    {pre₂ suf₂ : List Y}
    {sp₂ : Option Y} (h : listLeG T pre sp suf pre₂ sp₂ suf₂ = true) {n : Nat} {r : List X}
    (hr : rowOfG pre sp suf n = some r) :
    ∃ r₂, rowOfG pre₂ sp₂ suf₂ n = some r₂ ∧ List.Forall₂ Ag r r₂ := by
  simp only [listLeG, Bool.and_eq_true] at h
  obtain ⟨r₂, h₂⟩ : ∃ r₂, rowOfG pre₂ sp₂ suf₂ n = some r₂ := by
    cases sp with
    | none =>
      rw [rowOfG_none_eq] at hr
      split at hr
      · next hn => subst hn; exact Option.isSome_iff_exists.mp h.1
      · exact nomatch hr
    | some _ =>
      cases sp₂ with
      | none => exact nomatch h.1
      | some _ =>
        have hl := rowOfG_isSome_len' hr
        have hc := of_decide_eq_true h.1
        exact rowOfG_total (by omega)
  exact ⟨r₂, h₂, alignedAll_forall₂ hT h.2 n r r₂ hr h₂⟩

/-- **A set below another**: where the right element is a restriction of the top, and the right
    element accepts each datum that the left element accepts, the right set accepts each set that
    the left set accepts. -/
theorem set_below [TopLaws S] {c c' : Mean.C S.sig} (hsub : Sub c' (Syn.top (S := S)))
    (h : ∀ w, (c.f o w).isSome = true → (c'.f o w).isSome = true) :
    ∀ v, ((TOp.run τ .set fun _ => c).f o v).isSome = true →
      ((TOp.run τ .set fun _ => c').f o v).isSome = true := by
  simp only [TOp.run]
  split
  · next L hL => exact TopLaws.set_mono L hL o c c' hsub h
  · exact fun _ hv => nomatch hv

/-- **A list codec below another**: where, at each length that the left shape writes, the right
    shape writes a row whose positions accept what the left positions accept, the right list
    accepts each list that the left list accepts. -/
theorem listCodec_below (L : ListA (Mean.V (B := S.sig)) (Mean.Mem (B := S.sig)) Mean.mem Mean.d)
    {pre suf pre' suf' : List (Mean.C S.sig)} {sp sp' : Option (Mean.C S.sig)}
    (h : ∀ k r₁, rowOfG pre sp suf k = some r₁ →
      ∃ r₂, rowOfG pre' sp' suf' k = some r₂ ∧
        List.Forall₂ (fun c c' => ∀ w, (c.f o w).isSome = true → (c'.f o w).isSome = true)
          r₁ r₂) :
    ∀ v, ((listCodec L.toSummand pre sp suf).f o v).isSome = true →
      ((listCodec L.toSummand pre' sp' suf').f o v).isSome = true := by
  intro v hv
  rw [listCodec_f] at hv ⊢
  cases hx : L.p.out v with
  | none => rw [hx] at hv; exact nomatch hv
  | some xs =>
    rw [hx] at hv
    simp only [Option.bind_some, Option.isSome_map] at hv ⊢
    unfold alignL at hv ⊢
    rw [slotsL_eq_rowOfG] at hv ⊢
    cases h1 : rowOfG pre sp suf xs.length with
    | none => rw [h1] at hv; exact nomatch hv
    | some row =>
      rw [h1] at hv
      obtain ⟨row', h2, hF⟩ := h _ _ h1
      rw [h2]
      simp only [Option.map_some, Option.bind_some] at hv ⊢
      have hvx := L.p.into_out hx
      refine LeK.trav (k := Mean.d (B := S.sig) v) row row' xs (hF.imp fun _ _ H u _ => H u)
        (fun u hu => ?_) hv
      have := L.d_lt xs u hu
      rw [← hvx] at this
      omega

/-- **A list below another**: where, at each length that the left list writes, the right list
    writes a row whose positions accept what the left positions accept, the right list accepts
    each list that the left list accepts. -/
theorem list_below {n m n' m' : Nat} {s s' : Fin 2}
    {a : (TOp.list n s m (B := S.sig)).Pos → Mean.C S.sig}
    {b : (TOp.list n' s' m' (B := S.sig)).Pos → Mean.C S.sig}
    (h : ∀ k r₁, rowOfG (listPartsX a).1 (listPartsX a).2.1 (listPartsX a).2.2 k = some r₁ →
      ∃ r₂, rowOfG (listPartsX b).1 (listPartsX b).2.1 (listPartsX b).2.2 k = some r₂ ∧
        List.Forall₂ (fun c c' => ∀ w, (c.f o w).isSome = true → (c'.f o w).isSome = true)
          r₁ r₂) :
    ∀ v, ((TOp.run τ (.list n s m) a).f o v).isSome = true →
      ((TOp.run τ (.list n' s' m') b).f o v).isSome = true := by
  simp only [TOp.run]
  split
  · next L _ => exact listCodec_below L h
  · exact fun _ hv => nomatch hv

omit [Sem S] in
/-- A relation over an append splits the right list at the length of the first part. -/
theorem forall₂_append_inv {X Y : Type} {R : X → Y → Prop} :
    ∀ {l₁ l₂ : List X} {ys : List Y}, List.Forall₂ R (l₁ ++ l₂) ys →
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R l₁ ys₁ ∧ List.Forall₂ R l₂ ys₂
  | [], _, ys, h => ⟨[], ys, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hxy h =>
    let ⟨ys₁, ys₂, e, h₁, h₂⟩ := forall₂_append_inv h
    ⟨_ :: ys₁, ys₂, by rw [e]; rfl, .cons hxy h₁, h₂⟩

omit [Sem S] in
/-- A relation over two parts holds over their append. -/
theorem forall₂_append {X Y : Type} {R : X → Y → Prop} {l₁ l₂ : List X} {ys₁ ys₂ : List Y}
    (h₁ : List.Forall₂ R l₁ ys₁) (h₂ : List.Forall₂ R l₂ ys₂) :
    List.Forall₂ R (l₁ ++ l₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hxy _ ih => exact .cons hxy ih

omit [Sem S] in
/-- **One position of a row takes one part**: where each datum of the position is a datum of a
    part, the datum of the position picks one part, and each row that holds the part at the
    position, and the row elsewhere, keeps the relation. -/
theorem forall₂_ofFn_pick {X Y Z : Type} {R : X → Y → Prop} (F : Z → X) {gs : List Z}
    (hne : gs ≠ []) :
    ∀ {k : Nat} (f : Fin k → X) (i : Fin k) {ys : List Y}, List.Forall₂ R (List.ofFn f) ys →
      (∀ u, R (f i) u → ∃ g ∈ gs, R (F g) u) →
      ∃ g ∈ gs, ∀ f' : Fin k → X, f' i = F g → (∀ j, j ≠ i → f' j = f j) →
        List.Forall₂ R (List.ofFn f') ys
  | 0, _, i, _, _, _ => i.elim0
  | k + 1, f, i, _, h, hcov => by
    rw [List.ofFn_succ] at h
    cases h with
    | cons hy ht =>
      refine Fin.cases (motive := fun i => (∀ u, R (f i) u → ∃ g ∈ gs, R (F g) u) →
        ∃ g ∈ gs, ∀ f' : Fin (k + 1) → X, f' i = F g → (∀ j, j ≠ i → f' j = f j) →
          List.Forall₂ R (List.ofFn f') _) ?_ ?_ i hcov
      · intro hcov
        obtain ⟨g, hg, hr⟩ := hcov _ hy
        refine ⟨g, hg, fun f' h0 hs => ?_⟩
        rw [List.ofFn_succ, h0]
        have e : (fun j : Fin k => f' j.succ) = fun j => f j.succ :=
          funext fun j => hs j.succ (Fin.succ_ne_zero j)
        exact .cons hr (by rw [e]; exact ht)
      · intro i' hcov
        obtain ⟨g, hg, H⟩ := forall₂_ofFn_pick F hne (fun j => f j.succ) i' ht hcov
        refine ⟨g, hg, fun f' h0 hs => ?_⟩
        rw [List.ofFn_succ, hs 0 (Fin.succ_ne_zero i').symm]
        exact .cons hy (H (fun j => f' j.succ) h0
          fun j hj => hs j.succ fun e => hj (Fin.succ_inj.mp e))

omit [Sem S] in
/-- A row of the same positions keeps the relation. -/
theorem forall₂_ofFn_congr {X Y : Type} {R : X → Y → Prop} {k : Nat} {f f' : Fin k → X}
    {ys : List Y} (h : List.Forall₂ R (List.ofFn f) ys) (e : ∀ j, f' j = f j) :
    List.Forall₂ R (List.ofFn f') ys := by
  rw [show f' = f from funext e]
  exact h

/-- A traversal of a zip that succeeds accepts each position of the row. -/
theorem forall₂_of_trav :
    ∀ (row : List (Mean.C S.sig)) (xs : List (Mean.V (B := S.sig))), row.length = xs.length →
      (traverse (fun cx : Mean.C S.sig × Mean.V (B := S.sig) => cx.1.f o cx.2)
        (row.zip xs)).isSome = true →
      List.Forall₂ (fun c x => (c.f o x).isSome = true) row xs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | c :: cs, x :: xs, h, ht => by
    rw [List.zip_cons_cons, traverse_cons_isSome, Bool.and_eq_true] at ht
    exact .cons ht.1 (forall₂_of_trav cs xs (by simpa using h) ht.2)

/-- A traversal of a zip succeeds where each position of the row accepts its datum. -/
theorem trav_of_forall₂ {row : List (Mean.C S.sig)} {xs : List (Mean.V (B := S.sig))}
    (h : List.Forall₂ (fun c x => (c.f o x).isSome = true) row xs) :
    (traverse (fun cx : Mean.C S.sig × Mean.V (B := S.sig) => cx.1.f o cx.2)
      (row.zip xs)).isSome = true := by
  induction h with
  | nil => rfl
  | cons hc _ ih =>
    rw [List.zip_cons_cons, traverse_cons_isSome, Bool.and_eq_true]
    exact ⟨hc, ih⟩

/-- **A datum of an object takes one part at a declared name**: where each datum of the slot is
    a datum of a part, the entry of the name picks one part, and the object with the part accepts
    the datum. An absent name takes the first part. -/
theorem obj_step {fs : Finset String} {md : {x // x ∈ fs} → SlotMode S.sig} {s : Fin 2}
    (c : (TOp.obj fs md s).Pos → Mean.C S.sig) {p : (TOp.obj fs md s).Pos} (x : {x // x ∈ fs})
    (hp : p = .inl x) {gs : List S.sig.Ground} (hne : gs ≠ [])
    (hcov : ∀ u, ((c (.inl x)).f o u).isSome = true →
      ∃ g ∈ gs, ((Mean.ground (B := S.sig) g).f o u).isSome = true)
    (hv : ((TOp.run τ (.obj fs md s) c).f o v).isSome = true) :
    ∃ g ∈ gs, ((TOp.run τ (.obj fs md s) fun q =>
      if q = p then Mean.ground (B := S.sig) g else c q).f o v).isSome = true := by
  subst hp
  obtain ⟨xn, hxn⟩ := x
  revert hv
  simp only [TOp.run]
  split
  · next F _ =>
    intro hv
    simp only [objectCodec, objectCodecCore, carriedCodec, Option.isSome_map] at hv ⊢
    rcases (F.toSummand.p.out v).eq_none_or_eq_some with h0 | ⟨m, h0⟩
    · rw [h0] at hv; exact nomatch hv
    rw [h0, Option.bind_some] at hv
    simp only [h0, Option.bind_some]
    obtain ⟨ha, he⟩ := objAt_isSome.mp hv
    obtain ⟨g, hg, hgu⟩ : ∃ g ∈ gs, ∀ hk : xn ∈ m.keys,
        ((Mean.ground (B := S.sig) g).f o (m.get ⟨xn, hk⟩)).isSome = true := by
      rcases Decidable.em (xn ∈ m.keys) with hk | hk
      · have h := he ⟨xn, hk⟩
        unfold entryCodec at h
        rw [MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨xn, hxn⟩] at h
        simp only [Option.bind_some, fieldCodec_mkField] at h
        obtain ⟨g, hg, hu⟩ := hcov _ h
        exact ⟨g, hg, fun _ => hu⟩
      · match gs, hne with
        | g :: _, _ => exact ⟨g, List.mem_cons_self, fun h => absurd h hk⟩
    refine ⟨g, hg, objAt_isSome.mpr ⟨fun k hk hkp => ?_, fun k => ?_⟩⟩
    · have hk' : k ∈ fs := hk
      have h1 := ha k hk' hkp
      rw [MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k, hk'⟩, absentOf_mkField] at h1
      rw [MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k, hk'⟩, absentOf_mkField]
      exact h1
    · have h := he k
      unfold entryCodec at h ⊢
      rcases Decidable.em (k.1 ∈ fs) with hf | hf
      · rw [MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k.1, hf⟩] at h
        rw [MapOf.at_of_mem (m := ⟨fs, _⟩) ⟨k.1, hf⟩]
        simp only [Option.bind_some, fieldCodec_mkField] at h ⊢
        split
        · next he' =>
          have hkx : k.1 = xn := congrArg Subtype.val (Sum.inl.inj he')
          have e : k = ⟨xn, hkx ▸ k.2⟩ := Subtype.ext hkx
          rw [e]
          exact hgu _
        · exact h
      · rw [MapOf.at_none (m := ⟨fs, _⟩) hf] at h
        rw [MapOf.at_none (m := ⟨fs, _⟩) hf]
        exact h
  · exact fun hv => nomatch hv

/-- **A datum of a tuple takes one part at a position**: where each datum of the position is a
    datum of a part, the element at the position picks one part, and the tuple with the part
    accepts the datum. -/
theorem list_step {n m : Nat} {s : Fin 2} (c : (TOp.list n s m (B := S.sig)).Pos → Mean.C S.sig)
    {p : (TOp.list n s m (B := S.sig)).Pos} (hp : p ∈ tuplePos s) {gs : List S.sig.Ground}
    (hne : gs ≠ [])
    (hcov : ∀ u, ((c p).f o u).isSome = true →
      ∃ g ∈ gs, ((Mean.ground (B := S.sig) g).f o u).isSome = true)
    (hv : ((TOp.run τ (.list n s m) c).f o v).isSome = true) :
    ∃ g ∈ gs, ((TOp.run τ (.list n s m) fun q =>
      if q = p then Mean.ground (B := S.sig) g else c q).f o v).isSome = true := by
  match s, c, p, hp, hcov, hv with
  | ⟨1, _⟩, _, _, hp, _, _ => exact nomatch hp
  | ⟨0, _⟩, c, p, hp, hcov, hv =>
  revert hv
  simp only [TOp.run]
  split
  · next L _ =>
    intro hv
    rw [listCodec_f] at hv
    cases hx : L.p.out v with
    | none => rw [hx] at hv; exact nomatch hv
    | some xs =>
      rw [hx] at hv
      simp only [Option.bind_some, Option.isSome_map] at hv
      unfold alignL at hv
      rw [slotsL_eq_rowOfG] at hv
      simp only [optOf, rowOfG, List.length_ofFn] at hv
      split at hv
      · next hlen =>
        simp only [Option.map_some, Option.bind_some] at hv
        have hF := forall₂_of_trav _ xs (by simp [hlen]) hv
        obtain ⟨ys₁, ys₂, rfl, h₁, h₂⟩ := forall₂_append_inv hF
        have close : ∀ pre suf : List (Mean.C S.sig), pre.length = n → suf.length = m →
            List.Forall₂ (fun c x => (c.f o x).isSome = true) (pre ++ suf) (ys₁ ++ ys₂) →
            ((listCodec L.toSummand pre none suf).f o v).isSome = true := by
          intro pre suf hpre hsuf hF'
          rw [listCodec_f, hx]
          simp only [Option.bind_some, Option.isSome_map]
          unfold alignL
          rw [slotsL_eq_rowOfG]
          simp only [rowOfG, hpre, hsuf, if_pos hlen, Option.map_some, Option.bind_some]
          exact trav_of_forall₂ hF'
        rcases p with i | q | i
        · obtain ⟨g, hg, H⟩ := forall₂_ofFn_pick (R := fun c x => (c.f o x).isSome = true)
            (Mean.ground (B := S.sig)) hne (fun j => c (.inl j)) i h₁ hcov
          refine ⟨g, hg, ?_⟩
          simp only [optOf]
          refine close _ _ List.length_ofFn List.length_ofFn
            (forall₂_append (H _ ?_ fun j hj => ?_) (forall₂_ofFn_congr h₂ fun j => ?_))
          · split
            · rfl
            · next h => exact absurd rfl h
          · split
            · next h => exact absurd (Sum.inl.inj h) hj
            · rfl
          · split
            · next h => exact nomatch h
            · rfl
        · exact absurd q.2 (Nat.not_lt_zero _)
        · obtain ⟨g, hg, H⟩ := forall₂_ofFn_pick (R := fun c x => (c.f o x).isSome = true)
            (Mean.ground (B := S.sig)) hne (fun j => c (.inr (.inr j))) i h₂ hcov
          refine ⟨g, hg, ?_⟩
          simp only [optOf]
          refine close _ _ List.length_ofFn List.length_ofFn
            (forall₂_append (forall₂_ofFn_congr h₁ fun j => ?_) (H _ ?_ fun j hj => ?_))
          · split
            · next h => exact nomatch h
            · rfl
          · split
            · rfl
            · next h => exact absurd rfl h
          · split
            · next h => exact absurd (Sum.inr.inj (Sum.inr.inj h)) hj
            · rfl
      · exact nomatch hv
  · exact fun hv => nomatch hv

/-- **The terms of a choice extended at a position**: the position holds the primitive of its
    part, and each other position holds the term of the choice. -/
theorem pick_upd {N : Nat} (d : GSys τ N) {P : Type} [DecidableEq P] (a : P → Graph S.sig N)
    (sel : P → Option S.sig.Ground) (p : P) (g : S.sig.Ground) :
    (fun q => mng τ d (pickG a (fun q' => if q' = p then some g else sel q') q)) =
      fun q => if q = p then Mean.ground (B := S.sig) g else mng τ d (pickG a sel q) := by
  funext q
  rcases Decidable.em (q = p) with h | h
  · simp only [pickG, if_pos h]; rfl
  · simp only [pickG, if_neg h]

omit [Sem S] in
/-- A graph that `noLeafB` admits has no leaf. -/
theorem noLeaf_of_noLeafB {N : Nat} {t : Graph S.sig N} (h : noLeafB t = true) : NoLeaf t :=
  fun j => by simpa using List.all_eq_true.mp h j (List.mem_finRange j)

/-- **A `held` below another at the caller side of the `held`**: at an orientation whose caller
    side is the side `s`, the `held` reads its outer and its inner at the orientation, on the
    datum. So a `held` over an inner and an outer that accept more accepts more. -/
theorem held1_below {V M M₁ : Type} {s : Bool} {c c' : Codec V M} {P P' : Codec V M₁}
    {w : PairAt V} (hs : o.c = s) (hc : ∀ u, (c.f o u).isSome = true → (c'.f o u).isSome = true)
    (hP : ∀ u, (P.f o u).isSome = true → (P'.f o u).isSome = true) :
    ∀ v, ((held1 s c P w).f o v).isSome = true → ((held1 s c' P' w).f o v).isSome = true := by
  subst hs
  have hs' : (o.s != o.c) = true := bne_iff_ne.mpr fun h => o.2 h.symm
  intro v h
  simp only [held1_f_isSome, bne_self_eq_false, Bool.false_or, hs', Bool.true_or, gate_true,
    Bool.and_eq_true] at h ⊢
  exact ⟨hP _ h.1, hc _ h.2⟩

variable [LeafLe S.sig]

omit [LeafLe S.sig] in
/-- **The map of an operation reads the maps of its positions**: two families of positions with
    one map at each position give one map. A `keep` and a `down` operation read the law of the
    algebra, and a wall reads the maps of its two terms. -/
theorem run_f_congr {op : TOp S.sig} {a b : op.Pos → Mean.C S.sig} (h : ∀ p, (a p).f = (b p).f) :
    (TOp.run τ op a).f = (TOp.run τ op b).f := by
  funext o x
  have hd : ∀ p, AgreeLe Mean.d (Mean.d (B := S.sig) x) (a p) (b p) :=
    fun p => ⟨fun o' y _ => congrFun (congrFun (h p) o') y⟩
  have hkeep : op.kind = .keep → (TOp.run τ op a).f o x = (TOp.run τ op b).f o x :=
    fun hk => ((TStep_lawful τ).keep op hk _ a b hd).f o x (Nat.le_refl _)
  have hdown : op.kind = .down → (TOp.run τ op a).f o x = (TOp.run τ op b).f o x :=
    fun hk => ((TStep_lawful τ).down op hk _ a b hd).f o x (Nat.le_succ _)
  cases op with
  | prim _ | opaq | never | refine _ _ | union _ => exact hkeep rfl
  | set | list _ _ _ | obj _ _ _ => exact hdown rfl
  | held s k₀ ks => simp only [TOp.run, held1, refine2, adapt2, Codec.e, Codec.p, h true, h false]
  | legacy r =>
    simp only [TOp.run, Codec.extendRead, Codec.ofEP, Codec.e, Codec.p, h true, h false]

/-- **One term has one map in two systems**: where `sameG` admits two terms, a leaf unfolds to its
    entry, which has the map of the leaf, and two nodes of one operation over positions of one map
    have one map. -/
theorem sameG_f (laws : SLaws S o) {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) :
    ∀ n (x : Graph S.sig NL) (y : Graph S.sig NR), sameG dL.sys dR.sys n x y = true →
      (mng τ dL x).f = (mng τ dR y).f := by
  intro n
  induction n with
  | zero => exact fun _ _ h => nomatch h
  | succ n ih =>
  have hrun : ∀ (op : TOp S.sig) (a₁ : op.Pos → Graph S.sig NL) (b₁ : op.Pos → Graph S.sig NR),
      (∀ p, (mng τ dL (a₁ p)).f = (mng τ dR (b₁ p)).f) →
      (mng τ dL (.node op a₁)).f = (mng τ dR (.node op b₁)).f :=
    fun _ a₁ b₁ hp => run_f_congr (a := fun p => mng τ dL (a₁ p)) (b := fun p => mng τ dR (b₁ p)) hp
  intro x y h
  cases x with
  | leaf i => rw [mng_leaf]; exact ih _ y h
  | node op a =>
  cases y with
  | leaf j => rw [mng_leaf dR]; exact ih _ _ h
  | node op' b =>
  cases op with
  | prim g =>
    cases op' with
    | prim g' =>
      simp only [sameG, sameN, Bool.and_eq_true] at h
      exact congrArg Codec.f (laws.primEq g g' h.1 h.2)
    | opaq | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy _ | obj _ _ _
    | union _ => exact nomatch h
  | opaq =>
    cases op' with
    | opaq => rfl
    | prim _ | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy _ | obj _ _ _
    | union _ => exact nomatch h
  | never =>
    cases op' with
    | never => rfl
    | prim _ | opaq | set | list _ _ _ | refine _ _ | held _ _ _ | legacy _ | obj _ _ _
    | union _ => exact nomatch h
  | set =>
    cases op' with
    | set => exact hrun .set a b fun _ => ih (a ()) (b ()) h
    | prim _ | opaq | never | list _ _ _ | refine _ _ | held _ _ _ | legacy _ | obj _ _ _
    | union _ => exact nomatch h
  | union m =>
    cases op' with
    | union m' =>
      simp only [sameG, sameN] at h
      split at h
      · next hm =>
        subst hm
        exact hrun (.union m) a b fun p =>
          ih (a p) (b p) (List.all_eq_true.mp h p (List.mem_finRange p))
      · exact nomatch h
    | prim _ | opaq | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy _
    | obj _ _ _ => exact nomatch h
  | held s k₀ ks =>
    cases op' with
    | held s' k₀' ks' =>
      simp only [sameG, sameN, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨he, h1⟩, h2⟩ := h
      cases he
      exact hrun (.held s k₀ ks) a b fun
        | true => ih (a true) (b true) h1
        | false => ih (a false) (b false) h2
    | prim _ | opaq | never | set | list _ _ _ | refine _ _ | legacy _ | obj _ _ _
    | union _ => exact nomatch h
  | legacy r =>
    cases r with
    | some _ => exact nomatch h
    | none =>
      cases op' with
      | legacy r' =>
        cases r' with
        | some _ => exact nomatch h
        | none =>
          simp only [sameG, sameN, Bool.and_eq_true] at h
          exact hrun (.legacy none) a b fun
            | true => ih (a true) (b true) h.1
            | false => ih (a false) (b false) h.2
      | prim _ | opaq | never | set | list _ _ _ | refine _ _ | held _ _ _ | obj _ _ _
      | union _ => exact nomatch h
  | list _ _ _ | refine _ _ | obj _ _ _ => exact nomatch h

/-- The family of a primitive that accepts the datum accepts the datum: the law of the order, or
    an `opaq`. -/
theorem famPrimS_acc (laws : SLaws S o) {N : Nat} (d : GSys τ N) {g : S.sig.Ground}
    (hg : ((Mean.ground (B := S.sig) g).f o v).isSome = true) :
    ∀ y : Graph S.sig N, famPrimS g y = true → ((mng τ d y).f o v).isSome = true
  | .node (.prim g') _, h => laws.prim g g' h v hg
  | .node .opaq _, _ => by rw [mng_of_eval d Eval.opaq]; rfl
  | .leaf _, h => nomatch h
  | .node .never _, h | .node .set _, h | .node (.list _ _ _) _, h
  | .node (.refine _ _) _, h | .node (.held _ _ _) _, h | .node (.legacy _) _, h
  | .node (.obj _ _ _) _, h | .node (.union _) _, h => nomatch h

/-- **A primitive below a right term accepts the datum there**, where the primitive accepts the
    datum. -/
theorem primBelowG_acc (laws : SLaws S o) {N : Nat} (d : GSys τ N) {g : S.sig.Ground}
    {u : Mean.V (B := S.sig)} (hg : ((Mean.ground (B := S.sig) g).f o u).isSome = true) :
    ∀ n (y : Graph S.sig N), primBelowG d.sys g n y = true → ((mng τ d y).f o u).isSome = true
  | 0, _, h => nomatch h
  | n + 1, .leaf j, h => by
    rw [mng_leaf]
    exact primBelowG_acc laws d hg n _ h
  | n + 1, .node (.union m) b, h => by
    simp only [primBelowG, List.any_eq_true, List.mem_finRange, true_and] at h
    obtain ⟨p, hp⟩ := h
    exact union_of_acc d b p (primBelowG_acc laws d hg n _ hp)
  | _ + 1, .node (.prim _) _, h | _ + 1, .node .opaq _, h | _ + 1, .node .never _, h
  | _ + 1, .node .set _, h | _ + 1, .node (.list _ _ _) _, h | _ + 1, .node (.refine _ _) _, h
  | _ + 1, .node (.held _ _ _) _, h | _ + 1, .node (.legacy _) _, h
  | _ + 1, .node (.obj _ _ _) _, h => famPrimS_acc laws d hg _ h

omit [Sem S] in
/-- The parts of a term come from the split of its primitive, and hold at least one part. -/
theorem partsG_spec {N : Nat} {s : Fin N → Graph S.sig N} {t : Graph S.sig N}
    {gs : List S.sig.Ground} (h : partsG s t = some gs) :
    ∃ g, primOfG s t = some g ∧ LeafLe.split g = some gs ∧ gs ≠ [] := by
  unfold partsG at h
  split at h
  · next g' gs' he =>
    cases h
    cases hp : primOfG s t with
    | none => simp only [hp, Option.bind_none] at he; exact nomatch he
    | some g =>
      simp only [hp, Option.bind_some] at he
      exact ⟨g, rfl, he, List.cons_ne_nil _ _⟩
  · exact nomatch h

omit [LeafLe S.sig] in
/-- **The primitive of a term is its meaning.** -/
theorem primOfG_f {N : Nat} (d : GSys τ N) {t : Graph S.sig N} {g : S.sig.Ground}
    (h : primOfG d.sys t = some g) : (mng τ d t).f = (Mean.ground (B := S.sig) g).f := by
  cases t with
  | leaf i =>
    rw [mng_leaf]
    simp only [primOfG] at h
    split at h
    · next g' a' he =>
      cases h
      rw [he]
      rfl
    · exact nomatch h
  | node op a =>
    cases op with
    | prim g' =>
      cases h
      rfl
    | opaq | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy _ | obj _ _ _
    | union _ => exact nomatch h

/-- **The term of a choice at a position that splits is below its parts**: each datum of the
    term is a datum of a part. -/
theorem pick_cov (laws : SLaws S o) {N : Nat} (d : GSys τ N) {P : Type} (a : P → Graph S.sig N)
    {sel : P → Option S.sig.Ground} (hI : ChoiceOk (fun p => partsG d.sys (a p)) sel) {p : P}
    {gs : List S.sig.Ground} (hp : partsG d.sys (a p) = some gs) :
    ∀ u, ((mng τ d (pickG a sel p)).f o u).isSome = true →
      ∃ g ∈ gs, ((Mean.ground (B := S.sig) g).f o u).isSome = true := by
  intro u hu
  unfold pickG at hu
  cases hs : sel p with
  | some g =>
    rw [hs] at hu
    obtain ⟨gs', h', hg⟩ := hI p g hs
    rw [show partsG d.sys (a p) = some gs' from h', Option.some.injEq] at hp
    subst hp
    exact ⟨g, hg, hu⟩
  | none =>
    rw [hs] at hu
    obtain ⟨g₀, h0, hsplit, _⟩ := partsG_spec hp
    rw [primOfG_f d h0] at hu
    exact laws.split g₀ gs hsplit u hu

/-- **The pair test of a choice is sound**, one layer down, where the pair test of the node is:
    a position that the choice names reads its part, and each datum of the part that
    `primBelowG` admits is a datum of the right term. -/
theorem kidS_pair (laws : SLaws S o) {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) {P : Type}
    (a : P → Graph S.sig NL) {kid : P → Graph S.sig NR → Bool} (sel : P → Option S.sig.Ground)
    (n j : Nat)
    (hk : ∀ p u, kid p u = true → ∀ w, ((trunc j (mng τ dL (a p))).f o w).isSome = true →
      ((trunc j (mng τ dR u)).f o w).isSome = true) :
    ∀ p u, kidS dR.sys n kid sel p u = true → ∀ w,
      ((trunc j (mng τ dL (pickG a sel p))).f o w).isSome = true →
      ((trunc j (mng τ dR u)).f o w).isSome = true := by
  intro p u h w hw
  unfold kidS at h
  unfold pickG at hw
  cases hs : sel p with
  | none =>
    rw [hs] at h hw
    exact hk p u h w hw
  | some g =>
    rw [hs] at h hw
    simp only [Calculus.Alg.Scoped.trunc] at hw ⊢
    split at hw
    · next hd =>
      rw [if_pos hd]
      exact primBelowG_acc laws dR hw n u h
    · exact nomatch hw

/-- **A split row picks the choice of the datum**: where the left node accepts the datum, and each
    position of the list keeps the datum for one of its parts, one choice that the row reads
    accepts the datum. -/
theorem split_pick (laws : SLaws S o) {N : Nat} (d : GSys τ N) {op : TOp S.sig}
    [DecidableEq op.Pos] (a : op.Pos → Graph S.sig N) {ps : List op.Pos}
    {k : (op.Pos → Option S.sig.Ground) → Bool} (Q : op.Pos → Prop) (hQ : ∀ p ∈ ps, Q p)
    (hstep : ∀ (c : op.Pos → Mean.C S.sig) p gs, Q p → gs ≠ [] →
      (∀ u, ((c p).f o u).isSome = true →
        ∃ g ∈ gs, ((Mean.ground (B := S.sig) g).f o u).isSome = true) →
      ((TOp.run τ op c).f o v).isSome = true →
      ∃ g ∈ gs, ((TOp.run τ op fun q =>
        if q = p then Mean.ground (B := S.sig) g else c q).f o v).isSome = true)
    (h : splitRowN (fun p => partsG d.sys (a p)) ps k = true)
    (hv : ((mng τ d (.node op a)).f o v).isSome = true) :
    ∃ sel, k sel = true ∧ ((mng τ d (.node op (pickG a sel))).f o v).isSome = true := by
  refine splitRowN_sound Q hQ (fun sel => ((mng τ d (.node op (pickG a sel))).f o v).isSome = true)
    (fun sel p gs hq hp hA hI => ?_) h hv
  obtain ⟨_, _, _, hne⟩ := partsG_spec hp
  obtain ⟨g, hg, hv'⟩ := hstep (fun q => mng τ d (pickG a sel q)) p gs hq hne
    (pick_cov laws d a hI hp) hA
  refine ⟨g, hg, ?_⟩
  show ((TOp.run τ op fun q =>
    mng τ d (pickG a (fun q' => if q' = p then some g else sel q') q)).f o v).isSome = true
  rw [pick_upd d a sel p g]
  exact hv'

variable {NL NR : Nat} {cL : Closed S.sig NL} {cR : Closed S.sig NR}

/-- **A left node whose row is a family that `rightS` reads**: each term that its rows admit
    accepts the datum, where each row that holds gives a family whose terms accept the datum. The
    proof is a strong induction on the bound of the unguarded entries of the right term. -/
theorem rows_atE {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph o) R) {x : Graph S.sig NL} (hx : ∀ i, x ≠ .leaf i)
    (hrow : ∀ Rr Rc, SubR Rc R → ∀ y, rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = true →
      ∃ fam : Graph S.sig NR → Bool,
        (∀ y', fam y' = true → ((mng τ (Closed.toG τ cR) y').f o v).isSome = true) ∧
        rightS cR.graph (Rr x) fam y = true) :
    ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y, rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
  suffices H : ∀ n Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
      (∀ k : Fin NR, y.ulv (TSig S.sig) k = true → k.val < n) →
      rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true from
    fun Rr Rc hr hc y h => H NR Rr Rc hr hc y (fun k _ => k.isLt) h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Rr Rc hr hc y hn h
  obtain ⟨fam, hfam, h⟩ := hrow Rr Rc hc y h
  refine rightS_acc (Closed.toG τ cR) n hfam (fun j hj hres => ?_) y hn h
  rw [mng_leaf]
  rcases hR x (cR.graph j) (hr _ _ hres) with ⟨Rr', Rc', h1, h3, h4⟩ | ⟨i, _, hxi, _⟩
  · exact ih j.val hj Rr' Rc' h1 h3 (cR.graph j) (fun k hk => (SSys.order cR).1 j k hk) h4
  · exact absurd hxi (hx i)

/-- **A left node that reads the right operand through `rightS`**: each term that its rows admit
    accepts the datum, where each term of the family accepts it. -/
theorem rows_at {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph o) R) {x : Graph S.sig NL} (hx : ∀ i, x ≠ .leaf i)
    {fam : (Graph S.sig NL → Graph S.sig NR → Bool) → Graph S.sig NR → Bool}
    (hfam : ∀ Rc, SubR Rc R → ∀ y, fam Rc y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true)
    (heq : ∀ Rr Rc y,
      rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = rightS cR.graph (Rr x) (fam Rc) y) :
    ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y, rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
  rows_atE hR hx fun Rr Rc hc y h => ⟨fam Rc, hfam Rc hc, (heq Rr Rc y).symm.trans h⟩

/-- **The relation from the rows**, at one input: each term that the relation pairs with the left
    term accepts the datum. -/
theorem rformS {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph o) R) {x : Graph S.sig NL}
    (hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
      rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true)
    (hleaf : ∀ i j, x = .leaf i → R (cL.graph i) (cR.graph j) →
      ((mng τ (Closed.toG τ cR) (cR.graph j)).f o v).isSome = true) :
    ∀ y, R x y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
  intro y hy
  rcases hR x y hy with ⟨Rr, Rc, h1, h3, h4⟩ | ⟨i, j, rfl, rfl, h⟩
  · exact hrows Rr Rc h1 h3 _ h4
  · rw [mng_leaf]; exact hleaf i j rfl h

/-- **A left node whose row gives a family that `rightS` reads**: each term that its rows or the
    relation admit accepts the datum. -/
theorem node_atE {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph o) R) {op : TOp S.sig} {a : op.Pos → Graph S.sig NL}
    (hrow : ∀ Rr Rc, SubR Rc R → ∀ y,
      rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.node op a) y = true →
      ∃ fam : Graph S.sig NR → Bool,
        (∀ y', fam y' = true → ((mng τ (Closed.toG τ cR) y').f o v).isSome = true) ∧
        rightS cR.graph (Rr (.node op a)) fam y = true) :
    (∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
      rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.node op a) y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true) ∧
    ∀ y, R (.node op a) y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
  have hrows := rows_atE hR (fun _ h => by cases h) hrow
  ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩

/-- **A left node that reads the right operand through a family**: each term that its rows or the relation admit accepts the
    datum, where each term of the family accepts it. -/
theorem node_at {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph o) R) {op : TOp S.sig} {a : op.Pos → Graph S.sig NL}
    {fam : (Graph S.sig NL → Graph S.sig NR → Bool) → Graph S.sig NR → Bool}
    (hfam : ∀ Rc, SubR Rc R → ∀ y, fam Rc y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true)
    (heq : ∀ Rr Rc y, rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.node op a) y =
      rightS cR.graph (Rr (.node op a)) (fam Rc) y) :
    (∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
      rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.node op a) y = true →
      ((mng τ (Closed.toG τ cR) y).f o v).isSome = true) ∧
    ∀ y, R (.node op a) y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
  have hrows := rows_at hR (fun _ h => by cases h) hfam heq
  ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩

/-- **Soundness of `below` by rule induction on the left derivation**, over a relation post-fixed
    up to unfolding: where the left term accepts the datum, each term that the relation pairs with
    the left term accepts the datum too. -/
theorem post_soundS (laws : SLaws S o) {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph o) R) :
    ∀ {x o' v r}, Eval (Closed.toG τ cL) x o' v r → o' = o → ∀ w, r = some w →
      (∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true) ∧
      ∀ y, R x y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
  intro x o' v r h
  induction h with
  | @leaf i o' v r _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w hw
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.leaf i) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
      fun _ _ hr _ y h => IH.2 y (hr _ _ h)
    exact ⟨hrows, rformS hR hrows fun i' j hxi h => by cases hxi; exact IH.2 _ h⟩
  | @prim g a o' v =>
    intro ho w hw; subst o'
    have hg : ((Mean.ground (B := S.sig) g).f o v).isSome = true := by rw [hw]; rfl
    refine node_atE hR fun Rr Rc _ y h => ?_
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨_, famPrimS_acc laws _ hg, h⟩
    · simp only [splitRowS] at h
      split at h
      · next gs hs =>
        obtain ⟨g', hg', hv⟩ := laws.split g gs hs v hg
        exact ⟨_, famPrimS_acc laws _ hv, List.all_eq_true.mp h g' hg'⟩
      · exact nomatch h
  | @opaq a o' v =>
    intro ho w hw; subst o'
    exact node_at hR (fam := fun _ => famTop) (fun _ _ => famTop_acc _) fun _ _ _ => rfl
  | never => exact fun _ w hw => nomatch hw
  | @refine p pA a o' v r _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w (bind_some_eq hw)
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.node (.refine p pA) a) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true :=
      fun Rr Rc hr hc y h => IH.1 Rr Rc hr hc y h
    exact ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩
  | unionNil => exact fun _ w hw => nomatch hw
  | @unionHead m o' v w' a _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w hw
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.node (.union (m + 1)) a) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
      intro Rr Rc hr hc y h
      simp only [rowT, rowSpecS, List.all_eq_true, List.mem_finRange, true_implies] at h
      exact IH.1 Rr Rc hr hc y (h 0)
    exact ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩
  | @unionTail m o' v r a _ _ _ ih =>
    intro ho w hw; subst o'
    have IH := ih rfl w hw
    have hrows : ∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph o) Rr Rc (.node (.union (m + 1)) a) y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
      intro Rr Rc hr hc y h
      simp only [rowT, rowSpecS, List.all_eq_true, List.mem_finRange, true_implies] at h
      exact IH.1 Rr Rc hr hc y (by
        simp only [rowT, rowSpecS, List.all_eq_true, List.mem_finRange, true_implies]
        exact fun p => h p.succ)
    exact ⟨hrows, rformS hR hrows fun _ _ h => nomatch h⟩
  | @down op a o' v hk C hC ih =>
    intro ho w hw; subst o'
    have hx := (mng_of_eval _ (Eval.down hk C hC)).trans hw
    obtain ⟨j, hj⟩ : ∃ j, Mean.d (B := S.sig) v = j + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Mean.d_pos (B := S.sig) v)).symm⟩
    have hchild : ∀ p t, R (a p) t → ∀ u,
        ((trunc j (mng τ (Closed.toG τ cL) (a p))).f o u).isSome = true →
        ((trunc j (mng τ (Closed.toG τ cR) t)).f o u).isSome = true := by
      intro p t hpt u hu
      simp only [Calculus.Alg.Scoped.trunc] at hu ⊢
      split at hu
      · next hd =>
        rw [if_pos hd]
        obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hu
        rw [mng_of_eval _ (hC p o u (by omega))] at hw'
        exact (ih p o u (by omega) rfl w' hw').2 t hpt
      · exact nomatch hu
    cases op with
    | set =>
      refine node_at hR (fam := fun Rc => famSetS cL.graph cR.graph (a ()) (Rc (a ())))
        (fun Rc hc y h => ?_)
        fun _ _ _ => rfl
      cases y with
      | leaf _ => exact nomatch h
      | node op' b =>
        cases op' with
        | opaq => rw [mng_of_eval _ Eval.opaq]; rfl
        | set =>
          simp only [famSetS, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | h
          swap
          · have hr := run_f_congr (τ := τ) (op := .set)
              (a := fun p => mng τ (Closed.toG τ cL) (a p))
              (b := fun q => mng τ (Closed.toG τ cR) (b q))
              fun _ => sameG_f laws (Closed.toG τ cL) (Closed.toG τ cR) _ _ _ h
            exact Option.isSome_iff_exists.mpr ⟨w, (congrFun (congrFun hr o) v).symm.trans hx⟩
          have top := laws.top
          have hsub : Sub (trunc j (mng τ (Closed.toG τ cR) (b ()))) (Syn.top (S := S)) :=
            sub_trunc fun o' x y _ hxy => sub_of_belowTop (Closed.toG τ cR) h.1 o' x y hxy
          exact PW.down (Φ := fun x y => x.isSome = true → y.isSome = true)
            (op := .set) (op' := .set) rfl rfl
            (set_below (τ := τ) hsub (hchild () (b ()) (hc _ _ h.2)))
            v (by omega) (Option.isSome_iff_exists.mpr ⟨w, hx⟩)
        | prim _ | never | list _ _ _ | obj _ _ _ | refine _ _ | held _ _ _ | legacy _ | union _ =>
          exact nomatch h
    | list n s m =>
      have hlist : ∀ (a' : (TOp.list n s m).Pos → Graph S.sig NL)
          (kid' : (TOp.list n s m).Pos → Graph S.sig NR → Bool),
          (∀ p u, kid' p u = true → ∀ w,
            ((trunc j (mng τ (Closed.toG τ cL) (a' p))).f o w).isSome = true →
            ((trunc j (mng τ (Closed.toG τ cR) u)).f o w).isSome = true) →
          ((mng τ (Closed.toG τ cL) (.node (.list n s m) a')).f o v).isSome = true →
          ∀ y, famListS kid' y = true → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
        intro a' kid' hp hv y h
        cases y with
        | leaf _ => exact nomatch h
        | node op' b =>
          cases op' with
          | opaq => rw [mng_of_eval _ Eval.opaq]; rfl
          | list n' s' m' =>
            refine PW.down (Φ := fun x y => x.isSome = true → y.isSome = true)
              (op := .list n s m) (op' := .list n' s' m')
              (a := fun p => mng τ (Closed.toG τ cL) (a' p))
              (b := fun q => mng τ (Closed.toG τ cR) (b q)) (j := j) rfl rfl
              (list_below (τ := τ) fun k r₁ h₁ => ?_) v (by omega) hv
            rw [rowOfG_listPartsX] at h₁
            obtain ⟨t₁, hT₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
            obtain ⟨t₂, hT₂, hF⟩ := listLeG_sound (Ag := fun p t => kid' p t = true)
              (fun _ _ ht => ht) h hT₁
            refine ⟨t₂.map fun t => trunc j (mng τ (Closed.toG τ cR) t),
              (rowOfG_listParts (fun t => trunc j (mng τ (Closed.toG τ cR) t)) b k).trans
                (by rw [hT₂]; rfl), ?_⟩
            exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
              (hF.imp fun p t hpt => hp p t hpt))
          | prim _ | never | set | obj _ _ _ | refine _ _ | held _ _ _ | legacy _ | union _ =>
            exact nomatch h
      have hv : ((mng τ (Closed.toG τ cL) (.node (.list n s m) a)).f o v).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨w, hx⟩
      refine node_atE hR fun Rr Rc hc y h => ?_
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨_, hlist a _ (fun p u hu => hchild p u (hc _ _ hu)) hv, h⟩
      · obtain ⟨sel, hk, hA⟩ := split_pick laws (Closed.toG τ cL) (op := .list n s m) a
          (fun p => p ∈ tuplePos s)
          (fun _ h => h) (fun c _ _ hq hne hcov hc' => list_step c hq hne hcov hc') h hv
        exact ⟨_, hlist _ _ (kidS_pair laws (Closed.toG τ cL) (Closed.toG τ cR) a sel _ j
          fun p u hu => hchild p u (hc _ _ hu)) hA, hk⟩
    | obj fs md s =>
      have hobj : ∀ (a' : (TOp.obj fs md s).Pos → Graph S.sig NL)
          (kid' : (TOp.obj fs md s).Pos → Graph S.sig NR → Bool),
          (∀ p u, kid' p u = true → ∀ w,
            ((trunc j (mng τ (Closed.toG τ cL) (a' p))).f o w).isSome = true →
            ((trunc j (mng τ (Closed.toG τ cR) u)).f o w).isSome = true) →
          ((mng τ (Closed.toG τ cL) (.node (.obj fs md s) a')).f o v).isSome = true →
          ∀ y, famObjS o a' kid' y = true → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
        intro a' kid' hp hv y h
        cases y with
        | leaf _ => exact nomatch h
        | node op' b =>
          cases op' with
          | opaq => rw [mng_of_eval _ Eval.opaq]; rfl
          | obj fs' md' s' =>
            exact PW.down (Φ := fun x y => x.isSome = true → y.isSome = true)
              (op := .obj fs md s) (op' := .obj fs' md' s') rfl rfl
              (obj_below (τ := τ) (fun t => trunc j (mng τ (Closed.toG τ cL) t))
                (fun t => trunc j (mng τ (Closed.toG τ cR) t)) a' b h hp
                (trunc_never _ j) (trunc_never _ j))
              v (by omega) hv
          | prim _ | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy _ | union _ =>
            exact nomatch h
      have hv : ((mng τ (Closed.toG τ cL) (.node (.obj fs md s) a)).f o v).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨w, hx⟩
      refine node_atE hR fun Rr Rc hc y h => ?_
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨_, hobj a _ (fun p u hu => hchild p u (hc _ _ hu)) hv, h⟩
      · obtain ⟨sel, hk, hA⟩ := split_pick laws (Closed.toG τ cL) (op := .obj fs md s) a
          (fun p => ∃ x, p = .inl x) (fun p hp => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
            exact ⟨x, rfl⟩)
          (fun c _ _ ⟨x, hq⟩ hne hcov hc' => obj_step c x hq hne (hq ▸ hcov) hc') h hv
        exact ⟨_, hobj _ _ (kidS_pair laws (Closed.toG τ cL) (Closed.toG τ cR) a sel _ j
          fun p u hu => hchild p u (hc _ _ hu)) hA, hk⟩
    | _ => exact nomatch hk
  | @wall op a o' v hk hC ih =>
    intro ho w hw; subst o'
    have hx := (mng_of_eval _ (Eval.wall hk hC)).trans hw
    cases op with
    | held s k₀ ks =>
      refine node_at hR (fam := fun Rc => famHeldS cL.graph cR.graph o a fun p => Rc (a p))
        (fun Rc hc y h => ?_)
        fun _ _ _ => rfl
      cases y with
      | leaf _ => exact nomatch h
      | node op' b =>
        cases op' with
        | opaq => rw [mng_of_eval _ Eval.opaq]; rfl
        | held s' k₀' ks' =>
          simp only [famHeldS, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq] at h
          rcases h with h | ⟨⟨⟨⟨⟨hs, he⟩, hn₁⟩, hn₂⟩, hk₁⟩, hk₂⟩
          · exact Option.isSome_iff_exists.mpr ⟨w, (congrFun (congrFun
              (sameG_f laws (Closed.toG τ cL) (Closed.toG τ cR) _ _ _ h) o) v).symm.trans hx⟩
          · cases he
            have hin : ∀ p, noLeafB (a p) = true → Rc (a p) (b p) = true → ∀ u,
                ((mng τ (Closed.toG τ cL) (a p)).f o u).isSome = true →
                ((mng τ (Closed.toG τ cR) (b p)).f o u).isSome = true := by
              intro p hn hr u hu
              obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hu
              exact (ih p (noLeaf_of_noLeafB hn) o u rfl w' hw').2 (b p) (hc _ _ hr)
            exact held1_below (c := mng τ (Closed.toG τ cL) (a true))
              (c' := mng τ (Closed.toG τ cR) (b true)) (P := mng τ (Closed.toG τ cL) (a false))
              (P' := mng τ (Closed.toG τ cR) (b false)) (w := (τ s).word (k₀ :: ks)) hs
              (hin true hn₁ hk₁) (hin false hn₂ hk₂) v (Option.isSome_iff_exists.mpr ⟨w, hx⟩)
        | prim _ | never | set | list _ _ _ | obj _ _ _ | refine _ _ | legacy _ | union _ =>
          exact nomatch h
    | legacy r =>
      refine node_at hR (fam := fun _ => famSameS cL.graph cR.graph (.node (.legacy r) a))
        (fun _ _ y h => ?_) fun _ _ _ => rfl
      simp only [famSameS, Bool.or_eq_true] at h
      rcases h with h | h
      · exact famTop_acc _ y h
      · exact Option.isSome_iff_exists.mpr ⟨w, (congrFun (congrFun
          (sameG_f laws (Closed.toG τ cL) (Closed.toG τ cR) _ _ _ h) o) v).symm.trans hx⟩
    | _ => exact nomatch hk

end Sound

/-- **Soundness of containment at one orientation**: where `belowAt o` answers `true`, each datum
    that the left meaning accepts at `o`, the right meaning accepts too. -/
theorem belowAt_sound {S : Syn} [Sem S] [LeafLe S.sig]
    {τ : (s : Bool) → TableAt S.sig s} {o : Orient} (laws : SLaws S o) {NL NR : Nat}
    {dL : Closed S.sig NL} {dR : Closed S.sig NR} {rL : Fin NL} {rR : Fin NR}
    (h : belowAt o dL rL dR rR = true) (v : Mean.V (B := S.sig)) :
    ((Closed.meaning τ dL rL).f o v).isSome = true →
      ((Closed.meaning τ dR rR).f o v).isSome = true := by
  intro hl
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hl
  exact (post_soundS (cL := dL) (cR := dR) laws (vis_postW (rowSpecS dL.graph dR.graph o))
    (eval_of_mng (Closed.toG τ dL) (.leaf rL) o v) rfl w hw).2 _
    (vis_root dL.graph dR.graph _ h)

/-- **Soundness of containment**: where `below` answers `true`, each datum that the left meaning
    accepts at an orientation, the right meaning accepts too. -/
theorem below_sound {S : Syn} [Sem S] [LeafLe S.sig]
    {τ : (s : Bool) → TableAt S.sig s} {o : Orient} (laws : SLaws S o) {NL NR : Nat}
    {dL : Closed S.sig NL} {dR : Closed S.sig NR} {rL : Fin NL} {rR : Fin NR}
    (h : below dL rL dR rR = true) (v : Mean.V (B := S.sig)) :
    ((Closed.meaning τ dL rL).f o v).isSome = true →
      ((Closed.meaning τ dR rR).f o v).isSome = true := by
  simp only [below, Bool.and_eq_true] at h
  exact belowAt_sound (τ := τ) laws
    (Orient.both (P := fun o => belowAt o dL rL dR rR = true) h.1 h.2 o) v

end Calculus.Alg.Scoped
