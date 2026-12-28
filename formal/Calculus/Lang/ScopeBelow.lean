import Calculus.Lang.ScopeCompat

/-!
# Containment over the graph of a closed codec

`Scoped.belowAt` decides the containment of two closed codecs: at the orientation, each datum that
the left meaning accepts, the right meaning accepts too. This is extraction (`extractF`) read on
two closed codecs. The decision reads the flat graph of each closed codec, with one row per
operation of the left operand (`rowSpecS`). The bottom is below each term. A union is below a term
where each option is, and a refinement is below a term where its inner term is. Any other left
term reads the right operand through `rightS`: a union on the right accepts what one option
accepts, and an `opaq` on the right accepts each datum. An object is below a right term by the
product rule only. The absence of a name depends on the orientation, so the row reads the orientation. The walk is the walk of `Scoped.disjoint`. A fuel bounds the walk, and an empty
fuel answers `false`.

A set is below a set where the left element is below the right element, and the right element
reaches no adapter (`famSetS`). The lift of a set is not monotone in its element at DynamoDB:
an element codec outside the top can send two elements of one set to two kinds of set. A set is
monotone where the right element keeps the member (`set_below`). A restriction of the top keeps the
member, so the row reads `belowTop`. A list is
below a list where the right shape writes each length that the left shape writes, and each pair of
positions at a common length is below (`listLeG`).

A term is below the same term in the other scope (`sameG`): a leaf unfolds to its entry, and two
nodes have one operation and the same term at each position. A set reads `sameG` on its element,
and a `held` and a `legacy` read `sameG` on the node. A `held` is also below a `held` of the same
side and adapter at an orientation whose caller side is the side of the `held`, where the inner
and the outer are each below (`famHeldS`). A primitive that the signature splits is below a term
where each part is (`LeafLe.split`).

An object is below a right term by the product rule (`decompObjS`). The options of the right
term that are objects, and whose names outside the left object and whose block hold the left
object, are the options of the rule. For each map from the options to the declared names, one name
holds its left slot below the union of the slots of the options that the map sends to the name, at
presence and at absence. The rule tests a position through the pair test against the slots of its
options: the one entry that the slots share, or else a new union of right terms (`joinR`). The rule
reads no new left term, and the rule reaches each depth. A cycle through the rule closes at the
shared entry, because the table of the walk holds pairs of entries. The rule unfolds
the options of the new union (`optsR`), because `rightS` reaches an entry through the restart, and
the restart reads the left node and not the map. The options of a `legacy` are the `legacy` and the
options of its current term, because the older reader accepts what its current term accepts. A tuple reads the same rule over the indices of
its row (`decompListS`). The rule searches the maps one option at a time (`searchP`), and a
position that passes its test at the options of a branch ends the branch. The search has no bound
on the number of maps, because a bound refuses a discriminated union that the host splits. The
proof follows the datum: at each position whose pair test passes, the slot of one option answers at
the entry, so one option has a slot that answers at each entry (`decomp_sound`). A field that holds
a primitive that the signature splits needs no rule of its own: the pair test of the field reads the
union of the slots, and the row of the primitive splits the primitive there. The open block and a
spread read many names or elements, so they do not split.

`Scoped.belowAt_sound` states the soundness against `Closed.meaning`. The pairs that the walk visits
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
    order puts each below the other. A refinement, a list and an object have no test, because the
    signature decides no equality of a predicate. -/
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
  | .legacy, f, .node (.legacy) b => f true (b true) && f false (b false)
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

instance instDecEqObjPos {fs : Finset String} {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2} :
    DecidableEq (TOp.obj fs md s).Pos :=
  inferInstanceAs (DecidableEq ({x // x ∈ fs} ⊕ Fin s))

instance instDecEqListPos {n m : Nat} {s : Fin 2} : DecidableEq (TOp.list n s m (B := B)).Pos :=
  inferInstanceAs (DecidableEq (Fin n ⊕ Fin s ⊕ Fin m))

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
  | .node (.legacy) a => fam (.node (.legacy) a) || rightS (fun _ => false) fam (a false)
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

/-- The current and the stored term of a right `legacy`. -/
def legacyKids : Graph B NR → Option (Graph B NR × Graph B NR)
  | .node (.legacy) b => some (b false, b true)
  | _ => none

/-- **The family of a left `legacy`**: a right term below which the current term and the stored
    term of the `legacy` are; or, at the host, a right `legacy` whose current term
    and stored term are above the two terms of the left `legacy`. A `legacy` writes as its current
    term, and it reads where the current term reads or where the stored term reads. The fit of the
    host is the order of the meet, which reads the pairs of the stored term, so each rule asks for
    the stored term too. Each term holds no leaf, because each term is behind a wall. -/
def famLegacyS (o : Orient) (a : (TOp.legacy (B := B)).Pos → Graph B NL)
    (kid : (TOp.legacy (B := B)).Pos → Graph B NR → Bool) (y : Graph B NR) : Bool :=
  (noLeafB (a false) && noLeafB (a true) && kid false y && kid true y) ||
    (!o.c && noLeafB (a false) && noLeafB (a true) &&
      (legacyKids y).any fun t => kid false t.1 && kid true t.2)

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

/-! ### The product rule -/

def optsR : Nat → Graph B NR → List (Graph B NR)
  | 0, _ => []
  | n + 1, .leaf j => optsR n (sR j)
  | n + 1, .node (.union m) b => (List.finRange m).flatMap fun p => optsR n (b p)
  | n + 1, .node (.legacy) b => .node (.legacy) b :: optsR n (b false)
  | _ + 1, y => [y]

def unionOf (l : List (Graph B NR)) : Graph B NR := .node (.union l.length) fun p => l.get p

/-- **The search of the product rule**: the options of the list go to the positions one at a
    time, and `asg` holds the options at each position. A position that passes its test at its
    options ends the branch. Each map that extends the branch holds more options at the position,
    so the cut keeps the answer of the enumeration of the maps where the test grows with its
    options. -/
def searchP {κ ρ : Type} [DecidableEq κ] (K : List κ) (test : κ → List ρ → Bool) :
    (κ → List ρ) → List ρ → Bool
  | asg, [] => K.any fun k => test k (asg k)
  | asg, j :: J => K.any (fun k => test k (asg k)) ||
      K.all fun k => searchP K test (fun k' => if k' = k then j :: asg k' else asg k') J

/-- **The product rule**: for each map from the options to the positions, one position passes its
    test at the options that the map sends to the position. -/
def decomp {κ ρ : Type} [DecidableEq κ] (K : List κ) (J : List ρ) (test : κ → List ρ → Bool) : Bool :=
  !J.isEmpty && searchP K test (fun _ => []) J

/-- The slot of a right object at a name. -/
def slotR : Graph B NR → String → Option (SlotMode B × Graph B NR)
  | .node (.obj _ md' _) b, n => some (slotAtG (md := md') b n)
  | _, _ => none

/-- **The right term of the slots of a position**: the entry where each slot is that one entry, and
    the union of the options of the slots otherwise. A cycle through the position then closes at a
    pair of entries, because the table of the walk holds pairs of entries only. -/
def joinR (l : List (Graph B NR)) : Graph B NR :=
  match l.head? with
  | some (.leaf j) =>
    if l.all (fun t => match t with | .leaf j' => decide (j' = j) | _ => false) then .leaf j
    else unionOf (l.flatMap (optsR sR (fuel NL NR)))
  | _ => unionOf (l.flatMap (optsR sR (fuel NL NR)))

/-- **The product row of a left object**: the options of the right term that are objects, whose
    names outside the left object and whose block hold the left object, and the product rule over
    the declared names of the left object. -/
def decompObjS (o : Orient) {fs : Finset String} {md : {x // x ∈ fs} → SlotMode B} {s : Fin 2}
    (a : (TOp.obj fs md s).Pos → Graph B NL)
    (kid : (TOp.obj fs md s).Pos → Graph B NR → Bool) (y : Graph B NR) : Bool :=
  decomp (keyPos fs) ((optsR sR (fuel NL NR) y).filter fun
    | .node (.obj fs' md' s') b =>
        (keyPos fs').all (fun x => decide (x.1 ∉ fs) && absentLeG o (slotAtG (md := md) a x.1).1 (md' x) &&
          slotK kid x.1 (b (.inl x)) || decide (x.1 ∈ fs)) &&
        blockX (md := md) s kid (blockG (md := md') s' b)
    | _ => false) fun k js =>
    kid (.inl k) (joinR (NL := NL) sR ((js.filterMap fun j => slotR j k.1).map Prod.snd)) &&
      (!absentOkG o (md k) || (js.filterMap fun j => slotR j k.1).any fun x => absentOkG o x.1)

/-- The position of a tuple at an index of its row. -/
def posI {n m : Nat} (i : Fin (n + m)) : (TOp.list n ⟨0, by decide⟩ m (B := B)).Pos :=
  if h : i.val < n then .inl ⟨i.val, h⟩ else .inr (.inr ⟨i.val - n, by omega⟩)

/-- The row of a tuple: its prefix, then its suffix. -/
def rowL {X : Type} {n m : Nat} {s : Fin 2} (g : (TOp.list n s m (B := B)).Pos → X) : List X :=
  (List.ofFn fun p => g (.inl p)) ++ List.ofFn fun p => g (.inr (.inr p))

/-- The row of a right tuple of the length `len`. -/
def tupleRow (len : Nat) : Graph B NR → Option (List (Graph B NR))
  | .node (.list _ s' _) b => if s'.val = 0 ∧ (rowL (B := B) b).length = len then some (rowL (B := B) b) else none
  | _ => none

/-- **The product row of a left tuple**: the options of the right term that are tuples of the same
    length, and the product rule over the indices of the row. A list with a spread reads many
    lengths, so the row does not apply. -/
def decompListS : {n m : Nat} → {s : Fin 2} → ((TOp.list n s m (B := B)).Pos → Graph B NR → Bool) →
    Graph B NR → Bool
  | n, m, ⟨0, _⟩, kid, y =>
    decomp (List.finRange (n + m)) ((optsR sR (fuel NL NR) y).filterMap (tupleRow (n + m)))
      fun i js => kid (posI i) (joinR (NL := NL) sR (js.filterMap fun r => r[i.val]?))
  | _, _, ⟨1, _⟩, _, _ => false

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
    | .obj fs md s, a, _, kid => rightS sR (rs (.node (.obj fs md s) a)) famTop y ||
        decompObjS sR o a kid y
    | .set, a, _, kid => rightS sR (rs (.node .set a)) (famSetS sL sR (a ()) (kid ())) y
    | .list n s m, a, _, kid => rightS sR (rs (.node (.list n s m) a)) (famListS kid) y ||
        decompListS (NL := NL) sR kid y
    | .held s k₀ ks, a, _, kid =>
      rightS sR (rs (.node (.held s k₀ ks) a)) (famHeldS sL sR o a kid) y
    | .legacy, a, _, kid =>
      rightS sR (rs (.node (.legacy) a)) (famLegacyS o a kid) y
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
  /-- The laws of the top. -/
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

/-- **A `legacy` accepts where one of its terms accepts**: it writes as its current term, and it
    reads where the current term reads or where the stored term reads. -/
theorem legacy_acc_split (a : Bool → Mean.C S.sig) (v : Mean.V (B := S.sig))
    (h : ((TOp.run τ (.legacy) a).f o v).isSome = true) :
    ((a false).f o v).isSome = true ∨ (o.c = true ∧ ((a true).f o v).isSome = true) := by
  obtain ⟨⟨c, s⟩, hcs⟩ := o
  cases c <;> cases s
  · exact absurd rfl hcs
  · exact Or.inl h
  · have h' : ((TOp.run τ (.legacy) a).f Orient.dual v).isSome = true := h
    simp only [TOp.run, Codec.extendRead, Codec.ofEP] at h'
    cases hp : (a false).p v with
    | some _ => exact Or.inl (by show ((a false).p v).isSome = true; rw [hp]; rfl)
    | none =>
      refine Or.inr ⟨rfl, ?_⟩
      show ((a true).p v).isSome = true
      rw [hp] at h'
      cases hq : (a true).p v with
      | none => simp [hq] at h'
      | some _ => rfl
  · exact absurd rfl hcs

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
    | legacy =>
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
  | .node (.refine _ _) _, h | .node (.held _ _ _) _, h | .node (.legacy) _, h
  | .node (.obj _ _ _) _, h | .node (.union _) _, h => nomatch h

/-- **A right `legacy` accepts what its current term accepts**, at each orientation. -/
theorem legacyKids_acc {N : Nat} (d : GSys τ N) :
    ∀ (y : Graph S.sig N) (t : Graph S.sig N × Graph S.sig N), legacyKids y = some t →
      ∀ u, ((mng τ d t.1).f o u).isSome = true → ((mng τ d y).f o u).isSome = true := by
  intro y t h u hu
  cases y with
  | leaf _ => exact nomatch h
  | node op b =>
    cases op with
    | legacy =>
      simp only [legacyKids, Option.some.injEq] at h
      subst h
      exact extendRead_acc _ _ o u hu
    | prim _ | opaq | never | set | list _ _ _ | refine _ _ | held _ _ _ | obj _ _ _ | union _ =>
      exact nomatch h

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

/-- **A set below another**: where the right element keeps the member of each datum that the right
    element moves, and accepts each datum that the left element accepts, the right set accepts each
    set that the left set accepts. -/
theorem set_below {c c' : Mean.C S.sig} (hs : ∀ u v, c'.f o u = some v → Mean.mem v = Mean.mem u)
    (h : ∀ w, (c.f o w).isSome = true → (c'.f o w).isSome = true) :
    ∀ v, ((TOp.run τ .set fun _ => c).f o v).isSome = true →
      ((TOp.run τ .set fun _ => c').f o v).isSome = true := by
  simp only [TOp.run]
  split
  · next L _ =>
    exact fun v => (setShape_holds L).acc (setShape_holds L) (n := Mean.d (B := S.sig) v) (a := fun _ => c)
      (b := fun _ => c') (fun _ h => h) (fun _ w h => ⟨w, h⟩) (fun _ p hp => ⟨p, hp, fun w _ => h w⟩)
      (fun _ => hs) (Nat.le_succ _)
  · exact fun _ hv => nomatch hv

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
  have key : ∀ l r, listRow (B := S.sig) n s m l = some r → ∃ r', listRow (B := S.sig) n' s' m' l = some r' ∧
      List.Forall₂ (fun c c' : Mean.C S.sig => ∀ w, (c.f o w).isSome = true → (c'.f o w).isSome = true)
        (r.map a) (r'.map b) := fun l r hr => by
    obtain ⟨r₂, h2, hF⟩ := h l (r.map a) ((rowOfG_listPartsX a l).trans (congrArg _ hr))
    rw [rowOfG_listPartsX] at h2
    obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h2
    exact ⟨r', h', hF⟩
  simp only [TOp.run]
  split
  · next L _ =>
    refine fun v => (listShape_holds (L := L)).acc listShape_holds (n := Mean.d (B := S.sig) v)
      (fun _ ⟨xs, r, hv, hr⟩ => let ⟨r', h', _⟩ := key _ _ hr; ⟨xs, r', hv, h'⟩) (fun _ w h => ⟨w, h⟩)
      (fun k p hp => ?_) (fun _ _ _ _ => rfl) (Nat.le_succ _)
    obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨r', h', hF⟩ := key _ _ hr
    obtain ⟨hl, hi⟩ := (forall₂_idx _ _).1 hF
    simp only [List.length_map] at hl
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hp
    have hq := List.getElem?_eq_getElem (l := r') (i := k.2) (hl ▸ hlt)
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨r', h', hq⟩, fun w _ =>
      hi k.2 _ _ (by rw [List.getElem?_map, hp]; rfl) (by rw [List.getElem?_map, hq]; rfl) w⟩
  · exact fun _ hv => nomatch hv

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

/-! ### The product rule -/

omit [Sem S] in
/-- A conjunction over a list that fails names a member where it fails. The lemma of the library
    reaches `Classical.choice`, and this proof reads only the recursion of `List.all`. -/
theorem all_eq_false_mem {α : Type} {p : α → Bool} : ∀ {l : List α}, l.all p = false → ∃ x ∈ l, ¬p x = true
  | [], h => nomatch h
  | a :: l, h => by
    cases hp : p a with
    | false => exact ⟨a, List.mem_cons_self, by simp [hp]⟩
    | true =>
      rw [List.all_cons, hp, Bool.true_and] at h
      obtain ⟨x, hx, hn⟩ := all_eq_false_mem h
      exact ⟨x, List.mem_cons_of_mem _ hx, hn⟩

/-- A union accepts a datum only where one option accepts the datum. -/
theorem union_acc_inv {N : Nat} (d : GSys τ N) (w : Mean.V (B := S.sig)) :
    ∀ {m : Nat} (a : Fin m → Graph S.sig N),
      ((mng τ d (.node (TOp.union m) a)).f o w).isSome = true → ∃ p, ((mng τ d (a p)).f o w).isSome = true
  | 0, a, h => by rw [mng_of_eval d (Eval.unionNil (a := a))] at h; exact nomatch h
  | m + 1, a, h => by
    rw [mng_union_succ] at h
    split at h
    · next h0 => exact ⟨0, h0⟩
    · obtain ⟨p, hp⟩ := union_acc_inv d w (fun p : Fin m => a p.succ) h
      exact ⟨p.succ, hp⟩

/-- The union of a list accepts a datum only where one term of the list accepts the datum. -/
theorem unionOf_acc_inv {N : Nat} (d : GSys τ N) (w : Mean.V (B := S.sig)) (l : List (Graph S.sig N))
    (h : ((mng τ d (unionOf l)).f o w).isSome = true) : ∃ t ∈ l, ((mng τ d t).f o w).isSome = true := by
  obtain ⟨p, hp⟩ := union_acc_inv d w _ h
  exact ⟨_, List.get_mem l p, hp⟩

/-- Each option that `optsR` unfolds accepts a datum only where the term accepts the datum. -/
theorem optsR_acc {N : Nat} (d : GSys τ N) (w : Mean.V (B := S.sig)) :
    ∀ (n : Nat) (y t : Graph S.sig N), t ∈ optsR d.sys n y → ((mng τ d t).f o w).isSome = true →
      ((mng τ d y).f o w).isSome = true
  | 0, _, _, h, _ => by simp [optsR] at h
  | n + 1, .leaf j, t, h, ht => by
    simp only [optsR] at h
    rw [mng_leaf]; exact optsR_acc d w n _ t h ht
  | n + 1, .node op b, t, h, ht => by
    cases op with
    | union m =>
      have h' : t ∈ (List.finRange m).flatMap fun p => optsR d.sys n (b p) := h
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h'
      exact union_of_acc d b p (optsR_acc d w n _ t hp ht)
    | legacy =>
      simp only [optsR, List.mem_cons] at h
      rcases h with rfl | hp
      · exact ht
      · exact extendRead_acc _ _ o w (optsR_acc d w n _ t hp ht)
    | _ => simp only [optsR, List.mem_singleton] at h; subst h; exact ht

/-- The right term of the slots of a position accepts a datum only where one slot accepts the
    datum. -/
theorem joinR_acc {NL N : Nat} (d : GSys τ N) (w : Mean.V (B := S.sig)) (l : List (Graph S.sig N))
    (h : ((mng τ d (joinR (NL := NL) d.sys l)).f o w).isSome = true) :
    ∃ t ∈ l, ((mng τ d t).f o w).isSome = true := by
  have hu : ((mng τ d (unionOf (l.flatMap (optsR d.sys (fuel NL N))))).f o w).isSome = true →
      ∃ t ∈ l, ((mng τ d t).f o w).isSome = true := fun hu => by
    obtain ⟨t', ht', hacc⟩ := unionOf_acc_inv d w _ hu
    obtain ⟨t, ht, ht'⟩ := List.mem_flatMap.mp ht'
    exact ⟨t, ht, optsR_acc d w _ _ t' ht' hacc⟩
  unfold joinR at h
  split at h
  · next j hj =>
    split at h
    · cases l with
      | nil => exact nomatch hj
      | cons t l' =>
        simp only [List.head?_cons, Option.some.injEq] at hj
        exact ⟨t, List.mem_cons_self, by rw [hj]; exact h⟩
    · exact hu h
  · exact hu h
/-- **The search of the product rule is sound**: each option that rejects goes to a bad position,
    and no position passes its test at options that are all bad there. -/
theorem searchP_sound {κ ρ : Type} [DecidableEq κ] {K : List κ} {test : κ → List ρ → Bool}
    (J₀ : List ρ) (acc : ρ → Bool) (Bad : ρ → κ → Prop)
    (hbad : ∀ j ∈ J₀, acc j = false → ∃ k ∈ K, Bad j k)
    (htest : ∀ k ∈ K, ∀ js : List ρ, (∀ j ∈ js, j ∈ J₀ ∧ Bad j k) → test k js = true → False) :
    ∀ (J : List ρ) (asg : κ → List ρ), (∀ j ∈ J, j ∈ J₀) → (∀ k, ∀ j ∈ asg k, j ∈ J₀ ∧ Bad j k) →
      searchP K test asg J = true → ∃ j ∈ J, acc j = true
  | [], asg, _, hasg, h => by
    obtain ⟨k, hk, ht⟩ := List.any_eq_true.mp h
    exact (htest k hk _ (hasg k) ht).elim
  | j :: J, asg, hJ, hasg, h => by
    rw [searchP] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨k, hk, ht⟩ := List.any_eq_true.mp h
      exact (htest k hk _ (hasg k) ht).elim
    · cases ha : acc j with
      | true => exact ⟨j, List.mem_cons_self, ha⟩
      | false =>
        obtain ⟨k, hk, hb⟩ := hbad j (hJ j List.mem_cons_self) ha
        obtain ⟨j', hj', ha'⟩ := searchP_sound J₀ acc Bad hbad htest J _
          (fun j' hj' => hJ j' (List.mem_cons_of_mem _ hj')) (fun k' j' hj' => by
            split at hj'
            · next he =>
              rcases List.mem_cons.mp hj' with rfl | hj'
              · exact ⟨hJ _ List.mem_cons_self, he ▸ hb⟩
              · exact hasg _ _ hj'
            · exact hasg _ _ hj') (List.all_eq_true.mp h k hk)
        exact ⟨j', List.mem_cons_of_mem _ hj', ha'⟩

/-- **The product rule is sound**: where each position that passes has an option that is good there,
    one option is good at each position. -/
theorem decomp_sound {κ ρ : Type} [DecidableEq κ] {K : List κ} {J : List ρ} {test : κ → List ρ → Bool}
    (h : decomp K J test = true) (ok : ρ → κ → Bool)
    (htest : ∀ k ∈ K, ∀ js : List ρ, test k js = true → ∃ j ∈ js, ok j k = true) :
    ∃ j ∈ J, ∀ k ∈ K, ok j k = true := by
  simp only [decomp, Bool.and_eq_true] at h
  obtain ⟨j, hj, ha⟩ := searchP_sound J (fun j => K.all (ok j)) (fun j k => ¬ok j k = true)
    (fun _ _ hr => all_eq_false_mem hr)
    (fun k hk js hjs ht => let ⟨j, hj, he⟩ := htest k hk js ht; (hjs j hj).2 he)
    J (fun _ => []) (fun _ h => h) (fun _ _ h => nomatch h) h.2
  exact ⟨j, hj, List.all_eq_true.mp ha⟩

omit [Sem S] in
/-- The row of a tuple at an index is the position of the index. -/
theorem rowL_posI {X : Type} {n m : Nat} (g : (TOp.list n ⟨0, by decide⟩ m (B := S.sig)).Pos → X)
    (i : Fin (n + m)) : (rowL g)[i.val]? = some (g (posI i)) := by
  unfold rowL posI
  rcases Nat.lt_or_ge i.val n with h | h
  · rw [List.getElem?_append_left (by simp; exact h)]; simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem?_ofFn]
    rw [dif_pos (by omega)]
    simp [Nat.not_lt.mpr h]

omit [Sem S] in
/-- The row of a list has one entry for each position. -/
theorem rowL_length {X : Type} {n m : Nat} {s : Fin 2} (g : (TOp.list n s m (B := S.sig)).Pos → X) :
    (rowL g).length = n + m := by simp [rowL]

omit [Sem S] in
/-- A tuple has one row, at the one length of the tuple. -/
theorem rowOfG_tuple {N n m l : Nat} {a : (TOp.list n ⟨0, by decide⟩ m (B := S.sig)).Pos → Graph S.sig N}
    {r : List (Graph S.sig N)} : rowOfG (listParts a).1 (listParts a).2.1 (listParts a).2.2 l = some r ↔
      n + m = l ∧ rowL a = r := by
  have e : rowOfG (listParts a).1 (listParts a).2.1 (listParts a).2.2 l =
      if l = (listParts a).1.length + (listParts a).2.2.length then some (rowL a) else none :=
    rowOfG_none_eq ..
  have hl : (listParts a).1.length + (listParts a).2.2.length = n + m := by simp [listParts]
  rw [e, hl]
  split
  · next h => exact ⟨fun e => ⟨h.symm, Option.some.inj e⟩, fun e => congrArg some e.2⟩
  · next h => exact ⟨fun e => (nomatch e), fun e => absurd e.1.symm h⟩

/-- A test at the join of the slots names a slot, below the depth of the datum. -/
theorem joinR_slot {NL NR : Nat} (dR : GSys τ NR) {l : List (Graph S.sig NR)} (j : Nat)
    {w : Mean.V (B := S.sig)} (h : ((trunc j (mng τ dR (joinR (NL := NL) dR.sys l))).f o w).isSome = true) :
    ∃ t ∈ l, ((trunc j (mng τ dR t)).f o w).isSome = true := by
  simp only [Calculus.Alg.Scoped.trunc] at h ⊢
  split at h
  · next hw => simp only [if_pos hw]; exact joinR_acc dR w l h
  · exact nomatch h

/-- **The node of a container reads its positions cut at the depth below the datum.** -/
theorem run_cut {N : Nat} (d : GSys τ N) {op : TOp S.sig} (hk : op.kind = .down)
    (b : op.Pos → Graph S.sig N) (j : Nat) {v : Mean.V (B := S.sig)} (hd : Mean.d (B := S.sig) v = j + 1) :
    (mng τ d (.node op b)).f o v = (TOp.run τ op fun q => trunc j (mng τ d (b q))).f o v :=
  ((TStep_lawful τ).down op hk j (fun q => mng τ d (b q)) (fun q => trunc j (mng τ d (b q)))
    fun q => (trunc_agree j _).symm).f o v (by omega)

/-- **The product row of an object is sound**: where the left object accepts the datum, and the
    pair test of each position is sound at the depth below the datum, each right term that the
    product row admits accepts the datum. -/
theorem decompObj_acc {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) {fs : Finset String}
    {md : {x // x ∈ fs} → SlotMode S.sig} {s : Fin 2} (a : (TOp.obj fs md s).Pos → Graph S.sig NL)
    {kid : (TOp.obj fs md s).Pos → Graph S.sig NR → Bool} (j : Nat) {v : Mean.V (B := S.sig)}
    (hd : Mean.d (B := S.sig) v = j + 1)
    (hk : ∀ p u, kid p u = true → ∀ w, ((trunc j (mng τ dL (a p))).f o w).isSome = true →
      ((trunc j (mng τ dR u)).f o w).isSome = true)
    (hv : ((mng τ dL (.node (.obj fs md s) a)).f o v).isSome = true) (y : Graph S.sig NR)
    (h : decompObjS dR.sys o a kid y = true) : ((mng τ dR y).f o v).isSome = true := by
  rw [run_cut dL rfl a j hd] at hv
  cases hF : Mean.map (B := S.sig) with
  | none => simp only [TOp.run, hF] at hv; exact nomatch hv
  | some F =>
  simp only [TOp.run, hF] at hv
  obtain ⟨⟨⟨x, rfl⟩, -⟩, -⟩ := (objShape_holds (F := F)).acts (a := fun p => trunc j (mng τ dL (a p))) hv
  have hx := (obj_answers (fun u => trunc j (mng τ dL u)) (trunc_never _ j) a).1 hv
  obtain ⟨t, ht, hall⟩ := decomp_sound h
    (fun t k => (slotR t k.1).any fun sl => slotAns (fun u => trunc j (mng τ dR u)) o sl (x.at k.1))
    fun k _ js htest => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at htest
      obtain ⟨htk, hta⟩ := htest
      have hl := hx k.1
      rw [slotAtG_mem a k] at hl
      suffices ∃ sl ∈ js.filterMap (fun t => slotR t k.1),
          slotAns (fun u => trunc j (mng τ dR u)) o sl (x.at k.1) = true by
        obtain ⟨sl, hsl, ha⟩ := this
        obtain ⟨t, htj, hts⟩ := List.mem_filterMap.mp hsl
        exact ⟨t, htj, by rw [hts]; exact ha⟩
      cases hu : x.at k.1 with
      | some u =>
        rw [hu] at hl
        obtain ⟨_, ht', hacc⟩ := joinR_slot (NL := NL) dR j (hk _ _ htk _ hl)
        obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp ht'
        exact ⟨sl, hsl, hacc⟩
      | none =>
        rw [hu] at hl
        exact List.any_eq_true.mp (hta.resolve_left fun h => Bool.false_ne_true (h.symm.trans hl))
  obtain ⟨ht, hfil⟩ := List.mem_filter.mp ht
  refine optsR_acc dR _ _ y t ht ?_
  match t, hfil, hall with
  | .node (.obj fs' md' s') b, hfil, hall =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hfil
    rw [run_cut dR (op := .obj fs' md' s') rfl b j hd]
    simp only [TOp.run, hF]
    refine (obj_answers (fun u => trunc j (mng τ dR u)) (trunc_never _ j) b).2 fun n => ?_
    rcases Decidable.em (n ∈ fs) with hn | hn
    · exact hall ⟨n, hn⟩ (keyPos_complete fs _)
    have hl := hx n
    rw [slotAtG_out a hn] at hl
    have hb : absentOkG o (slotAtG (md := md') b n).1 = true ∧
        blockX (md := md) s kid (slotAtG (md := md') b n).2 = true := by
      rcases Decidable.em (n ∈ fs') with hn' | hn'
      · have h' := hfil.1 ⟨n, hn'⟩ (keyPos_complete fs' _)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
        obtain ⟨⟨-, h1⟩, h2⟩ := h'.resolve_right hn
        rw [slotAtG_out a hn] at h1
        rw [slotK_out _ hn] at h2
        rw [slotAtG_mem b ⟨n, hn'⟩]; exact ⟨h1, h2⟩
      · rw [slotAtG_out b hn']; exact ⟨rfl, hfil.2⟩
    cases hu : x.at n with
    | some u =>
      rw [hu] at hl
      exact blockX_below (fun u => trunc j (mng τ dL u)) (fun u => trunc j (mng τ dR u)) s a hk
        (trunc_never _ j) _ hb.2 _ hl
    | none => exact hb.1
  | .leaf _, hfil, _ => exact nomatch hfil

/-- **The product row of a tuple is sound**: where the left tuple accepts the datum, and the pair
    test of each position is sound at the depth below the datum, each right term that the product
    row admits accepts the datum. -/
theorem decompList_acc {NL NR : Nat} (dL : GSys τ NL) (dR : GSys τ NR) {n m : Nat} {s : Fin 2}
    (a : (TOp.list n s m (B := S.sig)).Pos → Graph S.sig NL)
    {kid : (TOp.list n s m (B := S.sig)).Pos → Graph S.sig NR → Bool} (j : Nat)
    {v : Mean.V (B := S.sig)} (hd : Mean.d (B := S.sig) v = j + 1)
    (hk : ∀ p u, kid p u = true → ∀ w, ((trunc j (mng τ dL (a p))).f o w).isSome = true →
      ((trunc j (mng τ dR u)).f o w).isSome = true)
    (hv : ((mng τ dL (.node (.list n s m) a)).f o v).isSome = true) (y : Graph S.sig NR)
    (h : decompListS (NL := NL) dR.sys kid y = true) : ((mng τ dR y).f o v).isSome = true := by
  match s, a, kid, hk, hv, h with
  | ⟨1, _⟩, _, _, _, _, h => exact nomatch h
  | ⟨0, _⟩, a, kid, hk, hv, h =>
  rw [run_cut dL (op := .list n ⟨0, by decide⟩ m) rfl a j hd] at hv
  cases hL : Mean.list (B := S.sig) with
  | none => simp only [TOp.run, hL] at hv; exact nomatch hv
  | some L =>
  simp only [TOp.run, hL] at hv
  obtain ⟨⟨⟨xs, rfl⟩, -⟩, -⟩ := (listShape_holds (L := L)).acts (a := fun p => trunc j (mng τ dL (a p))) hv
  obtain ⟨_, hr, hF⟩ := (list_answers (fun u => trunc j (mng τ dL u)) a).1 hv
  obtain ⟨hlen, rfl⟩ := rowOfG_tuple.1 hr
  have hi := ((forall₂_idx _ _).1 hF).2
  obtain ⟨r, hr, hall⟩ := decomp_sound h
    (fun r i => (r[i.val]?).any fun t => ((trunc j (mng τ dR t)).f o (xs[i.val]'(hlen ▸ i.isLt))).isSome)
    fun i _ js htest => by
      obtain ⟨t, htm, hacc⟩ := joinR_slot (NL := NL) dR j
        (hk _ _ htest _ (hi _ _ _ (rowL_posI a i) (List.getElem?_eq_getElem (hlen ▸ i.isLt))))
      obtain ⟨r, hrj, hrt⟩ := List.mem_filterMap.mp htm
      exact ⟨r, hrj, by rw [hrt]; exact hacc⟩
  obtain ⟨t, ht, htr⟩ := List.mem_filterMap.mp hr
  refine optsR_acc dR _ _ y t ht ?_
  match t, htr with
  | .node (.list n' s' m') b, htr =>
    simp only [tupleRow] at htr
    split at htr
    · next hc =>
      cases htr
      obtain ⟨hs', hl⟩ := hc
      match s', b, hs', hl, hall with
      | ⟨0, _⟩, b, _, hl, hall =>
        rw [run_cut dR (op := .list n' ⟨0, by decide⟩ m') rfl b j hd]
        simp only [TOp.run, hL]
        refine (list_answers (fun u => trunc j (mng τ dR u)) b).2
          ⟨_, rowOfG_tuple.2 ⟨(rowL_length b).symm.trans (hl.trans hlen), rfl⟩,
            (forall₂_idx _ _).2 ⟨by omega, fun i t u h1 h2 => ?_⟩⟩
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h2
        have := hall ⟨i, by omega⟩ (List.mem_finRange _)
        rw [h1] at this; exact this
    · exact nomatch htr

omit [Sem S] in
/-- **A family that holds is read by `rightS`**, where the family refuses the bottom. -/
theorem rightS_of_fam {NR : Nat} (sR : Fin NR → Graph S.sig NR) (restart fam : Graph S.sig NR → Bool)
    (hnev : ∀ b, fam (.node .never b) = false) : ∀ y, fam y = true → rightS sR restart fam y = true
  | .leaf _, h => by simp [rightS, h]
  | .node op b, h => by
    cases op with
    | never => rw [hnev] at h; exact nomatch h
    | union m => simp [rightS, h]
    | legacy => simp [rightS, h]
    | prim _ | opaq | set | list _ _ _ | refine _ _ | held _ _ _ | obj _ _ _ => exact h

omit [Sem S] in
/-- The product row of an object refuses the bottom: the bottom is no object. -/
theorem decompObjS_never {NL NR : Nat} (sR : Fin NR → Graph S.sig NR) {fs : Finset String}
    {md : {x // x ∈ fs} → SlotMode S.sig} {s : Fin 2} (a : (TOp.obj fs md s).Pos → Graph S.sig NL)
    (kid : (TOp.obj fs md s).Pos → Graph S.sig NR → Bool) (b : (TOp.never (B := S.sig)).Pos → Graph S.sig NR) :
    decompObjS sR o a kid (.node .never b) = false := by
  unfold decompObjS
  generalize fuel NL NR = k
  cases k <;> rfl

omit [Sem S] in
/-- The product row of a tuple refuses the bottom: the bottom is no tuple. -/
theorem decompListS_never {NL NR : Nat} (sR : Fin NR → Graph S.sig NR) {n m : Nat} {s : Fin 2}
    (kid : (TOp.list n s m (B := S.sig)).Pos → Graph S.sig NR → Bool)
    (b : (TOp.never (B := S.sig)).Pos → Graph S.sig NR) :
    decompListS (NL := NL) sR kid (.node .never b) = false := by
  match s, kid with
  | ⟨0, _⟩, kid =>
    simp only [decompListS]
    generalize fuel NL NR = k
    cases k <;> rfl
  | ⟨1, _⟩, _ => rfl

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
  | legacy =>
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
    | opaq | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy | obj _ _ _
    | union _ => exact nomatch h
  | opaq =>
    cases op' with
    | opaq => rfl
    | prim _ | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy | obj _ _ _
    | union _ => exact nomatch h
  | never =>
    cases op' with
    | never => rfl
    | prim _ | opaq | set | list _ _ _ | refine _ _ | held _ _ _ | legacy | obj _ _ _
    | union _ => exact nomatch h
  | set =>
    cases op' with
    | set => exact hrun .set a b fun _ => ih (a ()) (b ()) h
    | prim _ | opaq | never | list _ _ _ | refine _ _ | held _ _ _ | legacy | obj _ _ _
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
    | prim _ | opaq | never | set | list _ _ _ | refine _ _ | held _ _ _ | legacy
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
    | prim _ | opaq | never | set | list _ _ _ | refine _ _ | legacy | obj _ _ _
    | union _ => exact nomatch h
  | legacy =>
    cases op' with
    | legacy =>
      simp only [sameG, sameN, Bool.and_eq_true] at h
      exact hrun (.legacy) a b fun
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
  | .node (.refine _ _) _, h | .node (.held _ _ _) _, h | .node (.legacy) _, h
  | .node (.obj _ _ _) _, h | .node (.union _) _, h => nomatch h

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

/-- **Soundness of `belowAt` by rule induction on the left derivation**, over a relation post-fixed
    up to unfolding: where the left term accepts the datum, each term that the relation pairs with
    the left term accepts the datum too. -/
theorem post_soundS (laws : SLaws S o) {R : Graph S.sig NL → Graph S.sig NR → Prop}
    (hR : PostT (rowSpecS cL.graph cR.graph o) R) :
    ∀ {x o' v r}, Eval (Closed.toG τ cL) x o' v r → o' = o → ∀ w, r = some w →
      (∀ Rr Rc, SubR Rr R → SubR Rc R → ∀ y,
        rowT (rowSpecS cL.graph cR.graph o) Rr Rc x y = true →
        ((mng τ (Closed.toG τ cR) y).f o v).isSome = true) ∧
      ∀ y, R x y → ((mng τ (Closed.toG τ cR) y).f o v).isSome = true := by
  refine fun h ho w hw => post_sound (dL := Closed.toG τ cL) (dR := Closed.toG τ cR)
    (I := fun _ => True) (Q := fun _ r => r.isSome = true) (B := fun _ _ => false)
    hR (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => trivial)
    ?_ ?_ ?_ ?_ h ho w hw trivial
  · intro g a v w hx
    have hg : ((Mean.ground (B := S.sig) g).f o v).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨w, hx⟩
    refine rows_atE hR (fun _ h => by cases h) fun Rr Rc _ y h => ?_
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨_, famPrimS_acc laws _ hg, h⟩
    · simp only [splitRowS] at h
      split at h
      · next gs hs =>
        obtain ⟨g', hg', hv⟩ := laws.split g gs hs v hg
        exact ⟨_, famPrimS_acc laws _ hv, List.all_eq_true.mp h g' hg'⟩
      · exact nomatch h
  · exact fun a v w _ => rows_at hR (fun _ h => by cases h) (fam := fun _ => famTop)
      (fun _ _ => famTop_acc _) fun _ _ _ => rfl
  · intro op a v w hk hx ih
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
        exact ih p u (by omega) w' hw' t hpt
      · exact nomatch hu
    cases op with
    | set =>
      refine rows_at hR (fun _ h => by cases h)
        (fam := fun Rc => famSetS cL.graph cR.graph (a ()) (Rc (a ())))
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
            (set_below (τ := τ) (fun u v h => congrArg Mean.mem (Option.some.inj (hsub o u v h)).symm)
              (hchild () (b ()) (hc _ _ h.2)))
            v (by omega) (Option.isSome_iff_exists.mpr ⟨w, hx⟩)
        | prim _ | never | list _ _ _ | obj _ _ _ | refine _ _ | held _ _ _ | legacy | union _ =>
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
          | prim _ | never | set | obj _ _ _ | refine _ _ | held _ _ _ | legacy | union _ =>
            exact nomatch h
      have hv : ((mng τ (Closed.toG τ cL) (.node (.list n s m) a)).f o v).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨w, hx⟩
      refine rows_atE hR (fun _ h => by cases h) fun Rr Rc hc y h => ?_
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨_, hlist a _ (fun p u hu => hchild p u (hc _ _ hu)) hv, h⟩
      · exact ⟨_, fun y' hy => decompList_acc (Closed.toG τ cL) (Closed.toG τ cR) a j hj
          (fun p u hu => hchild p u (hc _ _ hu)) hv y' hy,
          rightS_of_fam _ _ _ (fun b => decompListS_never _ _ b) y h⟩
    | obj fs md s =>
      have hv : ((mng τ (Closed.toG τ cL) (.node (.obj fs md s) a)).f o v).isSome = true :=
        Option.isSome_iff_exists.mpr ⟨w, hx⟩
      refine rows_atE hR (fun _ h => by cases h) fun Rr Rc hc y h => ?_
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨_, famTop_acc _, h⟩
      · exact ⟨_, fun y' hy => decompObj_acc (Closed.toG τ cL) (Closed.toG τ cR) a j hj
          (fun p u hu => hchild p u (hc _ _ hu)) hv y' hy,
          rightS_of_fam _ _ _ (fun b => decompObjS_never _ _ _ b) y h⟩
    | _ => exact nomatch hk
  · intro op a v w hk hx _ ih
    cases op with
    | held s k₀ ks =>
      refine rows_at hR (fun _ h => by cases h)
        (fam := fun Rc => famHeldS cL.graph cR.graph o a fun p => Rc (a p))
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
              exact ih p (noLeaf_of_noLeafB hn) trivial u w' hw' (b p) (hc _ _ hr)
            exact held1_below (c := mng τ (Closed.toG τ cL) (a true))
              (c' := mng τ (Closed.toG τ cR) (b true)) (P := mng τ (Closed.toG τ cL) (a false))
              (P' := mng τ (Closed.toG τ cR) (b false)) (w := (τ s).word (k₀ :: ks)) hs
              (hin true hn₁ hk₁) (hin false hn₂ hk₂) v (Option.isSome_iff_exists.mpr ⟨w, hx⟩)
        | prim _ | never | set | list _ _ _ | obj _ _ _ | refine _ _ | legacy | union _ =>
          exact nomatch h
    | legacy =>
      refine rows_at hR (fun _ h => by cases h) (fam := fun Rc => famLegacyS o a fun p => Rc (a p))
        (fun Rc hc y h => ?_) fun _ _ _ => rfl
      simp only [famLegacyS, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Option.any_eq_true] at h
      have hin : ∀ p t, noLeafB (a p) = true → Rc (a p) t = true → ∀ u,
          ((mng τ (Closed.toG τ cL) (a p)).f o u).isSome = true →
          ((mng τ (Closed.toG τ cR) t).f o u).isSome = true := by
        intro p t hn hr u hu
        obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp hu
        exact ih p (noLeaf_of_noLeafB hn) trivial u w' hw' t (hc _ _ hr)
      have hsplit := legacy_acc_split (τ := τ) (o := o)
        (fun p => mng τ (Closed.toG τ cL) (a p)) v (Option.isSome_iff_exists.mpr ⟨w, hx⟩)
      rcases h with ⟨⟨⟨hn, hn'⟩, hk⟩, hk'⟩ | ⟨⟨⟨hoc, hn⟩, _⟩, t, ht, hk, _⟩
      · rcases hsplit with hv | ⟨_, hv⟩
        · exact hin false y hn hk v hv
        · exact hin true y hn' hk' v hv
      · rcases hsplit with hv | ⟨hc', _⟩
        · exact legacyKids_acc (Closed.toG τ cR) y t ht v (hin false t.1 hn hk v hv)
        · rw [hc'] at hoc; exact nomatch hoc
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

end Calculus.Alg.Scoped
