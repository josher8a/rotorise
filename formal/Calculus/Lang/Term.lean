import Calculus.Alg.Containers
import Calculus.Alg.Recursion
import Calculus.Alg.Agree
import Calculus.Alg.Converse
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The universe signature and its meaning

A universe is a signature, an orientation, and a meaning. The signature `Sig` holds the
primitives, and the predicates and the adapter generators at each absolute side: the term
language `Scoped.Term B` reads nothing else, so a term is data that code can compute with. A two-sided
row of a term stores one half at each absolute side. The syntax `Syn` is a signature and an
orientation, and the dual syntax flips the orientation. So the dual term type is the term type.

The meaning `Mean B` holds a carrier at each absolute side, the member of the side `true`, the
codec of each primitive, one former record per container, and the canonical top. The class
`Sem S` holds the meaning of the signature of a universe, and one instance serves every
orientation. The codecs of a universe are the codecs of the meaning at every orientation, and the
readings in the namespace `Syn` read the carriers, the predicates and the depths at the
orientation of the universe. `Scoped.TOp.run` builds each former from the generic combinators,
so a universe writes no denotation.

A former is an `Option`: a universe without the former denotes the term as the bottom. A
carrier can hold no `Finset` of itself, because the kernel refuses the nested occurrence, so
the set former is a codec transformer with its law, and not a prism.
-/

namespace Calculus.Alg

/-! ## The two halves of a pair

A two-sided row of a term stores one half at each absolute side: `false` and `true`. An
orientation reads the half of each side. -/

/-- The half of a pair of side-indexed values at one absolute side. -/
def half {X : Bool → Type} : (s : Bool) → X false → X true → X s
  | false, a, _ => a
  | true, _, b => b

/-! ## The signature and the universe -/

/-- **The signature of a universe**: the primitives, the predicates and the adapter generators at
    each absolute side, and the constants of a fill. The term language reads this and nothing else, so a
    term is data that code can compute with. The signature names no orientation. -/
structure Sig where
  Ground : Type
  P : Bool → Type
  G : Bool → Type
  decG : (s : Bool) → DecidableEq (G s)
  /-- The constants a `fill` reads at an absent name. -/
  K : Type
  decK : DecidableEq K

instance (B : Sig) (s : Bool) : DecidableEq (B.G s) := B.decG s

instance (B : Sig) : DecidableEq B.K := B.decK

/-- **The syntax of a universe**: a signature and an orientation. The dual universe keeps the
    signature and flips the orientation, so the dual term type is the term type. -/
structure Syn where
  sig : Sig
  o : Orient

instance : CoeOut Syn Sig := ⟨Syn.sig⟩

/-- **The dual syntax**: the signature, at the dual orientation. -/
abbrev Syn.op (S : Syn) : Syn := ⟨S.sig, S.o.op⟩

/-- **The dual of the dual is the syntax, on the nose.** -/
theorem Syn.op_op (S : Syn) : S.op.op = S := rfl

/-- The primitives of a universe. -/
abbrev Syn.Ground (S : Syn) : Type := S.sig.Ground

/-- The caller-side predicates. -/
abbrev Syn.Pred (S : Syn) : Type := S.sig.P S.o.c

/-- The stored-side predicates. -/
abbrev Syn.PredA (S : Syn) : Type := S.sig.P S.o.s

/-- The caller-side generators of the adapters. -/
abbrev Syn.Gen (S : Syn) : Type := S.sig.G S.o.c

/-- **An adapter word**: a word over the signed generators. The sign `true` names the converse
    of the generator, the pair with its two functions swapped. -/
abbrev Word (S : Syn) : Type := List (S.Gen × Bool)

/-- **The involution of a word**: the letters in reverse order, each with its sign flipped. -/
def Word.dagger {S : Syn} (k : Word S) : Word S := k.reverse.map fun x => (x.1, !x.2)

/-! ## The formers

A former of the meaning holds one prism of the carrier, its member, and its depth law. The set
former is a codec transformer over the carrier of the meaning. -/

/-- **The set former of a universe**: the lift, and the move of a set by the element map. The
    lift moves a set at an orientation by the element map at that orientation. The move reads the
    element map at the elements of the set only, and keeps the identity and the composite. The laws
    of the lift are theorems of these. -/
structure SetF (V M : Type) (mem : V → M) (depth : V → Nat) where
  lift : Codec V M → Codec V M
  /-- The move of a set by an element map. -/
  move : (V → Option V) → V → Option V
  lift_f : ∀ c o, (lift c).f o = move (c.f o)
  /-- The elements of a set. -/
  elem : V → V → Prop
  d_lt : ∀ {x X}, elem x X → depth x + 1 ≤ depth X
  /-- A move reads the element map at the elements only. -/
  move_congr : ∀ {f g : V → Option V} {X}, (∀ x, elem x X → f x = g x) → move f X = move g X
  /-- Each element of a moved set moves to an element of the result. -/
  move_elem : ∀ {f : V → Option V} {X Y}, move f X = some Y → ∀ x, elem x X →
    ∃ y, f x = some y ∧ elem y Y
  move_pid : ∀ {f : V → Option V}, (∀ x y, f x = some y → y = x) →
    ∀ {X Y}, move f X = some Y → Y = X
  /-- **The lax composite**: where `f` moves a set, `g` moves the result as the composite moves
      the set. -/
  move_comp : ∀ {f g : V → Option V} {X Y}, move f X = some Y →
    move g Y = move (fun x => (f x).bind g) X
  /-- **The composite under the member typing**: where `f` keeps the member, the composite moves
      a set exactly where `f` and then `g` move it. -/
  move_comp_mem : ∀ {f g : V → Option V}, (∀ x y, f x = some y → mem y = mem x) →
    ∀ X, move (fun x => (f x).bind g) X = (move f X).bind (move g)
  /-- The held set of a set, from the held set of its element. -/
  held : (V → Prop) → V → Prop
  /-- The member of a set, from the member of its element. -/
  member : M → Option M
  /-- **The lift stamps that member.** The judgement computes a set's member from its element's
      member, so the lift must stamp the same member, or the `⇝` index of the judgement says
      nothing about the codec. -/
  lift_μ : ∀ c, (lift c).μ = c.μ.bind member
  /-- **The lift writes values of the set member of its element's values.** Where the element
      writes values of the member `m` only, the lift writes values of `member m` only. -/
  mem_lift : ∀ {c : Codec V M} {m mS : M}, member m = some mS →
    (∀ v, (c.e v).isSome = true → mem v = m) → ∀ v, ((lift c).e v).isSome = true → mem v = mS
  /-- **A move writes a value of the set member of the values that the element map writes.** -/
  move_member : ∀ {f : V → Option V} {m mS : M} {X Y}, member m = some mS →
    (∀ x y, f x = some y → mem y = m) → move f X = some Y → mem Y = mS
  /-- The lift of a codec on its carrier is on its carrier. -/
  carrier : ∀ {c : Codec V M}, Carrier c → Carrier (lift c)
  /-- The lift's held set is inside `held` of any bound on the element's held set. -/
  held_of : ∀ {c : Codec V M} {T : V → Prop}, (∀ v, c.T v → T v) → ∀ v, (lift c).T v → held T v

namespace SetF

variable {V M : Type} {mem : V → M} {depth : V → Nat} (L : SetF V M mem depth)

/-- A move by a map moves the set by the partial identity on the domain of the map. -/
theorem move_dom {f : V → Option V} {X Y : V} (h : L.move f X = some Y) :
    L.move (fun x => if (f x).isSome then some x else none) X = some X := by
  have he : (fun x => ((if (f x).isSome then some x else none).bind f)) = f := by
    funext x
    cases hx : f x <;> simp [hx]
  have hpid : ∀ x y, (if (f x).isSome then some x else none) = some y → y = x := by
    intro x y hxy
    split at hxy
    · exact (Option.some.inj hxy).symm
    · cases hxy
  have hc := L.move_comp_mem (g := f) (fun x y hxy => by rw [hpid x y hxy]) X
  rw [he, h] at hc
  cases hd : L.move (fun x => if (f x).isSome then some x else none) X with
  | none => rw [hd] at hc; cases hc
  | some Z => rw [L.move_pid hpid hd]

/-- Where a map and its converse cancel on the domain of the map, the move by the map and then by
    the converse is the partial identity on the domain of the move. -/
theorem move_cancel {f g : V → Option V} (hfg : ∀ {x y}, f x = some y → g y = some x)
    {X Y : V} (h : L.move f X = some Y) : L.move g Y = some X := by
  have he : (fun x => (f x).bind g) = fun x => if (f x).isSome then some x else none := by
    funext x
    cases hx : f x with
    | none => rfl
    | some y => simp [hfg hx]
  rw [L.move_comp h, he]
  exact L.move_dom h

/-- The lift writes a value of the member of the set. -/
theorem lift_writes {c : Codec V M}
    (hw : ∀ {μ}, c.μ = some μ → ∀ {t a}, c.e t = some a → mem a = μ) :
    ∀ {μ}, (L.lift c).μ = some μ → ∀ {t a}, (L.lift c).e t = some a → mem a = μ := by
  intro μ hμ t a he
  rw [L.lift_μ] at hμ
  obtain ⟨m, hm, hmS⟩ := Option.bind_eq_some_iff.mp hμ
  exact L.move_member hmS (fun x y hxy => hw hm hxy)
    ((congrFun (L.lift_f c Orient.host) t).symm.trans he)

/-- **The lift keeps the laws.** -/
theorem lawful {c : Codec V M} (h : Lawful mem c) : Lawful mem (L.lift c) where
  inv {o X Y} hf := by
    rw [L.lift_f] at hf ⊢
    exact L.move_cancel h.inv hf
  writes := L.lift_writes h.writes

/-- **The lift moves the stage-local form one layer up**, where the element reads back its write
    and its migration keeps its member. Below the grade, the read of the element is its read cut to
    the grade, so the migration of the cut read keeps the member. -/
theorem sloc {n : Nat} {c : Codec V M} (hs : SLoc depth n c)
    (hr : ∀ {t a}, c.e t = some a → c.p a = some t) (hk : ∀ m, MigKeeps c (mem · = m)) :
    SLoc depth (n + 1) (L.lift c) := by
  intro X T hX hT h
  have h0 : L.move c.p X = some T := (congrFun (L.lift_f c Orient.dual) X).symm.trans h
  let pn : V → Option V := fun a =>
    if depth a ≤ n then (c.p a).bind fun t => if depth t ≤ n then some t else none else none
  have hpn : L.move pn X = some T := by
    refine (L.move_congr fun x hx => ?_).trans h0
    obtain ⟨y, hy, hyT⟩ := L.move_elem h0 x hx
    have hx' := L.d_lt hx
    have hy' := L.d_lt hyT
    simp only [pn, hy, Option.bind_some]
    rw [if_pos (by omega), if_pos (by omega)]
  have hpn_some : ∀ a t, pn a = some t → depth a ≤ n ∧ depth t ≤ n ∧ c.p a = some t := by
    intro a t ha
    simp only [pn] at ha
    split at ha
    · next hda =>
      obtain ⟨u, hu, hut⟩ := Option.bind_eq_some_iff.mp ha
      split at hut
      · next hdu => cases hut; exact ⟨hda, hdu, hu⟩
      · cases hut
    · cases ha
  let mn : V → Option V := fun x => (pn x).bind c.e
  have hmn : ∀ x y, mn x = some y → mem y = mem x := by
    intro x y hxy
    obtain ⟨t, ht, hty⟩ := Option.bind_eq_some_iff.mp hxy
    obtain ⟨-, -, ht'⟩ := hpn_some x t ht
    exact hk (mem x) rfl (Codec.mig_eq_some.mpr ⟨t, ht', hty⟩)
  have hpm : (fun x => (mn x).bind c.p) = pn := by
    funext a
    cases hpa : pn a with
    | none => simp only [mn, hpa, Option.bind_none]
    | some t =>
      obtain ⟨hda, hdt, hp⟩ := hpn_some a t hpa
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs a t hda hdt hp)
      simp only [mn, hpa, Option.bind_some, hw, hr hw]
  have hmX := L.move_comp_mem (g := c.p) hmn X
  rw [hpm, hpn] at hmX
  obtain ⟨Z, hZ, -⟩ := Option.bind_eq_some_iff.mp hmX.symm
  show ((L.lift c).f Orient.host T).isSome = true
  rw [L.lift_f, L.move_comp hpn]
  show (L.move mn X).isSome = true
  rw [hZ]
  rfl

/-- **The lift moves the invariant one layer up** where the migration of the element keeps its
    member. -/
theorem lawfulLe {n : Nat} {c : Codec V M} (h : LawfulLe mem depth n c)
    (hk : ∀ m, MigKeeps c (mem · = m)) : LawfulLe mem depth (n + 1) (L.lift c) where
  retract {X Y} he := by
    have he' : L.move c.e X = some Y := (congrFun (L.lift_f c Orient.host) X).symm.trans he
    show (L.lift c).f Orient.dual Y = some X
    rw [L.lift_f]
    exact L.move_cancel h.retract he'
  writes := L.lift_writes h.writes
  sloc := L.sloc h.sloc h.retract hk

/-- **The lift keeps the core laws** where the migration of the element keeps its member. -/
theorem lawfulCore {c : Codec V M} (h : LawfulCore mem c) (hk : ∀ m, MigKeeps c (mem · = m)) :
    LawfulCore mem (L.lift c) :=
  lawfulCore_of_le fun n => (L.lawfulLe (h.le n) hk).mono (Nat.le_succ n)

/-- **The lift agrees one layer down**: a set is one layer above its elements. -/
theorem agree {d : Nat} {c₁ c₂ : Codec V M} (h : AgreeLe depth d c₁ c₂) :
    AgreeLe depth (d + 1) (L.lift c₁) (L.lift c₂) :=
  ⟨fun o X hX => by
    rw [L.lift_f, L.lift_f]
    exact L.move_congr fun x hx => h.f o x (by have := L.d_lt hx; omega)⟩

/-- **The lift keeps each half of agreement**: two sets whose element codecs agree on a half agree
    on that half. -/
theorem agreeS {side : Bool} {c d : Codec V M} (h : AgreeS side c d) :
    AgreeS side (L.lift c) (L.lift d) := by
  intro X Y Z hY hZ
  rw [L.lift_f] at hY hZ
  have hcd : L.move (c.f _) X = L.move (d.f _) X := L.move_congr fun x hx => by
    obtain ⟨y, hy, -⟩ := L.move_elem hY x hx
    obtain ⟨z, hz, -⟩ := L.move_elem hZ x hx
    rw [hy, hz, h x y z hy hz]
  exact Option.some.inj (hY.symm.trans (hcd.trans hZ))

end SetF

/-- **The list former of a meaning**: one summand of the carrier, and its depth law. -/
structure ListA (V Mem : Type) (mem : V → Mem) (d : V → Nat) extends Summand (List V) V Mem mem where
  d_lt : ∀ xs, ∀ x ∈ xs, d x + 1 ≤ d (p.into xs)

/-- **The keyed-map former of a meaning**: one summand onto `MapOf`, and its depth law. -/
structure MapA (V Mem : Type) (mem : V → Mem) (d : V → Nat) extends Summand (MapOf V) V Mem mem where
  d_lt : ∀ (x : MapOf V) k, d (x.get k) + 1 ≤ d (p.into x)

/-! ## The meaning -/

/-- **The meaning of a signature**: one carrier, the member of the side `true`, and the codec of
    each part of the signature from the side `false` to the side `true`. A class over the signature, so the dual universe finds the meaning of the universe,
    and a term family carries no meaning. -/
class Mean (B : Sig) where
  /-- The carrier of both sides. -/
  V : Type
  Mem : Type
  mem : V → Mem
  decM : DecidableEq Mem
  ground : B.Ground → Codec V Mem
  lawful_ground : ∀ g, Lawful mem (ground g)
  carrier_ground : ∀ g, Carrier (ground g)
  /-- A ground writes values of its own member only. -/
  mem_ground : ∀ g v, ((ground g).e v).isSome = true → (ground g).μ = some (mem v)
  eval : (s : Bool) → B.P s → V → Bool
  /-- The predicate at each side that admits every element. -/
  truth : (s : Bool) → B.P s
  eval_truth : ∀ s x, eval s (truth s) x = true
  /-- The depth of a datum, which bounds the stage of a recursive codec. -/
  d : V → Nat
  d_pos : ∀ x, 0 < d x
  list : Option (ListA V Mem mem d)
  map : Option (MapA V Mem mem d)
  set : Option (SetF V Mem mem d)
  /-- The value of a constant. -/
  const : B.K → V



/-- The codecs of a meaning: partial bijections of its carrier, with the member of the meaning. -/
abbrev Mean.C (B : Sig) [Mean B] : Type :=
  Codec (Mean.V (B := B)) (Mean.Mem (B := B))

instance Mean.instDecM {B : Sig} [Mean B] : DecidableEq (Mean.Mem (B := B)) := Mean.decM

/-- The predicate of each absolute side is the predicate at that side of a pair. -/
theorem Mean.eval_half {B : Sig} [Mean B] (p : B.P false) (pA : B.P true) :
    ∀ s, Side.elim (Mean.eval false p) (Mean.eval true pA) s = Mean.eval s (half s p pA)
  | false => rfl
  | true => rfl


/-- **The meaning of a universe**: the meaning of its signature. One instance serves every
    orientation, so the dual universe finds the meaning of the universe, and a lemma finds its
    universe by unification before the instance search. -/
class Sem (S : Syn) where
  mean : Mean S.sig

/-- A meaning of a signature is a meaning of the signature at every orientation. -/
instance Sem.ofMean (B : Sig) (o : Orient) [m : Mean B] : Sem ⟨B, o⟩ := ⟨m⟩

/-- The meaning of the signature of a universe. -/
instance (priority := low) Sem.toMean (S : Syn) [h : Sem S] : Mean S.sig := h.mean

/-! ## The meaning read at a universe

The codecs, the top and the member are the meaning itself, at every orientation, and a universe
reads its formers from the meaning (`Mean.list`, `Mean.map`, `Mean.set`). The predicates and the
depths are read at the orientation of the universe: the analyses read a codec at its caller
side. -/

namespace Syn

section
variable (S : Syn) [Sem S]

/-- The carrier of a universe: the one carrier of its meaning. -/
abbrev V : Type := Mean.V (B := S.sig)

/-- The member of a universe: the member of its meaning. -/
abbrev M : Type := Mean.Mem (B := S.sig)

/-- The codecs of a universe: the codecs of its meaning, at every orientation. -/
abbrev C : Type := Mean.C S.sig
end

variable {S : Syn} [Sem S]

/-- The codec of a primitive. -/
abbrev ground (g : S.Ground) : S.C := Mean.ground g

/-- The meaning of a caller-side predicate. -/
abbrev eval : S.Pred → S.V → Bool := Mean.eval S.o.c

/-- The meaning of a stored-side predicate. -/
abbrev evalA : S.PredA → S.V → Bool := Mean.eval S.o.s

/-- The caller-side predicate that admits every value. -/
abbrev truth : S.Pred := Mean.truth S.o.c

/-- The caller-side truth admits every value. -/
theorem eval_truth (v : S.V) : Syn.eval Syn.truth v = true := Mean.eval_truth S.o.c v

/-- The stored-side predicate that admits every attribute. -/
abbrev truthA : S.PredA := Mean.truth S.o.s

/-- The stored-side truth admits every attribute. -/
theorem evalA_truthA (a : S.V) : Syn.evalA Syn.truthA a = true := Mean.eval_truth S.o.s a

/-- The depth of a datum. -/
abbrev d : S.V → Nat := Mean.d

/-- A datum has a positive depth. -/
theorem d_pos (v : S.V) : 0 < Syn.d v := Mean.d_pos v

/-- **The top of a universe is the identity codec of its carrier**: it holds every datum and
    sends each datum to itself, so a codec below it is a partial identity. -/
abbrev top : S.C := idCodec

end Syn

/-! ## The tables of adapters

A table gives each generator of one absolute side its entry function and its exit function. A
universe holds the table of its caller side and the table of its stored side. The denotation
reads the tables at the absolute sides, so the dual universe reads the two tables swapped and
denotes each term by the same codec. -/

/-- **A table of adapters at an absolute side**: the entry function and the exit function of each
    generator of the side. -/
abbrev TableAt (B : Sig) [Mean B] (s : Bool) : Type :=
  B.G s → (Mean.V (B := B) → Mean.V (B := B)) × (Mean.V (B := B) → Mean.V (B := B))

/-- **A table of adapters of a universe**: the table at its caller side. The table of the dual
    universe is the table at the stored side. `Scoped.TOp.run` reads the table at each `held`. -/
abbrev Table (S : Syn) [Sem S] : Type := TableAt S.sig S.o.c

section Tables
variable {B : Sig} [Mean B] {s : Bool}

/-- The pair of one signed generator: the converse swaps the two functions. -/
def TableAt.letter (α : TableAt B s) (x : B.G s × Bool) :
    (Mean.V (B := B) → Mean.V (B := B)) × (Mean.V (B := B) → Mean.V (B := B)) :=
  if x.2 then ((α x.1).2, (α x.1).1) else α x.1

/-- **The pair of a word**: the empty word is the identity, and a word composes its letters,
    the first letter outermost on the caller side. -/
def TableAt.word (α : TableAt B s) : List (B.G s × Bool) →
    (Mean.V (B := B) → Mean.V (B := B)) × (Mean.V (B := B) → Mean.V (B := B))
  | [] => (id, id)
  | x :: k => ((α.letter x).1 ∘ (α.word k).1, (α.word k).2 ∘ (α.letter x).2)

/-- **A word of two words is the composite of the two pairs.** -/
theorem TableAt.word_append (α : TableAt B s) (k k' : List (B.G s × Bool)) :
    α.word (k ++ k') = ((α.word k).1 ∘ (α.word k').1, (α.word k').2 ∘ (α.word k).2) := by
  induction k with
  | nil => rfl
  | cons x k ih => simp only [List.cons_append, TableAt.word, ih]; rfl

/-- **The tables at each absolute side**, from the table at the caller side of an orientation
    and the table at its stored side. -/
abbrev tables (o : Orient) (α : TableAt B o.c) (β : TableAt B o.s) : (s : Bool) → TableAt B s :=
  Orient.place o α β

end Tables

/-- **The dagger law**: the pair of the involution of a word is the pair of the word, swapped. -/
theorem Table.word_dagger {S : Syn} [Sem S] (α : Table S) (k : Word S) :
    α.word k.dagger = ((α.word k).2, (α.word k).1) := by
  induction k with
  | nil => rfl
  | cons x k ih =>
      have hx : α.word [(x.1, !x.2)] = ((α.letter x).2, (α.letter x).1) := by
        obtain ⟨a, b⟩ := x
        cases b <;> rfl
      simp only [Word.dagger, List.reverse_cons, List.map_append] at ih ⊢
      rw [TableAt.word_append, ih]
      simp only [List.map_cons, List.map_nil, hx, TableAt.word]

/-- A union's member: `μ` when unanimous, else `⊤` (the rule `(union)`). -/
def unanimous {M : Type} [DecidableEq M] : List (Option M) → Option M
  | [] => none
  | μ :: μs => if μs.all (· == μ) then μ else none

/-- A union stores the member `m` exactly where the union has an option, and each option stores
    `m`. -/
theorem unanimous_eq_some {M : Type} [DecidableEq M] {m : M} :
    ∀ {l : List (Option M)}, unanimous l = some m ↔ l ≠ [] ∧ ∀ x ∈ l, x = some m
  | [] => by simp [unanimous]
  | μ :: μs => by
      simp only [unanimous, ne_eq, reduceCtorEq, not_false_eq_true, true_and, List.mem_cons,
        forall_eq_or_imp]
      cases h : μs.all (· == μ)
      · simp only [Bool.false_eq_true, if_false, reduceCtorEq, false_iff, not_and]
        intro hμ hall
        have ht : μs.all (· == μ) = true :=
          List.all_eq_true.mpr fun x hx => by rw [hall x hx, hμ]; exact beq_self_eq_true _
        rw [h] at ht
        exact Bool.false_ne_true ht
      · simp only [if_true]
        rw [List.all_eq_true] at h
        exact ⟨fun hμ => ⟨hμ, fun x hx => (eq_of_beq (h x hx)).trans hμ⟩, fun h' => h'.1⟩

/-- **The member index is flat**: the member of a union of at least one option, at any position,
    is the members of its options at that position. A union of no option stores no member, so its
    splice changes the index: `unanimous [some m, unanimous []]` is `none`. -/
theorem unanimous_flat {M : Type} [DecidableEq M] (xs ys zs : List (Option M)) (hy : ys ≠ []) :
    unanimous (xs ++ unanimous ys :: zs) = unanimous (xs ++ ys ++ zs) := by
  refine Option.ext fun m => ?_
  rw [unanimous_eq_some, unanimous_eq_some]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun he => hy (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).2,
      fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact h x (List.mem_append_left _ hx)
      · exact (unanimous_eq_some.mp (h _ (List.mem_append_right _ List.mem_cons_self))).2 x hx
    · exact h x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  · rintro ⟨-, h⟩
    refine ⟨fun he => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp he).2, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h x (List.mem_append_left _ (List.mem_append_left _ hx))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact unanimous_eq_some.mpr
          ⟨hy, fun y hy' => h y (List.mem_append_left _ (List.mem_append_right _ hy'))⟩
      · exact h x (List.mem_append_right _ hx)

end Calculus.Alg
