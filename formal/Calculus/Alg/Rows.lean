import Mathlib.Data.List.Forall2

/-!
# The rows, over any carrier

A term hands up a row: a predicate on the carrier of one side. The value side and the
attribute side combine the rows of the subterms with one algebra. The carrier is the only
difference: `Value` on the write side, and `Attr` on the read side. So this module states each
combinator and each lemma one time, over a type parameter `α`, and each side instantiates it.

The module imports no `Calculus` module. A proof here therefore cannot use a fact of a carrier,
and the axiom base of each declaration is the base of the list library alone.
-/

namespace Calculus

variable {α : Type}

/-- The suffix's row: position for position, and a length mismatch refused. -/
def zipP : List (α → Bool) → List α → Bool
  | [], [] => true
  | P :: Ps, v :: vs => P v && zipP Ps vs
  | _, _ => false

/-! ## The row of a `list` shape

`rowOfG` assigns a shape's positions to a length. The facts below hold at any element type, so a
term row and a row of partially applied tests share them. -/

namespace Alg

/-- **The row a `list` shape assigns to `n` positions**: the prefix, the spread as often as
    the middle needs, then the suffix. `none` is the length the shape refuses. One
    definition serves both operands, because the left operand's positions are partially
    applied tests and the right operand's are terms, and the shape does not care which. -/
def rowOfG {α : Type} (pre : List α) (sp : Option α) (suf : List α) (n : Nat) :
    Option (List α) :=
  match sp with
  | some c =>
      if n < pre.length + suf.length then none
      else some (pre ++ List.replicate (n - pre.length - suf.length) c ++ suf)
  | none => if n = pre.length + suf.length then some (pre ++ suf) else none

/-- A row the shape accepts has exactly the length asked of it. -/
theorem rowOfG_length {α : Type} {pre : List α} {sp : Option α} {suf : List α} {n row}
    (h : rowOfG pre sp suf n = some row) : row.length = n := by
  cases sp with
  | none =>
      simp only [rowOfG] at h
      split at h
      · next he =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [List.length_append]
          omega
      · exact absurd h (by simp)
  | some c =>
      simp only [rowOfG] at h
      split at h
      · exact absurd h (by simp)
      · next he =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [List.length_append, List.length_replicate]
          omega

/-- The row of a shape with no spread, as an `if`: the shape has a row at its own arity and
    at no other length. -/
theorem rowOfG_none_eq {α : Type} (pre suf : List α) (n : Nat) :
    rowOfG pre none suf n
      = if n = pre.length + suf.length then some (pre ++ suf) else none := rfl

/-- …and of a spreading shape, which has a row at every length from its arity up. -/
theorem rowOfG_some_eq {α : Type} (pre : List α) (c : α) (suf : List α) (n : Nat) :
    rowOfG pre (some c) suf n
      = if n < pre.length + suf.length then none
        else some (pre ++ List.replicate (n - pre.length - suf.length) c ++ suf) := rfl

/-- Two rows over the same three parts, related position for position. -/
theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    ∀ n, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => by
      simp only [List.replicate_succ]
      exact .cons hab (forall₂_replicate hab n)

/-- …and two such pairs, appended: a row built in parts carries the relation in parts. -/
theorem forall₂_append {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β} :
    List.Forall₂ R a₁ b₁ → List.Forall₂ R a₂ b₂ →
      List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  intro h₁ h₂
  induction h₁ with
  | nil => exact h₂
  | cons hh _ ih => exact .cons hh ih

/-- **A row of rows is the mapped row.** The value side, the read side and the derivation
    each hold their shape as terms and read it through one map, so every row equation is
    stated over terms once. -/
theorem rowOfG_map {α β : Type} (g : α → β) (pre : List α) (sp : Option α) (suf : List α)
    (n : Nat) :
    rowOfG (pre.map g) (sp.map g) (suf.map g) n
      = (rowOfG pre sp suf n).map (List.map g) := by
  cases sp with
  | none =>
      simp only [rowOfG, Option.map_none, List.length_map]
      split <;> simp [List.map_append]
  | some c =>
      simp only [rowOfG, Option.map_some, List.length_map]
      split <;> simp [List.map_append, List.map_replicate]

/-- **The row transfers a relation.** Two shapes whose prefixes, spreads and suffixes are
    related position for position assign related rows at every length. A proof reads its
    own relation off the two rows rather than off the shapes. -/
theorem rowOfG_forall₂ {α β : Type} {R : α → β → Prop}
    {pre₁ : List α} {pre₂ : List β} {sp₁ : Option α} {sp₂ : Option β}
    {suf₁ : List α} {suf₂ : List β}
    (hp : List.Forall₂ R pre₁ pre₂)
    (hs : (sp₁ = none ∧ sp₂ = none) ∨ ∃ a b, sp₁ = some a ∧ sp₂ = some b ∧ R a b)
    (hf : List.Forall₂ R suf₁ suf₂) {n : Nat} {r₁ : List α} {r₂ : List β}
    (h₁ : rowOfG pre₁ sp₁ suf₁ n = some r₁) (h₂ : rowOfG pre₂ sp₂ suf₂ n = some r₂) :
    List.Forall₂ R r₁ r₂ := by
  have hlp := hp.length_eq
  have hlf := hf.length_eq
  rcases hs with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
  · simp only [rowOfG] at h₁ h₂
    split at h₁
    · next he₁ =>
        split at h₂
        · next he₂ =>
            simp only [Option.some.injEq] at h₁ h₂
            subst h₁; subst h₂
            exact forall₂_append hp hf
        · exact absurd h₂ (by simp)
    · exact absurd h₁ (by simp)
  · simp only [rowOfG] at h₁ h₂
    split at h₁
    · exact absurd h₁ (by simp)
    · next he₁ =>
        split at h₂
        · exact absurd h₂ (by simp)
        · next he₂ =>
            simp only [Option.some.injEq] at h₁ h₂
            subst h₁; subst h₂
            refine forall₂_append (forall₂_append hp ?_) hf
            have hc : n - pre₁.length - suf₁.length = n - pre₂.length - suf₂.length := by omega
            rw [hc]
            exact forall₂_replicate hab _

/-- A spreading shape has a row at every length its prefix and suffix fit inside. -/
theorem rowOfG_total {α : Type} {pre suf : List α} {c : α} {n : Nat}
    (hn : pre.length + suf.length ≤ n) :
    ∃ row, rowOfG pre (some c) suf n = some row := by
  simp only [rowOfG]
  exact ⟨_, if_neg (by omega)⟩

/-- **A spreading shape's row at any length is its row at one length, re-spread.** Cut the
    shorter row at `P`, insert the spread as often as the longer length needs, and the
    longer row comes back. So the aligned rows up to one past the length where both shapes
    re-spread stand for the rows at EVERY common length: the `list` rows of `Scoped.disjoint` and
    of `Scoped.compat` read only those lengths. `P` and `S` are the common prefix and suffix
    lengths, which each operand's own prefix and suffix fit inside. -/
theorem rowOfG_respread {α : Type} {pre suf : List α} {c : α} {P S n : Nat}
    (hP : pre.length ≤ P) (hS : suf.length ≤ S) (hn : P + S ≤ n)
    {rN rn : List α}
    (hN : rowOfG pre (some c) suf (P + S) = some rN)
    (hm : rowOfG pre (some c) suf n = some rn) :
    rn = rN.take P ++ List.replicate (n - P - S) c ++ rN.drop P := by
  simp only [rowOfG] at hN hm
  rw [if_neg (by omega)] at hN
  rw [if_neg (by omega)] at hm
  simp only [Option.some.injEq] at hN hm
  subst hN; subst hm
  have h1 : ((pre ++ List.replicate (P + S - pre.length - suf.length) c) ++ suf).take P
      = pre ++ List.replicate (P - pre.length) c := by
    simp only [List.take_append, List.length_append, List.length_replicate, List.take_replicate, List.take_of_length_le hP]
    rw [show min (P - pre.length) (P + S - pre.length - suf.length) = P - pre.length by omega,
      show P - (pre.length + (P + S - pre.length - suf.length)) = 0 by omega]
    simp
  have h2 : ((pre ++ List.replicate (P + S - pre.length - suf.length) c) ++ suf).drop P
      = List.replicate (S - suf.length) c ++ suf := by
    simp only [List.drop_append, List.length_append, List.length_replicate, List.drop_replicate, List.drop_eq_nil_of_le hP]
    rw [show P - (pre.length + (P + S - pre.length - suf.length)) = 0 by omega,
      show P + S - pre.length - suf.length - (P - pre.length) = S - suf.length by omega]
    simp
  rw [h1, h2, show n - pre.length - suf.length
      = (P - pre.length) + ((n - P - S) + (S - suf.length)) by omega,
    List.replicate_add, List.replicate_add]
  simp only [List.append_assoc]

/-! ## The aligned rows of two `list` shapes

A test of two rows runs at each length that both shapes admit. Two spreading shapes admit each length
from a bound up, so the test runs on a bounded range. `alignedAll_iff` is the one law of that range. -/

section Aligned

/-- A list that fails `all` has a member that fails. -/
theorem all_false {X : Type} {f : X → Bool} : ∀ {l : List X}, l.all f = false → ∃ x ∈ l, f x = false
  | [], h => nomatch h
  | x :: xs, h => by
    cases hx : f x
    · exact ⟨x, List.mem_cons_self, hx⟩
    · rw [List.all_cons, hx, Bool.true_and] at h
      obtain ⟨y, hy, hfy⟩ := all_false h
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- Some position of two aligned rows is disjoint. -/
def anyZipG {X : Type} : List (X → Bool) → List X → Bool
  | f :: fs, u :: us => f u || anyZipG fs us
  | _, _ => false

/-- Every pair of two aligned rows passes the test. -/
def allZipT {X Y : Type} (T : X → Y → Bool) : List X → List Y → Bool
  | x :: xs, y :: ys => T x y && allZipT T xs ys
  | _, _ => true

/-- **The aligned rows of two list shapes**, one pair of rows at each common length. A shape with
    no spread has one length, and the pair is absent where the other shape refuses that length.
    Two spreading shapes both admit a length from `lo` up. The middle positions pair the two
    spreads from the length `hi + 1` up, and each longer row re-spreads the row at `hi + 1`, so the
    lengths `lo` to `hi + 1` reach every pair of positions. -/
def alignedRows {X Y : Type} (fpre : List X) (fsp : Option X) (fsuf : List X)
    (pre₂ : List Y) (sp₂ : Option Y) (suf₂ : List Y) : List (List X × List Y) :=
  match fsp, sp₂ with
  | some f, some c =>
      (List.range' (max (fpre.length + fsuf.length) (pre₂.length + suf₂.length))
          (max fpre.length pre₂.length + max fsuf.length suf₂.length + 2
            - max (fpre.length + fsuf.length) (pre₂.length + suf₂.length))).filterMap fun n =>
        match rowOfG fpre (some f) fsuf n, rowOfG pre₂ (some c) suf₂ n with
        | some fs, some us => some (fs, us)
        | _, _ => none
  | none, _ =>
      match rowOfG pre₂ sp₂ suf₂ (fpre.length + fsuf.length) with
      | some us => [(fpre ++ fsuf, us)]
      | none => []
  | some f, none =>
      match rowOfG fpre (some f) fsuf (pre₂.length + suf₂.length) with
      | some fs => [(fs, pre₂ ++ suf₂)]
      | none => []

/-- **A property of the aligned rows**: the test `p` holds for the two rows at each common length.
    A shape with no spread has one length, and a length that the other shape refuses has no test. -/
def alignedAll {X Y : Type} (p : List X → List Y → Bool) (fpre : List X) (fsp : Option X)
    (fsuf : List X) (pre₂ : List Y) (sp₂ : Option Y) (suf₂ : List Y) : Bool :=
  (alignedRows fpre fsp fsuf pre₂ sp₂ suf₂).all fun r => p r.1 r.2

/-- A row that a list shape assigns has a length of at least the prefix and the suffix. -/
theorem rowOfG_isSome_len' {α : Type} {pre suf : List α} {sp : Option α} {n : Nat} {r : List α}
    (h : rowOfG pre sp suf n = some r) : pre.length + suf.length ≤ n := by
  cases sp with
  | none =>
    rw [rowOfG_none_eq] at h
    split at h
    · omega
    · exact nomatch h
  | some c =>
    rw [rowOfG_some_eq] at h
    split at h
    · exact nomatch h
    · omega

variable {X Y : Type}

/-- A pair of aligned rows is a pair of rows at one common length. -/
theorem mem_alignedRows {pre suf : List X} {sp : Option X} {pre₂ suf₂ : List Y} {sp₂ : Option Y}
    {r : List X × List Y} (h : r ∈ alignedRows pre sp suf pre₂ sp₂ suf₂) :
    ∃ n, rowOfG pre sp suf n = some r.1 ∧ rowOfG pre₂ sp₂ suf₂ n = some r.2 := by
  unfold alignedRows at h
  split at h
  · obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp h
    split at hn
    · next h1 h2 => cases hn; exact ⟨n, h1, h2⟩
    · exact nomatch hn
  · split at h
    · next h2 => cases List.mem_singleton.mp h; exact ⟨_, by rw [rowOfG_none_eq, if_pos rfl], h2⟩
    · exact nomatch h
  · split at h
    · next h1 => cases List.mem_singleton.mp h; exact ⟨_, h1, by rw [rowOfG_none_eq, if_pos rfl]⟩
    · exact nomatch h

/-- **A test counts a repeated pair one time.** -/
def Once (p : List X → List Y → Bool) : Prop :=
  ∀ (A B : List X) (C D : List Y) x y k, A.length = C.length → B.length = D.length →
    p (A ++ List.replicate 1 x ++ B) (C ++ List.replicate 1 y ++ D) = true →
    p (A ++ List.replicate (k + 1) x ++ B) (C ++ List.replicate (k + 1) y ++ D) = true

/-- **One law for the aligned rows**: a test that counts a repeated pair one time holds on the aligned
    rows exactly where it holds on the two rows at each common length. -/
theorem alignedAll_iff {p : List X → List Y → Bool} (hp : Once p) {pre suf : List X} {sp : Option X}
    {pre₂ suf₂ : List Y} {sp₂ : Option Y} :
    alignedAll p pre sp suf pre₂ sp₂ suf₂ = true ↔
      ∀ n r r', rowOfG pre sp suf n = some r → rowOfG pre₂ sp₂ suf₂ n = some r' → p r r' = true := by
  refine ⟨fun h n r r' h1 h2 => ?_, fun h => List.all_eq_true.mpr fun r hr => ?_⟩
  · have hall : ∀ r r', (r, r') ∈ alignedRows pre sp suf pre₂ sp₂ suf₂ → p r r' = true :=
      fun r r' hm => List.all_eq_true.mp h (r, r') hm
    have hn₁ := rowOfG_isSome_len' h1
    have hn₂ := rowOfG_isSome_len' h2
    match sp, sp₂ with
    | none, _ =>
      rw [rowOfG_none_eq] at h1
      split at h1
      · next hn => cases h1; subst hn; exact hall _ _ (by simp [alignedRows, h2])
      · exact nomatch h1
    | some f, none =>
      rw [rowOfG_none_eq] at h2
      split at h2
      · next hn => cases h2; subst hn; exact hall _ _ (by simp [alignedRows, h1])
      · exact nomatch h2
    | some f, some c =>
      have key : ∀ m r r', m < max pre.length pre₂.length + max suf.length suf₂.length + 2 →
          rowOfG pre (some f) suf m = some r → rowOfG pre₂ (some c) suf₂ m = some r' → p r r' = true :=
        fun m r r' hm e1 e2 => hall _ _ (List.mem_filterMap.mpr ⟨m, List.mem_range'_1.mpr
          ⟨by have := rowOfG_isSome_len' e1; have := rowOfG_isSome_len' e2; omega,
            by have := rowOfG_isSome_len' e1; have := rowOfG_isSome_len' e2; omega⟩, by simp only [e1, e2]⟩)
      generalize hP : max pre.length pre₂.length = P at key
      generalize hS : max suf.length suf₂.length = S at key
      rcases Nat.lt_or_ge n (P + S + 2) with hlt | hge
      · exact key n r r' hlt h1 h2
      · obtain ⟨b₁, e₁⟩ := rowOfG_total (pre := pre) (suf := suf) (c := f) (n := P + S) (by omega)
        obtain ⟨b₂, e₂⟩ := rowOfG_total (pre := pre₂) (suf := suf₂) (c := c) (n := P + S) (by omega)
        obtain ⟨c₁, g₁⟩ := rowOfG_total (pre := pre) (suf := suf) (c := f) (n := P + S + 1) (by omega)
        obtain ⟨c₂, g₂⟩ := rowOfG_total (pre := pre₂) (suf := suf₂) (c := c) (n := P + S + 1) (by omega)
        have l₁ := rowOfG_length e₁
        have l₂ := rowOfG_length e₂
        have hk := key _ _ _ (by omega) g₁ g₂
        rw [rowOfG_respread (P := P) (S := S) (by omega) (by omega) (by omega) e₁ g₁,
          rowOfG_respread (P := P) (S := S) (by omega) (by omega) (by omega) e₂ g₂,
          show P + S + 1 - P - S = 1 by omega] at hk
        rw [rowOfG_respread (P := P) (S := S) (by omega) (by omega) (by omega) e₁ h1,
          rowOfG_respread (P := P) (S := S) (by omega) (by omega) (by omega) e₂ h2,
          show n - P - S = (n - P - S - 1) + 1 by omega]
        exact hp _ _ _ _ _ _ _ (by simp only [List.length_take]; omega) (by simp only [List.length_drop]; omega) hk
  · obtain ⟨n, h1, h2⟩ := mem_alignedRows hr
    exact h n _ _ h1 h2

/-- A test that fails on the aligned rows fails at one common length. -/
theorem alignedAll_false {p : List X → List Y → Bool} {pre suf : List X} {sp : Option X}
    {pre₂ suf₂ : List Y} {sp₂ : Option Y} (h : alignedAll p pre sp suf pre₂ sp₂ suf₂ = false) :
    ∃ n r r', rowOfG pre sp suf n = some r ∧ rowOfG pre₂ sp₂ suf₂ n = some r' ∧ p r r' = false := by
  obtain ⟨r, hr, hf⟩ := all_false h
  obtain ⟨n, h1, h2⟩ := mem_alignedRows hr
  exact ⟨n, _, _, h1, h2, hf⟩

/-- Break: a test that counts the length passes on the aligned rows and fails at a longer length. -/
theorem once_needed :
    alignedAll (fun (r : List Unit) (_ : List Unit) => decide (r.length ≤ 1)) [] (some ()) [] [] (some ()) [] = true ∧
    ∃ r, rowOfG ([] : List Unit) (some ()) [] 2 = some r ∧ decide (r.length ≤ 1) = false :=
  ⟨by decide, _, rfl, by decide⟩

/-- Two aligned rows of equal length fail `anyZipG` exactly where they fail at each place. -/
theorem anyZipG_false_iff : ∀ {fs : List (X → Bool)} {us : List X}, fs.length = us.length →
    (anyZipG fs us = false ↔ List.Forall₂ (fun f u => f u = false) fs us)
  | [], [], _ => ⟨fun _ => .nil, fun _ => rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | f :: fs, u :: us, h => by
    simp only [anyZipG, Bool.or_eq_false_iff, List.forall₂_cons, anyZipG_false_iff (Nat.succ.inj h)]

/-- Two aligned rows of equal length pass `allZipT` exactly where they pass at each place. -/
theorem allZipT_iff {T : X → Y → Bool} : ∀ {r : List X} {r' : List Y}, r.length = r'.length →
    (allZipT T r r' = true ↔ List.Forall₂ (fun x y => T x y = true) r r')
  | [], [], _ => ⟨fun _ => .nil, fun _ => rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: r, y :: r', h => by
    simp only [allZipT, Bool.and_eq_true, List.forall₂_cons, allZipT_iff (Nat.succ.inj h)]

/-- A relation at each place of two rows with a repeated pair is a relation at the three parts. -/
theorem forall₂_parts {R : X → Y → Prop} {A B : List X} {C D : List Y} {x : X} {y : Y} (k : Nat)
    (hA : A.length = C.length) :
    List.Forall₂ R (A ++ List.replicate (k + 1) x ++ B) (C ++ List.replicate (k + 1) y ++ D) ↔
      List.Forall₂ R A C ∧ R x y ∧ List.Forall₂ R B D := by
  constructor
  · intro h
    have h1 := List.forall₂_take A.length h
    have h2 := List.forall₂_drop A.length h
    rw [List.append_assoc, List.append_assoc] at h1 h2
    rw [List.take_left, hA, List.take_left] at h1
    rw [List.drop_left, hA, List.drop_left] at h2
    have h3 := List.forall₂_drop (k + 1) h2
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at h3
    exact ⟨h1, (List.forall₂_cons.mp h2).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact forall₂_append (forall₂_append h1 (forall₂_replicate h2 _)) h3

/-- The search for one passing place counts a repeated pair one time. -/
theorem once_any : Once (anyZipG (X := X)) := fun A B C D x y k hA hB h => by
  have e : ∀ k, (A ++ List.replicate (k + 1) x ++ B).length = (C ++ List.replicate (k + 1) y ++ D).length :=
    fun k => by simp [hA, hB]
  cases hc : anyZipG (A ++ List.replicate (k + 1) x ++ B) (C ++ List.replicate (k + 1) y ++ D) with
  | true => rfl
  | false =>
    have h' := (forall₂_parts 0 hA).mpr ((forall₂_parts k hA).mp ((anyZipG_false_iff (e k)).mp hc))
    exact nomatch h.symm.trans ((anyZipG_false_iff (e 0)).mpr h')

/-- The test of each place counts a repeated pair one time. -/
theorem once_all {T : X → Y → Bool} : Once (allZipT T) := fun A B C D x y k hA hB h => by
  have e : ∀ k, (A ++ List.replicate (k + 1) x ++ B).length = (C ++ List.replicate (k + 1) y ++ D).length :=
    fun k => by simp [hA, hB]
  exact (allZipT_iff (e k)).mpr ((forall₂_parts k hA).mpr ((forall₂_parts 0 hA).mp ((allZipT_iff (e 0)).mp h)))

/-- **Two list shapes agree at each common length**, where the test accepts each aligned pair of
    the rows. -/
theorem alignedAll_forall₂ {Ag : X → Y → Prop} {T : X → Y → Bool}
    (hT : ∀ x y, T x y = true → Ag x y) {pre suf : List X} {sp : Option X}
    {pre₂ suf₂ : List Y} {sp₂ : Option Y}
    (h : alignedAll (allZipT T) pre sp suf pre₂ sp₂ suf₂ = true) :
    ∀ n r₁ r₂, rowOfG pre sp suf n = some r₁ → rowOfG pre₂ sp₂ suf₂ n = some r₂ →
      List.Forall₂ Ag r₁ r₂ := fun n _ _ h1 h2 =>
  ((allZipT_iff ((rowOfG_length h1).trans (rowOfG_length h2).symm)).mp
    ((alignedAll_iff once_all).mp h n _ _ h1 h2)).imp fun _ _ => hT _ _

end Aligned

end Alg

end Calculus
