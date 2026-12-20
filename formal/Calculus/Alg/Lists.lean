import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Basic
import Calculus.Alg.Combinators

/-!
# The list plumbing and the carried products, over any carriers

The traversal of a list, its laws, and the `filter` facts that the sum proofs consume. None of
them reads a codec. The codec carried by a prism, `carriedCodec`, reads only the prism laws,
the payload map and the member. So it takes the carrier `V` and the members `M` as parameters.

The bar for adding a list fact here is that mathlib lacks the fact, or states it in a shape the
use sites cannot consume.
-/

namespace List

/-- …and for every member of the left-hand one. -/
theorem Forall₂.mem_left {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Forall₂ R xs ys → ∀ {x}, x ∈ xs → ∃ y ∈ ys, R x y
  | _, _, .cons hxy hxs, _, hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨_, List.mem_cons_self, hxy⟩
      · obtain ⟨y, hy, hR⟩ := hxs.mem_left hx'
        exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

end List

namespace Calculus.Alg

/-! ## Traversal — the Lemma, clause by clause

This section **is** the Lemma (traversal), which five rules — `array`, `tuple`, `record`,
`object`, `set` — are instantiations of.

> *Let a step be an entrywise pair between the entries of two lists, and lift it entrywise —
> defined where every entry is, positions preserved. If the step satisfies a law pointwise,
> the lift satisfies it listwise.*

| clause | here | how |
| --- | --- | --- |
| the lift itself, positions preserved | `traverse_eq_some` | the pivot: a successful traversal **is** `Forall₂ (f · = some ·)`, which is positional by construction |
| defined where every entry is | `traverse_isSome_of_all` | no partner list — only that every entry is writable |
| "lengths survive" | `traverse_length` | one direction | -/

/-- A list traversed by an entrywise partial function: all-or-nothing. -/
def traverse {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, traverse f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

section Traverse
variable {α β γ : Type} {f : α → Option β} {g : β → Option α}

@[simp] theorem traverse_nil : traverse f [] = some [] := rfl

/-- `traverse` of `some` is `some`: the identity, element by element. -/
theorem traverse_some : ∀ xs : List α, traverse some xs = some xs
  | [] => rfl
  | x :: xs => by simp only [traverse, traverse_some xs]

/-- The `cons` step in `Option`'s monad, which is the form `simp` can reason with. -/
theorem traverse_cons {x : α} {xs : List α} :
    traverse f (x :: xs) = (f x).bind fun y => (traverse f xs).map (y :: ·) := by
  simp only [traverse]; cases f x <;> cases traverse f xs <;> rfl

/-- **The pivot** (Lemma (traversal): the lift, positions preserved). A traversal
    succeeds exactly when the entrywise function relates the two lists position by position.
    Everything below is a corollary of this and mathlib's `Forall₂` API. -/
theorem traverse_eq_some {xs : List α} {ys : List β} :
    traverse f xs = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eq_comm]
  | cons x xs ih => cases ys with
    | nil => simp [traverse_cons, Option.bind_eq_some_iff, ih]
    | cons y ys => simp [traverse_cons, Option.bind_eq_some_iff, ih, List.forall₂_cons]

/-- Lemma (traversal): "lengths survive". -/
theorem traverse_length :
    ∀ (xs : List α) (ys : List β), traverse f xs = some ys → xs.length = ys.length :=
  fun _ _ ht => (traverse_eq_some.mp ht).length_eq

/-- A traversal of two parts is defined exactly where both parts are. `list`'s alignment
    splits at the suffix, so the two halves are traversed independently. -/
theorem traverse_append_isSome :
    ∀ (xs ys : List α),
      (traverse f (xs ++ ys)).isSome = ((traverse f xs).isSome && (traverse f ys).isSome)
  | [], ys => by simp
  | x :: xs, ys => by
      simp only [List.cons_append, traverse_cons]
      rw [show (traverse f (xs ++ ys)) = (traverse f (xs ++ ys)) from rfl]
      cases hx : f x <;> simp [traverse_append_isSome xs ys]

/-- **The relator law along a row of indices**: where each `R d` relates `P` to `P'` inside the
    converse of `S d`, the lift of `R` at `ds.zip xs` lies inside the converse of the lift of `S` at
    `ds.zip ys`. A row of codecs is the index of the zip laws. -/
theorem row_flip {ι : Type} {R : ι → α → β → Prop} {S : ι → β → α → Prop} {Q : ι → Prop}
    {P : α → Prop} {P' : β → Prop} (h : ∀ d, Q d → ∀ x y, P x → R d x y → P' y → S d y x) :
    ∀ (ds : List ι) (xs : List α) (ys : List β), (∀ d ∈ ds, Q d) → (∀ x ∈ xs, P x) →
      (∀ y ∈ ys, P' y) → ds.length = xs.length →
      List.Forall₂ (fun p y => R p.1 p.2 y) (ds.zip xs) ys →
      List.Forall₂ (fun p x => S p.1 p.2 x) (ds.zip ys) xs
  | [], [], [], _, _, _, _, _ => .nil
  | d :: ds, x :: xs, y :: ys, hq, hx, hy, hl, .cons h1 h2 =>
    .cons (h d (hq d (by simp)) x y (hx x (by simp)) h1 (hy y (by simp)))
      (row_flip h ds xs ys (fun c hc => hq c (by simp [hc])) (fun a ha => hx a (by simp [ha]))
        (fun b hb => hy b (by simp [hb])) (by simpa using hl) h2)
  | [], _ :: _, _, _, _, _, hl, _ => nomatch hl
  | _ :: _, [], _, _, _, _, hl, _ => nomatch hl
  | _ :: _, _ :: _, [], _, _, _, _, h => nomatch h

/-- Lemma (traversal): "defined where every entry is". Definedness needs no partner
    list — only that every entry is writable. -/
theorem traverse_isSome_of_all {xs : List α} (h : ∀ x ∈ xs, (f x).isSome) :
    (traverse f xs).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
      obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (ih fun z hz => h z (by simp [hz]))
      simp [traverse_cons, hy, hys]

/-- A property of the inputs, established entrywise — a traversal only succeeds on a list
    whose every entry the function accepted. -/
theorem traverse_mem_input {P : α → Prop} (hP : ∀ x y, f x = some y → P x) {xs ys}
    (h : traverse f xs = some ys) : ∀ x ∈ xs, P x :=
  fun _ hx => let ⟨_, _, hf⟩ := (traverse_eq_some.mp h).mem_left hx; hP _ _ hf

/-- A traversal of a zip succeeds where each entry accepts the datum at its position. -/
theorem traverse_zip_isSome {F : γ × α → Option β} {cs : List γ} {xs : List α}
    (h : List.Forall₂ (fun c x => (F (c, x)).isSome) cs xs) : (traverse F (cs.zip xs)).isSome :=
  traverse_isSome_of_all fun _ hp => (List.forall₂_iff_zip.mp h).2 hp

/-- A traversal of a zip of two lists of one length succeeds only where each entry accepts the
    datum at its position. -/
theorem forall₂_of_traverse_zip {F : γ × α → Option β} {cs : List γ} {xs : List α}
    (hl : cs.length = xs.length) (h : (traverse F (cs.zip xs)).isSome) :
    List.Forall₂ (fun c x => (F (c, x)).isSome) cs xs :=
  let ⟨_, hys⟩ := Option.isSome_iff_exists.mp h
  List.forall₂_iff_zip.mpr ⟨hl, fun hp =>
    traverse_mem_input (P := fun p => (F p).isSome) (fun _ _ hy => by simp [hy]) hys _ hp⟩

end Traverse

/-- A property of each image under `g` holds at each element of `x?.map g`. A uniform tail is
    carried by `Option.map`. -/
theorem forall_mem_map_option {α β : Type} {x? : Option α} {g : α → β} {P : β → Prop}
    (h : ∀ x ∈ x?, P (g x)) : ∀ y ∈ x?.map g, P y := by
  cases x? <;> simp_all


variable {V M : Type} {member : V → M}

/-! ### A codec carried by a prism

The shape underneath every product of the term language. A payload map works on *payloads* — lists of
entries, mostly — at each orientation, and one prism says which constructor holds them. The codec
laws split cleanly along that seam: the prism is discharged once, here, and each construction
is left with only its payload map's own inverse law and agreement.

A ground codec is not carried: it is the identity on one fiber (`fiberCodec`).
The products below are `tuple` (a pairing of positions, then a traversal) and `object` (a guard, a filter, then a
traversal).

`set` is the one product that is *not* an instance, and for a reason worth stating: its
attribute side is a choice among three wire sets, not one constructor. It is argued on
its own below. -/

/-- **A codec carried by a prism.** `P` is the held set's condition on the payload, and `F o`
    is the payload map at the orientation `o`. -/
def carriedCodec {γ : Type} (s : Summand γ V M member) (P : γ → Prop)
    (F : Orient → γ → Option γ) : Codec V M where
  T v := ∃ x, v = s.p.into x ∧ P x
  μ := some s.μ
  f o v := ((s.p.out v).bind (F o)).map s.p.into

section Carried
variable {γ : Type} {s : Summand γ V M member} {P : γ → Prop} {F : Orient → γ → Option γ}

/-- What it sends at an orientation: only a datum the prism matches, and only what `F o`
    accepts. -/
theorem carried_f {o : Orient} {v a} :
    (carriedCodec s P F).f o v = some a ↔
      ∃ x y, s.p.out v = some x ∧ F o x = some y ∧ a = s.p.into y := by
  simp [carriedCodec, Option.bind_eq_some_iff, Option.map_eq_some_iff, eq_comm (a := a)]

/-- What it writes. -/
theorem carried_e {v a} :
    (carriedCodec s P F).e v = some a ↔
      ∃ x y, s.p.out v = some x ∧ F .host x = some y ∧ a = s.p.into y := carried_f

/-- What it reads. -/
theorem carried_p {a v} :
    (carriedCodec s P F).p a = some v ↔
      ∃ y x, s.p.out a = some y ∧ F .dual y = some x ∧ v = s.p.into x := carried_f

/-- **The codec laws are the payload map's own**: `F o` inverted by `F o.op`. The summand contributes
    its two prism laws and the member that it stamps. -/
theorem lawful_carried
    (hinv : ∀ o x y, F o x = some y → F o.op y = some x) :
    Lawful member (carriedCodec s P F) where
  inv {o _ _} h := by
    obtain ⟨x, y, hv, hx, rfl⟩ := carried_f.mp h
    exact carried_f.mpr ⟨y, x, s.p.out_into y, hinv o x y hx, s.p.into_out hv⟩
  writes := by
    intro μ hμ' t a he
    obtain ⟨_, y, _, _, rfl⟩ := carried_e.mp he
    exact (s.hμ y).trans (Option.some.inj hμ')

/-- A carried codec reads back its write where the read map inverts the write map. -/
theorem carried_retract (hret : ∀ x y, F .host x = some y → F .dual y = some x) {t a : V}
    (he : (carriedCodec s P F).e t = some a) : (carriedCodec s P F).p a = some t := by
  obtain ⟨x, y, hv, hx, rfl⟩ := carried_e.mp he
  exact carried_p.mpr ⟨y, x, s.p.out_into y, hret x y hx, s.p.into_out hv⟩

/-- A carried codec writes values of the member that its summand stamps. -/
theorem carried_writes {μ : M} (hμ : (carriedCodec s P F).μ = some μ) {t a : V}
    (he : (carriedCodec s P F).e t = some a) : member a = μ := by
  obtain ⟨_, y, _, _, rfl⟩ := carried_e.mp he
  exact (s.hμ y).trans (Option.some.inj hμ)

/-- **The square of a carried codec**: a carried codec migrates as its payload map, read then
    written, conjugated by the prism. -/
theorem mig_carried (a : V) :
    (carriedCodec s P F).mig a =
      ((s.p.out a).bind fun y => (F .dual y).bind (F .host)).map s.p.into := by
  simp only [Codec.mig, Codec.p, Codec.e, carriedCodec]
  cases s.p.out a with
  | none => rfl
  | some y =>
    simp only [Option.bind_some]
    cases F .dual y <;> simp [s.p.out_into]

/-- **A carried codec keeps the member**: it reads and writes attributes of its summand only, and
    the summand stamps one member. -/
theorem MigKeeps.carried_member (m : M) : MigKeeps (carriedCodec s P F) (member · = m) :=
  fun hq hm => by
    obtain ⟨t, hp, he⟩ := Codec.mig_eq_some.mp hm
    obtain ⟨_, y, _, _, rfl⟩ := carried_e.mp he
    obtain ⟨x, _, hx, _, _⟩ := carried_p.mp hp
    exact (s.hμ y).trans ((Summand.member_of_out (by rw [hx]; rfl)).symm.trans hq)

/-- **A carried codec writes values of its summand's member only**: it writes only a value that
    the prism of the summand matches. -/
theorem carriedCodec_e_member {v : V} (h : ((carriedCodec s P F).e v).isSome = true) :
    member v = s.μ := by
  apply Summand.member_of_out
  rcases (s.p.out v).eq_none_or_eq_some with hn | ⟨y, hy⟩
  · simp [carriedCodec, Codec.e, hn] at h
  · rw [hy]; rfl

end Carried

end Calculus.Alg
