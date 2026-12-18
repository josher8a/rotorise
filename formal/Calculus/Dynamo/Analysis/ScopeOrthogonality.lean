import Calculus.Dynamo.Lang.ScopeSound

/-!
# Orthogonality of closed codecs: separation

A union of closed codecs owes the agreement of its meanings at each orientation, which makes the
union their join. Two separated options agree (`Closed.pagree_of_separated`), and pairwise
separation bounds the options that admit one input at one (`Closed.admitsAtMostOne_of_separated`).

`Closed.Separates` reads the write domain and the read row of each meaning. The meaning holds the
two domains, so the separation needs no second description of a term.
-/

namespace Calculus

variable {α : Table}

/-- Two members that both meet `P`, in a list where no related pair both meets `P`, are one. -/
theorem eq_of_pairwise_excl {α : Type} {P : α → Prop} {R : α → α → Prop}
    (hR : ∀ x y, R x y → P x → P y → False) :
    ∀ {l : List α}, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, P x → P y → x = y
  | [], _, _, hx, _, _, _, _ => nomatch hx
  | h :: tl, hp, x, hx, y, hy, px, py => by
    have hp' := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hR _ _ (hp'.1 y hy') px py).elim
    · exact (hR _ _ (hp'.1 x hx') py px).elim
    · exact eq_of_pairwise_excl hR hp'.2 x hx' y hy' px py

variable (α) in
/-- **What the discharger consumes**: no value is in the write domain of both meanings, and no
    attribute is in the read row of both. -/
def Closed.Separates (x y : Closed) : Prop :=
  (∀ v, ((x.meaning α).e v).isSome = true → ¬ ((y.meaning α).e v).isSome = true) ∧
    (∀ a, x.AdmA α a = true → ¬ y.AdmA α a = true)

variable (α) in
/-- **The whole premise the discharger takes**: every pair of options separated. -/
def Closed.Separated (opts : List Closed) : Prop := List.Pairwise (Closed.Separates α) opts

/-- **Pairwise separation bounds the admitters at one**, over the meanings of closed codecs. -/
theorem Closed.admitsAtMostOne_of_separated {opts : List Closed} (h : Closed.Separated α opts) :
    AdmitsAtMostOne (opts.map (Closed.meaning α)) := by
  constructor
  · intro v
    rw [List.filter_map, List.length_map]
    refine length_le_one_of_pairwise_false (List.Pairwise.imp_of_mem ?_
      (List.Pairwise.filter _ (h.imp fun hs => hs.1 v)))
    intro x y hx hy hxy
    exact hxy (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2
  · intro a
    rw [List.filter_map, List.length_map]
    refine length_le_one_of_pairwise_false (List.Pairwise.imp_of_mem ?_
      (List.Pairwise.filter _ (h.imp fun hs => hs.2 a)))
    intro x y hx hy hxy
    exact hxy (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2

/-- **Pairwise separation gives the obligation of a union**: the meanings agree at each
    orientation, because no input reaches two options. -/
theorem Closed.pagree_of_separated {opts : List Closed} (h : Closed.Separated α opts) :
    ∀ o, Alg.PAgree o (opts.map (Closed.meaning α)) := by
  intro o c hc d hd x y z hy hz
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
  have hst : s = t := by
    revert hy hz
    refine Alg.Orient.both (P := fun o => (s.meaning α).f o x = some y →
      (t.meaning α).f o x = some z → s = t) (fun hy hz => ?_) (fun hy hz => ?_) o
    · exact eq_of_pairwise_excl (P := fun u => ((u.meaning α).e x).isSome = true)
        (fun _ _ hxy px py => hxy.1 x px py) h s hs t ht
        (by rw [show (s.meaning α).e x = some y from hy]; rfl)
        (by rw [show (t.meaning α).e x = some z from hz]; rfl)
    · exact eq_of_pairwise_excl (P := fun u => u.AdmA α x = true)
        (fun _ _ hxy px py => hxy.2 x px py) h s hs t ht
        (by rw [Closed.AdmA_eq_isSome, show (s.meaning α).p x = some y from hy]; rfl)
        (by rw [Closed.AdmA_eq_isSome, show (t.meaning α).p x = some z from hz]; rfl)
  subst hst; rw [hy] at hz; exact Option.some.inj hz

/-- **The empty closed codec moves nothing**, at either orientation. -/
theorem Closed.never_f (o : Alg.Orient) (v : Value) :
    ((Closed.one .never).meaning α).f o v = none :=
  Closed.one_fix α .never o v

/-- **An empty option agrees with every option** at each orientation: the empty closed codec
    moves nothing. -/
theorem Closed.agree_never_left (o : Alg.Orient) (c : Codec) :
    Alg.Agree o ((Closed.one .never).meaning α) c :=
  fun x _ _ hy _ => nomatch (Closed.never_f o x).symm.trans hy

/-- …and on the other side. -/
theorem Closed.agree_never_right (o : Alg.Orient) (c : Codec) :
    Alg.Agree o c ((Closed.one .never).meaning α) :=
  fun x _ _ _ hz => nomatch (Closed.never_f o x).symm.trans hz

/-- **A union with an empty option meets its obligation**, whatever the other option is. -/
theorem Closed.pagree_never_right (x : Closed) :
    ∀ o, Alg.PAgree o ([x, Closed.one .never].map (Closed.meaning α)) := fun o =>
  Alg.pagree_pair (Alg.agree_self o _) (Closed.agree_never_right o _) (Closed.agree_never_left o _)
    (Alg.agree_self o _)

/-- …and with the empty option first. -/
theorem Closed.pagree_never_left (x : Closed) :
    ∀ o, Alg.PAgree o ([Closed.one .never, x].map (Closed.meaning α)) := fun o =>
  Alg.pagree_pair (Alg.agree_self o _) (Closed.agree_never_left o _) (Closed.agree_never_right o _)
    (Alg.agree_self o _)

end Calculus
