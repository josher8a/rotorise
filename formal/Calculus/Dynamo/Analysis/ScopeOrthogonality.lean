import Calculus.Dynamo.Lang.ScopeSound

/-!
# Orthogonality of closed codecs: separation

A union of closed codecs owes the agreement of its meanings at each orientation, which makes the
union their join. Pairwise separation bounds the options that admit one input at one (`Closed.admitsAtMostOne_of_separated`).

`Closed.Separates` reads the write domain and the read row of each meaning. The meaning holds the
two domains, so the separation needs no second description of a term.
-/

namespace Calculus

variable {α : Table}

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

end Calculus
