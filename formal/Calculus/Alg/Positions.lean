import Calculus.Alg.Lists
import Calculus.Alg.Rows

/-!
# The positional products, over any carriers

`tuple` and `list` pair each position of a row with its own codec before the traversal. The
codec row that a shape assigns to a row of `n` positions (`slots`, `slotsL`) depends on the
position alone, never on what stands there. The pairing (`alignL`) is then a `zip` with
that row, and the clauses of the codec laws run position by position over it. Each fact reads only the pair, so
each one takes the carrier `V` and the members `M` as parameters.
-/

namespace Calculus.Alg

variable {V M : Type} {member : V → M}

/-! #### The codec row a shape assigns -/

/-- The codec row for a row of `n` positions: the fixed head, then the tail codec as
    often as needed. `none` is the length mismatch that the pairing refuses on. -/
def slots : List (Codec V M) → Option (Codec V M) → Nat → Option (List (Codec V M))
  | [], _, 0 => some []
  | [], none, _ + 1 => none
  | [], some c, n + 1 => (slots [] (some c) n).map (c :: ·)
  | _ :: _, _, 0 => none
  | c :: cs, tail, n + 1 => (slots cs tail n).map (c :: ·)

theorem slots_length : ∀ (cs : List (Codec V M)) (tail : Option (Codec V M)) (n : Nat) (ds),
    slots cs tail n = some ds → ds.length = n
  | [], tail, 0, _, h => by cases tail <;> (simp [slots] at h; simp [← h])
  | [], some c, n + 1, ds, h => by
      obtain ⟨ds', h', rfl⟩ := Option.map_eq_some_iff.mp h
      simp [slots_length [] (some c) n ds' h']
  | c :: cs, tail, n + 1, ds, h => by
      obtain ⟨ds', h', rfl⟩ := Option.map_eq_some_iff.mp h
      simp [slots_length cs tail n ds' h']

/-! #### The clauses of the codec laws, position by position over the codec row -/

section Tuple
variable {cs : List (Codec V M)} {tail : Option (Codec V M)}

end Tuple

/-- The codec row a `list` shape assigns to `n` positions: the prefix positionally, the
    spread as often as the middle needs, then the suffix. `none` is the length the shape
    refuses, which is every `n` below `|suf|`, and every `n` that `slots` then refuses. -/
def slotsL (pre : List (Codec V M)) (spread : Option (Codec V M)) (suf : List (Codec V M))
    (n : Nat) :
    Option (List (Codec V M)) :=
  if n < suf.length then none
  else (slots pre spread (n - suf.length)).map (· ++ suf)

/-- The pairing for a `list`: the row zipped with the positions. -/
def alignL {α : Type} (pre : List (Codec V M)) (spread : Option (Codec V M))
    (suf : List (Codec V M))
    (xs : List α) : Option (List (Codec V M × α)) :=
  (slotsL pre spread suf xs.length).map (·.zip xs)

/-- A row the shape accepts has exactly the length asked of it. -/
theorem slotsL_length (pre : List (Codec V M)) (sp : Option (Codec V M))
    (suf : List (Codec V M)) (n : Nat)
    (ds) (h : slotsL pre sp suf n = some ds) : ds.length = n := by
  unfold slotsL at h
  split at h
  · exact absurd h (by simp)
  · next hlt =>
    obtain ⟨ds', h', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.length_append, slots_length pre sp (n - suf.length) ds' h']
    omega

/-- **The pivot for `alignL`**: which codec a
    position gets depends on the position alone, never on what stands there. -/
theorem alignL_eq_some {α : Type} {pre : List (Codec V M)} {sp : Option (Codec V M)}
    {suf : List (Codec V M)}
    {xs : List α} {ps} :
    alignL pre sp suf xs = some ps ↔
      ∃ ds, slotsL pre sp suf xs.length = some ds ∧ ds.length = xs.length ∧ ps = ds.zip xs := by
  unfold alignL
  constructor
  · intro h
    obtain ⟨ds, h', rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ds, h', slotsL_length _ _ _ _ _ h', rfl⟩
  · rintro ⟨ds, h', _, rfl⟩
    rw [h']; rfl

/-- …so any row of the same length aligns against the same codecs. -/
theorem alignL_of_slotsL {α : Type} {pre : List (Codec V M)} {sp : Option (Codec V M)}
    {suf : List (Codec V M)} {n ds} (h : slotsL pre sp suf n = some ds) {xs : List α}
    (hn : xs.length = n) : alignL pre sp suf xs = some (ds.zip xs) := by
  unfold alignL; rw [hn, h]; rfl

/-- No suffix is `tuple`'s row, on the nose. -/
theorem slotsL_nil_suf (pre : List (Codec V M)) (sp : Option (Codec V M)) (n : Nat) :
    slotsL pre sp [] n = slots pre sp n := by
  unfold slotsL
  simp

/-- A row the shape accepts splits at the suffix: `tuple`'s row for the positions before
    it, then the suffix itself. -/
theorem slotsL_split (pre : List (Codec V M)) (sp : Option (Codec V M))
    (suf : List (Codec V M)) (n : Nat)
    (ds) (h : slotsL pre sp suf n = some ds) :
    ∃ dsF, slots pre sp (n - suf.length) = some dsF ∧ ds = dsF ++ suf
        ∧ dsF.length = n - suf.length ∧ suf.length ≤ n := by
  unfold slotsL at h
  split at h
  · exact absurd h (by simp)
  · next hlt =>
    obtain ⟨dsF, h', rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨dsF, h', rfl, slots_length _ _ _ _ h', by omega⟩



section ListShape
variable {pre : List (Codec V M)} {sp : Option (Codec V M)} {suf : List (Codec V M)}

end ListShape

/-- A spread alone assigns the same codec to every position. -/
theorem slots_spread (c : Codec V M) : ∀ n : Nat, slots [] (some c) n = some (List.replicate n c)
  | 0 => rfl
  | n + 1 => by rw [slots, slots_spread c n]; rfl

/-! ## Related shapes -/

/-- The slots of a prefix and a spread are the row that the shape with no suffix assigns. -/
theorem slots_eq_rowOfG {V M : Type} : ∀ (pre : List (Codec V M)) (sp : Option (Codec V M)) (m : Nat),
    slots pre sp m = rowOfG pre sp [] m
  | [], none, 0 => rfl
  | [], none, _ + 1 => rfl
  | [], some c, 0 => rfl
  | [], some c, m + 1 => by
      rw [slots, slots_eq_rowOfG [] (some c) m]
      simp only [rowOfG, List.length_nil, List.append_nil, List.nil_append, Nat.add_zero]
      rw [if_neg (by omega), if_neg (by omega)]
      simp [List.replicate_succ]
  | _ :: _, none, 0 => rfl
  | _ :: _, some _, 0 => rfl
  | c :: cs, sp, m + 1 => by
      rw [slots, slots_eq_rowOfG cs sp m]
      cases sp with
      | none =>
        simp only [rowOfG, List.length_cons, List.length_nil, List.append_nil, Nat.add_zero]
        rcases Nat.decEq m cs.length with h | h
        · rw [if_neg h, if_neg (by omega)]; rfl
        · rw [if_pos h, if_pos (by omega)]; rfl
      | some d =>
        simp only [rowOfG, List.length_cons, List.length_nil, List.append_nil, Nat.add_zero]
        rcases Nat.lt_or_ge m cs.length with h | h
        · rw [if_pos h, if_pos (by omega)]; rfl
        · rw [if_neg (by omega), if_neg (by omega)]
          simp only [Option.map_some, List.cons_append, Option.some.injEq, List.cons.injEq, true_and]
          congr 2
          omega

/-- The row of `slotsL` is the row of the shape. -/
theorem slotsL_eq_rowOfG {V M : Type} (pre : List (Codec V M)) (sp : Option (Codec V M))
    (suf : List (Codec V M)) (n : Nat) : slotsL pre sp suf n = rowOfG pre sp suf n := by
  unfold slotsL
  rw [slots_eq_rowOfG]
  cases sp with
  | none =>
    simp only [rowOfG, List.length_nil, Nat.add_zero, List.append_nil]
    split
    · rw [if_neg (by omega)]
    · split
      · next h => rw [if_pos (by omega)]; rfl
      · next h => rw [if_neg (by omega)]; rfl
  | some c =>
    simp only [rowOfG, List.length_nil, Nat.add_zero, List.append_nil]
    split
    · rw [if_pos (by omega)]
    · split
      · next h => rw [if_pos (by omega)]; rfl
      · next h =>
        rw [if_neg (by omega)]
        simp only [Option.map_some, List.append_assoc, Option.some.injEq]
        rw [show n - suf.length - pre.length - 0 = n - pre.length - suf.length by omega]

end Calculus.Alg
