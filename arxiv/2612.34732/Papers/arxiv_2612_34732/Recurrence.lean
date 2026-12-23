/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Khaziev, "A Sharp Bound on the
   Palindromic Length of Factors and Binary Extremal Words", arXiv:2612.34732 (v1),
   https://arxiv.org/abs/2612.34732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_34732.Main

/-!
# The last-block recurrence (Eq. (1)) and a verified evaluator

Choosing the last block of an optimal palindromic factorization gives the recurrence (1):
`PL(ε) = 0` and, for a nonempty word `w`,
`PL(w) = 1 + min { PL(w[0:|w|-ℓ]) : 1 ≤ ℓ ≤ |w|, w[|w|-ℓ:] is a palindrome }`
(`PL_eq_one_add_min` for finite words, `PL_pre_eq_one_add_min` for prefixes of infinite
words). The paper uses it to check the entries of Tables 1 and 2.

To check those entries in Lean we implement the recurrence as a computable function `table`
and prove `table_eq`: `table w` is the list `[PL(w[0:0]), …, PL(w[0:|w|])]`. Concrete
values are then obtained with `decide +kernel`, checked by the kernel.
-/

public section

namespace Papers.arxiv_2612_34732

variable {α : Type*}

/-- A palindromic suffix gives an upper bound: `PL(w) ≤ 1 + PL(w[0:k])` if `w[k:]` is a
palindrome. -/
theorem PL_le_one_add_PL_take {w : List α} {k : ℕ} (hk : (w.drop k).Palindrome) :
    PL w ≤ 1 + PL (w.take k) := by
  have h1 := PL_append_le (w.take k) (w.drop k)
  have h2 := PL_le_one_of_palindrome hk
  rw [List.take_append_drop] at h1
  omega

/-- The last block of an optimal factorization: a nonempty word `w` has a nonempty
palindromic suffix `w[k:]` (`k < |w|`) with `PL(w) = 1 + PL(w[0:k])`. -/
theorem exists_PL_eq_one_add_PL_take {w : List α} (hw : w ≠ []) :
    ∃ k < w.length, (w.drop k).Palindrome ∧ PL w = 1 + PL (w.take k) := by
  obtain ⟨ps, ⟨hflat, hps⟩, hlen⟩ := exists_isPalFactorization_length_eq_PL w
  rcases List.eq_nil_or_concat ps with rfl | ⟨init, p, rfl⟩
  · exact absurd (hflat.symm.trans List.flatten_nil) hw
  rw [List.concat_eq_append] at hflat hps hlen
  obtain ⟨hpne, hp⟩ := hps p (List.mem_append_right init (List.mem_singleton_self p))
  rw [List.flatten_concat] at hflat
  subst hflat
  have hk : (init.flatten ++ p).take init.flatten.length = init.flatten := List.take_left
  have hd : (init.flatten ++ p).drop init.flatten.length = p := List.drop_left
  refine ⟨init.flatten.length, ?_, by rw [hd]; exact hp, ?_⟩
  · rw [List.length_append]
    have := List.length_pos_iff.mpr hpne
    omega
  · have h1 := PL_le_one_add_PL_take (w := init.flatten ++ p) (k := init.flatten.length)
      (by rw [hd]; exact hp)
    have h2 : PL init.flatten ≤ init.length :=
      PL_le_length_of ⟨rfl, fun r hr => hps r (List.mem_append_left [p] hr)⟩
    rw [hk] at h1 ⊢
    rw [List.length_append, List.length_singleton] at hlen
    omega

/-- **Eq. (1)** for finite words: for `w ≠ ε`, `PL(w)` is the least value of
`1 + PL(w[0:|w|-ℓ])` over the lengths `ℓ ≥ 1` of the palindromic suffixes of `w`. -/
theorem PL_eq_one_add_min {w : List α} (hw : w ≠ []) :
    IsLeast {x | ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ w.length ∧ (w.drop (w.length - ℓ)).Palindrome ∧
      x = 1 + PL (w.take (w.length - ℓ))} (PL w) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk, hpal, heq⟩ := exists_PL_eq_one_add_PL_take hw
    refine ⟨w.length - k, by omega, by omega, ?_, ?_⟩ <;> rw [Nat.sub_sub_self hk.le]
    · exact hpal
    · exact heq
  · rintro x ⟨ℓ, -, -, hpal, rfl⟩
    exact PL_le_one_add_PL_take hpal

/-- The set `L(j)` of lengths of the nonempty palindromic suffixes of the prefix `u[0:j]` of
an infinite word (the paper's `L_s(j)` for `u = s^ω`). -/
@[expose] def Lpre (u : ℕ → α) (j : ℕ) : Set ℕ :=
  {ℓ | 1 ≤ ℓ ∧ ℓ ≤ j ∧ (fac u (j - ℓ) j).Palindrome}

/-- **Eq. (1)** for prefixes of an infinite word: `PL(u[0:0]) = 0` and, for `j ≥ 1`,
`PL(u[0:j]) = 1 + min_{ℓ ∈ L(j)} PL(u[0:j-ℓ])`. -/
theorem PL_pre_eq_one_add_min (u : ℕ → α) :
    PL (pre u 0) = 0 ∧
      ∀ j, 1 ≤ j → IsLeast ((fun ℓ => 1 + PL (pre u (j - ℓ))) '' Lpre u j) (PL (pre u j)) := by
  refine ⟨by rw [pre, List.range_zero, List.map_nil, PL_nil], fun j hj => ?_⟩
  have hne : pre u j ≠ [] := List.ne_nil_of_length_pos (by rw [length_pre]; omega)
  obtain ⟨⟨ℓ, h1, h2, hpal, hx⟩, -⟩ := PL_eq_one_add_min hne
  rw [length_pre] at h2 hpal hx
  rw [drop_pre] at hpal
  rw [take_pre u (Nat.sub_le j ℓ)] at hx
  refine ⟨⟨ℓ, ⟨h1, h2, hpal⟩, hx.symm⟩, ?_⟩
  rintro x ⟨m, ⟨-, -, hmpal⟩, rfl⟩
  have := PL_le_one_add_PL_take (w := pre u j) (k := j - m) (by rw [drop_pre]; exact hmpal)
  rwa [take_pre u (Nat.sub_le j m)] at this

/-! ### A verified evaluator for Eq. (1) -/

section Evaluator

variable [DecidableEq α]

/-- `min_{k ∈ ks} T[k]`, with default `d` for the empty list. -/
@[expose] def minAt (T : List ℕ) (d : ℕ) : List ℕ → ℕ
  | [] => d
  | k :: ks => min (T.getD k 0) (minAt T d ks)

/-- The cut points `k < |w|` such that `w[k:]` is a (nonempty) palindrome. -/
@[expose] def palCuts (w : List α) : List ℕ :=
  (List.range w.length).filter fun k => decide (w.drop k).Palindrome

/-- One step of Eq. (1): `1 + min_{k} T[k]` over the palindromic cut points of `w`, where
`T[k]` is meant to be `PL(w[0:k])`. -/
@[expose] def stepVal (w : List α) (T : List ℕ) : ℕ :=
  1 + minAt T w.length (palCuts w)

/-- Extend the word by one letter and the table by one entry. -/
@[expose] def tableStep : List α × List ℕ → α → List α × List ℕ
  | (p, T), a => (p ++ [a], T ++ [stepVal (p ++ [a]) T])

/-- `table w = [PL(w[0:0]), PL(w[0:1]), …, PL(w[0:|w|])]` (see `table_eq`). -/
@[expose] def table (w : List α) : List ℕ :=
  match w.foldl tableStep ([], [0]) with
  | (_, T) => T

theorem minAt_le (T : List ℕ) (d : ℕ) {ks : List ℕ} {k : ℕ} (hk : k ∈ ks) :
    minAt T d ks ≤ T.getD k 0 := by
  induction ks with
  | nil => exact absurd hk List.not_mem_nil
  | cons a ks ih =>
    rw [minAt]
    rcases List.mem_cons.mp hk with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (ih h)

theorem minAt_eq (T : List ℕ) (d : ℕ) (ks : List ℕ) :
    minAt T d ks = d ∨ ∃ k ∈ ks, minAt T d ks = T.getD k 0 := by
  induction ks with
  | nil => exact Or.inl rfl
  | cons a ks ih =>
    rw [minAt]
    rcases Nat.le_total (T.getD a 0) (minAt T d ks) with h | h
    · exact Or.inr ⟨a, List.mem_cons_self, Nat.min_eq_left h⟩
    · rw [Nat.min_eq_right h]
      rcases ih with h' | ⟨k, hk, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨k, List.mem_cons_of_mem a hk, h'⟩

theorem mem_palCuts {w : List α} {k : ℕ} :
    k ∈ palCuts w ↔ k < w.length ∧ (w.drop k).Palindrome := by
  rw [palCuts, List.mem_filter, List.mem_range, decide_eq_true_iff]

/-- Correctness of one step: if `T[k] = PL(w[0:k])` for all `k < |w|`, then
`stepVal w T = PL(w)`. -/
theorem stepVal_eq {w : List α} (hw : w ≠ []) {T : List ℕ}
    (hT : ∀ k < w.length, T.getD k 0 = PL (w.take k)) : stepVal w T = PL w := by
  obtain ⟨k, hk, hpal, heq⟩ := exists_PL_eq_one_add_PL_take hw
  have hle := minAt_le T w.length (mem_palCuts.mpr ⟨hk, hpal⟩)
  rw [hT k hk] at hle
  rw [stepVal]
  rcases minAt_eq T w.length (palCuts w) with h | ⟨k', hk', h⟩
  · have := PL_le_length w
    omega
  · obtain ⟨hk'1, hk'2⟩ := mem_palCuts.mp hk'
    have h2 := hT k' hk'1
    have := PL_le_one_add_PL_take hk'2
    omega

theorem foldl_tableStep (w : List α) :
    w.foldl tableStep ([], [0]) =
      (w, (List.range (w.length + 1)).map fun j => PL (w.take j)) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    have hA : ((List.range (w.length + 1)).map fun j => PL (w.take j)) =
        (List.range (w.length + 1)).map fun j => PL ((w ++ [a]).take j) :=
      List.map_congr_left fun j hj => by
        rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp (List.mem_range.mp hj))]
    have hx : stepVal (w ++ [a]) ((List.range (w.length + 1)).map fun j => PL (w.take j)) =
        PL ((w ++ [a]).take (w.length + 1)) := by
      rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton])]
      refine stepVal_eq (List.concat_ne_nil a w) fun k hk => ?_
      rw [List.length_append, List.length_singleton] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
        Option.map_some, Option.getD_some,
        List.take_append_of_le_length (Nat.lt_succ_iff.mp hk)]
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, tableStep, hx, hA,
      List.length_append, List.length_singleton, List.range_succ (n := w.length + 1),
      List.map_append, List.map_singleton]

/-- `table w` lists the palindromic lengths of all prefixes of `w`. -/
theorem table_eq (w : List α) :
    table w = (List.range (w.length + 1)).map fun j => PL (w.take j) := by
  rw [table, foldl_tableStep]

/-- Reading a value off the table. -/
theorem PL_take_eq_of_table {w : List α} {L : List ℕ} (h : table w = L) {j : ℕ}
    (hj : j ≤ w.length) : PL (w.take j) = L.getD j 0 := by
  rw [← h, table_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hj), Option.map_some, Option.getD_some]

theorem PL_eq_of_table {w : List α} {L : List ℕ} (h : table w = L) :
    PL w = L.getD w.length 0 := by
  rw [← PL_take_eq_of_table h le_rfl, List.take_length]

theorem P_le_of_table {w : List α} {L : List ℕ} {x : ℕ} (h : table w = L)
    (hL : ∀ y ∈ L, y ≤ x) : P w ≤ x := by
  refine P_le_iff.mpr fun j hj => ?_
  rw [PL_take_eq_of_table h hj]
  have hlen : j < L.length := by rw [← h, table_eq, List.length_map, List.length_range]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  exact hL _ (List.getElem_mem hlen)

theorem Pminus_le_of_table {w : List α} {L : List ℕ} {x : ℕ} (h : table w = L)
    (hL : ∀ y ∈ L.dropLast, y ≤ x) : Pminus w ≤ x := by
  refine Pminus_le_iff.mpr fun j hj => ?_
  rw [PL_take_eq_of_table h hj.le]
  have hlen : j < L.dropLast.length := by
    rw [List.length_dropLast, ← h, table_eq, List.length_map, List.length_range]; omega
  have hlen2 : j < L.length := by
    rw [← h, table_eq, List.length_map, List.length_range]; omega
  have hmem := List.getElem_mem hlen
  rw [List.getElem_dropLast] at hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen2, Option.getD_some]
  exact hL _ hmem

end Evaluator

end Papers.arxiv_2612_34732
