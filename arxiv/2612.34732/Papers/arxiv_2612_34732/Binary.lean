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

public import Papers.arxiv_2612_34732.Period
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.SuccPred

/-!
# Binary extremal words (Section 3: Theorem 3, Lemma 2, Table 1; Corollary 2)

* `embedding`: Lemma 2, `P(AA^RB) ≤ n`, and `P = n`, `F = 2n - 1` if `PL(A^RB) = 2n - 1`;
* `witness_one`, `witness_two`: the words `0` and `0010011` for `n = 1, 2`;
* `table1_three`, `table1_four`: the rows of Table 1 and the resulting words for `n = 3, 4`;
* `bigA`, `bigB`, `bigW`: the construction of Section 3.3 for `n ≥ 5`, with the phase
  relations `bigA_even`, `bigB_even`, `bigA_odd`, `bigB_odd` and `bigW_spec`;
* `theorem3`, `theorem3_Mq`: Theorem 3;
* `corollary2`: Corollary 2 (the bound `F ≤ 2P - 1` and `M(n) = 2n - 1`).

The values of palindromic lengths of explicit words are computed with the verified evaluator
`table` of Eq. (1) (`table_eq`) and checked by `decide +kernel`.
-/

public section

namespace Papers.arxiv_2612_34732

variable {α : Type*}

/-! ### Helpers -/

theorem PL_append_palindrome_le (X : List α) {Q : List α} (hQ : Q.Palindrome) :
    PL (X ++ Q) ≤ PL X + 1 :=
  (PL_append_le X Q).trans (Nat.add_le_add_left (PL_le_one_of_palindrome hQ) _)

theorem PL_palindrome_append_le {Q : List α} (hQ : Q.Palindrome) (Y : List α) :
    PL (Q ++ Y) ≤ 1 + PL Y :=
  (PL_append_le Q Y).trans (Nat.add_le_add_right (PL_le_one_of_palindrome hQ) _)

/-- A prefix of `AA^R` of length `|A| + m` (`m ≤ |A|`) is `XQ` with `X` a proper prefix of `A`
and `Q` a palindrome: `Q` is the last letter of `A` if `m = 0`, and `YY^R` with `A = XY`
otherwise. -/
theorem exists_take_append_reverse {A : List α} (hA : A ≠ []) {m : ℕ} (hm : m ≤ A.length) :
    ∃ k < A.length, ∃ Q : List α, Q.Palindrome ∧ A ++ A.reverse.take m = A.take k ++ Q := by
  have hpos := List.length_pos_iff.mpr hA
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · refine ⟨A.length - 1, by omega, A.drop (A.length - 1),
      palindrome_of_length_le_one (by rw [List.length_drop]; omega), ?_⟩
    rw [List.take_zero, List.append_nil, List.take_append_drop]
  · refine ⟨A.length - m, by omega, A.drop (A.length - m) ++ (A.drop (A.length - m)).reverse,
      List.Palindrome.append_reverse _, ?_⟩
    rw [List.take_reverse, ← List.append_assoc, List.take_append_drop]

/-- `F(w) = 2n - 1` as soon as `P(w) = n` and some factor of `w` has palindromic length
`2n - 1` (the upper bound is Corollary 2). -/
theorem F_eq_of_infix {w v : List α} {n : ℕ} (hv : v <:+: w) (hP : P w = n)
    (hPL : PL v = 2 * n - 1) : F w = 2 * n - 1 := by
  have h1 := F_le_two_mul_P_sub_one w
  have h2 := PL_le_F_of_isInfix hv
  omega

/-! ### Lemma 2 -/

theorem embedding_P_le {n : ℕ} (hn : 1 ≤ n) {A B : List α} (hA : A ≠ [])
    (hPA : Pminus A ≤ n - 1) (hPB : P B ≤ n - 1) : P (A ++ A.reverse ++ B) ≤ n := by
  refine P_le_iff.mpr fun j _ => ?_
  rcases lt_or_ge j A.length with h1 | h1
  · rw [List.append_assoc, List.take_append_of_le_length h1.le]
    have := PL_take_le_Pminus A h1
    omega
  rcases le_or_gt j (2 * A.length) with h2 | h2
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [List.append_assoc, List.take_length_add_append,
      List.take_append_of_le_length (by rw [List.length_reverse]; omega)]
    obtain ⟨k, hk, Q, hQ, heq⟩ := exists_take_append_reverse hA (m := m) (by omega)
    rw [heq]
    have := PL_append_palindrome_le (A.take k) hQ
    have := PL_take_le_Pminus A hk
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, j = (A ++ A.reverse).length + m :=
      ⟨j - 2 * A.length, by rw [List.length_append, List.length_reverse]; omega⟩
    rw [List.take_length_add_append]
    have := PL_palindrome_append_le (List.Palindrome.append_reverse A) (B.take m)
    have := PL_le_P_of_isPrefix (List.take_prefix m B)
    omega

/-- **Lemma 2** (embedding lemma). Let `n ≥ 1` and `A ≠ ε` with `P⁻(A) ≤ n - 1` and
`P(B) ≤ n - 1`. Then `W = AA^RB` satisfies `P(W) ≤ n`; if moreover `PL(A^RB) = 2n - 1`, then
`P(W) = n` and `F(W) = 2n - 1`. -/
theorem embedding {n : ℕ} (hn : 1 ≤ n) {A B : List α} (hA : A ≠ [])
    (hPA : Pminus A ≤ n - 1) (hPB : P B ≤ n - 1) :
    P (A ++ A.reverse ++ B) ≤ n ∧
      (PL (A.reverse ++ B) = 2 * n - 1 →
        P (A ++ A.reverse ++ B) = n ∧ F (A ++ A.reverse ++ B) = 2 * n - 1) := by
  have hle := embedding_P_le hn hA hPA hPB
  refine ⟨hle, fun hPL => ?_⟩
  have hinf : A.reverse ++ B <:+: A ++ A.reverse ++ B :=
    ⟨A, [], by rw [List.append_nil, List.append_assoc]⟩
  have h1 := F_le_two_mul_P_sub_one (A ++ A.reverse ++ B)
  have h2 := PL_le_F_of_isInfix hinf
  have hP : P (A ++ A.reverse ++ B) = n := by omega
  exact ⟨hP, F_eq_of_infix hinf hP hPL⟩

/-! ### Values computed with the evaluator of Eq. (1) -/

section Evaluator

variable [DecidableEq α]

theorem P_eq_of_table {w : List α} {x : ℕ} (hL : ∀ y ∈ table w, y ≤ x) (hx : x ∈ table w) :
    P w = x := by
  refine le_antisymm (P_le_of_table rfl hL) ?_
  rw [table_eq] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact PL_take_le_P w (Nat.lt_succ_iff.mp (List.mem_range.mp hj))

theorem Pminus_eq_of_table {w : List α} {x : ℕ} (hL : ∀ y ∈ (table w).dropLast, y ≤ x)
    (hx : x ∈ (table w).dropLast) : Pminus w = x := by
  refine le_antisymm (Pminus_le_of_table rfl hL) ?_
  rw [table_eq, List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]
    at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact PL_take_le_Pminus w (List.mem_range.mp hj)

theorem PL_eq_of_table' {w : List α} {x : ℕ} (h : (table w).getD w.length 0 = x) :
    PL w = x := by
  rw [PL_eq_of_table rfl, h]

end Evaluator

/-! ### The small witnesses (`n = 1, 2`) -/

/-- For `n = 1`, `W = 0` has `P(W) = 1` and `F(W) = 1`. -/
theorem witness_one : P ([0] : List (Fin 2)) = 1 ∧ F ([0] : List (Fin 2)) = 1 := by
  have hP : P ([0] : List (Fin 2)) = 1 := P_eq_of_table (by decide +kernel) (by decide +kernel)
  exact ⟨hP, F_eq_of_infix (List.infix_refl _) hP (PL_eq_of_table' (by decide +kernel))⟩

/-- The word `0010011` used for `n = 2`. -/
@[expose] def W₂ : List (Fin 2) := [0, 0, 1, 0, 0, 1, 1]

/-- For `n = 2`, `W = 0010011`: the palindromic lengths of its prefixes (including the empty
prefix) are `0, 1, 1, 2, 2, 1, 2, 2`, its suffix `010011` has palindromic length `3`, hence
`P(W) = 2` and `F(W) = 3`. -/
theorem witness_two :
    (List.range 8).map (fun j => PL (W₂.take j)) = [0, 1, 1, 2, 2, 1, 2, 2] ∧
      W₂.drop 1 = [0, 1, 0, 0, 1, 1] ∧ PL (W₂.drop 1) = 3 ∧ P W₂ = 2 ∧ F W₂ = 3 := by
  have h := table_eq W₂
  rw [show table W₂ = [0, 1, 1, 2, 2, 1, 2, 2] by decide +kernel] at h
  have hPL : PL (W₂.drop 1) = 3 := PL_eq_of_table' (by decide +kernel)
  have hP : P W₂ = 2 := P_eq_of_table (by decide +kernel) (by decide +kernel)
  exact ⟨h.symm, rfl, hPL, hP, F_eq_of_infix (List.drop_suffix 1 W₂).isInfix hP hPL⟩

/-! ### Table 1 (`n = 3, 4`) -/

/-- `A = 110100` (Table 1, `n = 3`). -/
@[expose] def A₃ : List (Fin 2) := [1, 1, 0, 1, 0, 0]
/-- `B = 00101` (Table 1, `n = 3`). -/
@[expose] def B₃ : List (Fin 2) := [0, 0, 1, 0, 1]
/-- `A = 1001101001` (Table 1, `n = 4`). -/
@[expose] def A₄ : List (Fin 2) := [1, 0, 0, 1, 1, 0, 1, 0, 0, 1]
/-- `B = 011001011` (Table 1, `n = 4`). -/
@[expose] def B₄ : List (Fin 2) := [0, 1, 1, 0, 0, 1, 0, 1, 1]

/-- **Table 1**, row `n = 3`: `(P⁻(A), P(B), PL(A^RB)) = (2, 2, 5)`; by Lemma 2,
`W = AA^RB` has `P(W) = 3` and `F(W) = 5`. -/
theorem table1_three :
    (Pminus A₃ = 2 ∧ P B₃ = 2 ∧ PL (A₃.reverse ++ B₃) = 5) ∧
      P (A₃ ++ A₃.reverse ++ B₃) = 3 ∧ F (A₃ ++ A₃.reverse ++ B₃) = 5 := by
  have hA : Pminus A₃ = 2 := Pminus_eq_of_table (by decide +kernel) (by decide +kernel)
  have hB : P B₃ = 2 := P_eq_of_table (by decide +kernel) (by decide +kernel)
  have hL : PL (A₃.reverse ++ B₃) = 5 := PL_eq_of_table' (by decide +kernel)
  obtain ⟨-, h⟩ := embedding (n := 3) (by decide) (by decide) hA.le hB.le
  exact ⟨⟨hA, hB, hL⟩, h hL⟩

/-- **Table 1**, row `n = 4`: `(P⁻(A), P(B), PL(A^RB)) = (3, 3, 7)`; by Lemma 2,
`W = AA^RB` has `P(W) = 4` and `F(W) = 7`. -/
theorem table1_four :
    (Pminus A₄ = 3 ∧ P B₄ = 3 ∧ PL (A₄.reverse ++ B₄) = 7) ∧
      P (A₄ ++ A₄.reverse ++ B₄) = 4 ∧ F (A₄ ++ A₄.reverse ++ B₄) = 7 := by
  have hA : Pminus A₄ = 3 := Pminus_eq_of_table (by decide +kernel) (by decide +kernel)
  have hB : P B₄ = 3 := P_eq_of_table (by decide +kernel) (by decide +kernel)
  have hL : PL (A₄.reverse ++ B₄) = 7 := PL_eq_of_table' (by decide +kernel)
  obtain ⟨-, h⟩ := embedding (n := 4) (by decide) (by decide) hA.le hB.le
  exact ⟨⟨hA, hB, hL⟩, h hL⟩

/-! ### The construction for `n ≥ 5` (Section 3.3) -/

theorem reverse_pre (u : ℕ → α) (N : ℕ) : (pre u N).reverse = pre (fun t => u (N - 1 - t)) N := by
  refine List.ext_getElem (by rw [List.length_reverse, length_pre, length_pre]) fun t _ _ => ?_
  rw [List.getElem_reverse, getElem_pre, getElem_pre, length_pre]

theorem pre_congr {u v : ℕ → α} {N : ℕ} (h : ∀ t < N, u t = v t) : pre u N = pre v N := by
  rw [pre, pre]
  exact List.map_congr_left fun t ht => h t (List.mem_range.mp ht)

theorem fac_eq_pre (u : ℕ → α) (i j : ℕ) : fac u i j = pre (fun t => u (i + t)) (j - i) := rfl

theorem map_pre {β : Type*} (f : α → β) (u : ℕ → α) (N : ℕ) :
    (pre u N).map f = pre (fun t => f (u t)) N := by
  rw [pre, pre, List.map_map]
  rfl

/-- `P⁻(u[0:J+1]) = P(u[0:J])`. -/
theorem Pminus_pre_succ (v : ℕ → α) (J : ℕ) : Pminus (pre v (J + 1)) = P (pre v J) := by
  refine le_antisymm (Pminus_le_iff.mpr fun j hj => ?_) (P_le_iff.mpr fun j hj => ?_)
  · rw [length_pre] at hj
    rw [take_pre _ hj.le, ← take_pre v (Nat.lt_succ_iff.mp hj)]
    exact PL_take_le_P _ (by rw [length_pre]; omega)
  · rw [length_pre] at hj
    rw [take_pre _ hj, ← take_pre v (Nat.le_succ_of_le hj)]
    exact PL_take_le_Pminus _ (by rw [length_pre]; omega)

theorem cyc_eq_getD {s : List (Fin 2)} (hs : s.length = 6) (i : ℕ) :
    cyc s i = s.getD (i % 6) 0 := by
  rw [cyc, hs]

/-- The letterwise complement `101001` of `s₁ = 010110`. -/
@[expose] def s₁c : List (Fin 2) := [1, 0, 1, 0, 0, 1]

/-- `(101001)^ω` is the letterwise complement of `s₁^ω`. -/
theorem pre_cyc_s₁c (N : ℕ) : pre (cyc s₁c) N = (pre (cyc s₁) N).map Fin.rev := by
  rw [map_pre]
  refine pre_congr fun t _ => ?_
  have key : ∀ r < 6, s₁c.getD r 0 = Fin.rev (s₁.getD r 0) := by decide
  rw [cyc_eq_getD (s := s₁c) rfl, cyc_eq_getD (s := s₁) rfl]
  exact key (t % 6) (Nat.mod_lt _ (by decide))

/-- `A = (T[0:3n-2])^R` with `T = s₁^ω`. -/
@[expose] def bigA (n : ℕ) : List (Fin 2) := (pre (cyc s₁) (3 * n - 2)).reverse

/-- `B = T[3n-2:6n-5]` with `T = s₁^ω`. -/
@[expose] def bigB (n : ℕ) : List (Fin 2) := fac (cyc s₁) (3 * n - 2) (6 * n - 5)

/-- `W = AA^RB`. -/
@[expose] def bigW (n : ℕ) : List (Fin 2) := bigA n ++ (bigA n).reverse ++ bigB n

/-- `A^RB = T[0:6n-5]`. -/
theorem bigA_reverse_append_bigB {n : ℕ} (hn : 1 ≤ n) :
    (bigA n).reverse ++ bigB n = pre (cyc s₁) (6 * n - 5) := by
  rw [bigA, List.reverse_reverse, bigB, ← pre_eq_append_fac _ (by omega)]

/-- `PL(A^RB) = D_{s₁}(6n - 5) = 2n - 1` for `n ≥ 5` (Eq. (2) with `h = n - 1`, `r = 1`). -/
theorem PL_bigA_reverse_append_bigB {n : ℕ} (hn : 5 ≤ n) :
    PL ((bigA n).reverse ++ bigB n) = 2 * n - 1 := by
  rw [bigA_reverse_append_bigB (by omega)]
  have h := D_closed_s₁₂ (s := s₁) (Or.inl rfl) (h := n - 1) (r := 1) (by omega) (by decide)
  rw [show 6 * (n - 1) + 1 = 6 * n - 5 by omega, D] at h
  have hc : ([0, 1, 1, 1, 2, 2] : List ℕ).getD 1 0 = 1 := rfl
  omega

/-- For `n = 2k`, `A` is the prefix of length `6k - 2` of `(101001)^ω`. -/
theorem bigA_even {k : ℕ} (hk : 1 ≤ k) : bigA (2 * k) = pre (cyc s₁c) (6 * k - 2) := by
  rw [bigA, reverse_pre, show 3 * (2 * k) - 2 = 6 * k - 2 by omega]
  refine pre_congr fun t ht => ?_
  have key : ∀ r < 6, s₁.getD ((9 - r) % 6) 0 = s₁c.getD r 0 := by decide
  rw [cyc_eq_getD (s := s₁) rfl, cyc_eq_getD (s := s₁c) rfl,
    ← key (t % 6) (Nat.mod_lt _ (by decide))]
  congr 1
  omega

/-- For `n = 2k`, `B` is the prefix of length `6k - 3` of `s₃^ω`. -/
theorem bigB_even {k : ℕ} (hk : 1 ≤ k) : bigB (2 * k) = pre (cyc s₃) (6 * k - 3) := by
  rw [bigB, fac_eq_pre, show 3 * (2 * k) - 2 = 6 * k - 2 by omega,
    show 6 * (2 * k) - 5 - (6 * k - 2) = 6 * k - 3 by omega]
  refine pre_congr fun t _ => ?_
  have key : ∀ r < 6, s₁.getD ((r + 4) % 6) 0 = s₃.getD r 0 := by decide
  rw [cyc_eq_getD (s := s₁) rfl, cyc_eq_getD (s := s₃) rfl,
    ← key (t % 6) (Nat.mod_lt _ (by decide))]
  congr 1
  omega

/-- For `n = 2k + 1`, `A` is the prefix of length `6k + 1` of `s₂^ω`. -/
theorem bigA_odd (k : ℕ) : bigA (2 * k + 1) = pre (cyc s₂) (6 * k + 1) := by
  rw [bigA, reverse_pre, show 3 * (2 * k + 1) - 2 = 6 * k + 1 by omega]
  refine pre_congr fun t ht => ?_
  have key : ∀ r < 6, s₁.getD ((6 - r) % 6) 0 = s₂.getD r 0 := by decide
  rw [cyc_eq_getD (s := s₁) rfl, cyc_eq_getD (s := s₂) rfl,
    ← key (t % 6) (Nat.mod_lt _ (by decide))]
  congr 1
  omega

/-- For `n = 2k + 1`, `B` is the prefix of length `6k` of `s₄^ω`. -/
theorem bigB_odd (k : ℕ) : bigB (2 * k + 1) = pre (cyc s₄) (6 * k) := by
  rw [bigB, fac_eq_pre, show 3 * (2 * k + 1) - 2 = 6 * k + 1 by omega,
    show 6 * (2 * k + 1) - 5 - (6 * k + 1) = 6 * k by omega]
  refine pre_congr fun t _ => ?_
  have key : ∀ r < 6, s₁.getD ((r + 1) % 6) 0 = s₄.getD r 0 := by decide
  rw [cyc_eq_getD (s := s₁) rfl, cyc_eq_getD (s := s₄) rfl,
    ← key (t % 6) (Nat.mod_lt _ (by decide))]
  congr 1
  omega

/-- `P(s^ω[0:6h+r]) = 2h + c(r)` whenever `D_s` satisfies Eq. (2) and `h ≥ 4` (Eq. (3)). -/
theorem P_pre_closed {s : List (Fin 2)} (hs : s ∈ blocks) {c : List ℕ}
    (hc : ∀ {h r : ℕ}, 4 ≤ h → r < 6 → D s (6 * h + r) = 2 * h + c.getD r 0) {h r : ℕ}
    (hh : 4 ≤ h) (hr : r < 6) : P (pre (cyc s) (6 * h + r)) = 2 * h + c.getD r 0 := by
  rw [P_pre_eq_D hs (by omega)]
  exact hc hh hr

/-- For `n = 2k ≥ 6` and `J = 3n - 3 = 6k - 3`, `P(s₁^ω[0:J]) = P(s₃^ω[0:J]) = n - 1`. -/
theorem P_pre_even {k : ℕ} (hk : 3 ≤ k) :
    P (pre (cyc s₁) (6 * k - 3)) = 2 * k - 1 ∧ P (pre (cyc s₃) (6 * k - 3)) = 2 * k - 1 := by
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
  · exact ⟨P_eq_of_table (by decide +kernel) (by decide +kernel),
      P_eq_of_table (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨P_eq_of_table (by decide +kernel) (by decide +kernel),
      P_eq_of_table (by decide +kernel) (by decide +kernel)⟩
  have h1 := P_pre_closed (s := s₁) (by decide) (D_closed_s₁₂ (Or.inl rfl)) (h := k - 1)
    (r := 3) (by omega) (by decide)
  have h3 := P_pre_closed (s := s₃) (by decide) (D_closed_s₃₄ (Or.inl rfl)) (h := k - 1)
    (r := 3) (by omega) (by decide)
  rw [show 6 * (k - 1) + 3 = 6 * k - 3 by omega] at h1 h3
  have hc1 : ([0, 1, 1, 1, 2, 2] : List ℕ).getD 3 0 = 1 := rfl
  have hc3 : ([0, 0, 0, 1, 1, 1] : List ℕ).getD 3 0 = 1 := rfl
  omega

/-- For `n = 2k + 1 ≥ 5` and `J = 3n - 3 = 6k`, `P(s₂^ω[0:J]) = P(s₄^ω[0:J]) = n - 1`. -/
theorem P_pre_odd {k : ℕ} (hk : 2 ≤ k) :
    P (pre (cyc s₂) (6 * k)) = 2 * k ∧ P (pre (cyc s₄) (6 * k)) = 2 * k := by
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
  · exact ⟨P_eq_of_table (by decide +kernel) (by decide +kernel),
      P_eq_of_table (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨P_eq_of_table (by decide +kernel) (by decide +kernel),
      P_eq_of_table (by decide +kernel) (by decide +kernel)⟩
  have h2 := P_pre_closed (s := s₂) (by decide) (D_closed_s₁₂ (Or.inr rfl)) (h := k)
    (r := 0) hk4 (by decide)
  have h4 := P_pre_closed (s := s₄) (by decide) (D_closed_s₃₄ (Or.inr rfl)) (h := k)
    (r := 0) hk4 (by decide)
  have hc2 : ([0, 1, 1, 1, 2, 2] : List ℕ).getD 0 0 = 0 := rfl
  have hc4 : ([0, 0, 0, 1, 1, 1] : List ℕ).getD 0 0 = 0 := rfl
  rw [Nat.add_zero] at h2 h4
  omega

/-- `P⁻(A) = P(B) = n - 1` for `n ≥ 5`. -/
theorem Pminus_bigA_P_bigB {n : ℕ} (hn : 5 ≤ n) :
    Pminus (bigA n) = n - 1 ∧ P (bigB n) = n - 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨h1, h3⟩ := P_pre_even (k := k) (by omega)
    rw [bigA_even (by omega), bigB_even (by omega), show 6 * k - 2 = 6 * k - 3 + 1 by omega,
      Pminus_pre_succ, pre_cyc_s₁c, P_map Fin.rev_injective]
    exact ⟨by omega, by omega⟩
  · obtain ⟨h2, h4⟩ := P_pre_odd (k := k) (by omega)
    rw [bigA_odd, bigB_odd, Pminus_pre_succ]
    exact ⟨by omega, by omega⟩

theorem bigA_ne_nil {n : ℕ} (hn : 1 ≤ n) : bigA n ≠ [] :=
  List.ne_nil_of_length_pos (by rw [bigA, List.length_reverse, length_pre]; omega)

/-- The construction: for `n ≥ 5`, `W = AA^RB` satisfies `P(W) = n` and `F(W) = 2n - 1`. -/
theorem bigW_spec {n : ℕ} (hn : 5 ≤ n) : P (bigW n) = n ∧ F (bigW n) = 2 * n - 1 := by
  obtain ⟨hA, hB⟩ := Pminus_bigA_P_bigB hn
  obtain ⟨-, h⟩ := embedding (A := bigA n) (B := bigB n) (by omega) (bigA_ne_nil (by omega))
    hA.le hB.le
  rw [bigW]
  exact h (PL_bigA_reverse_append_bigB hn)

/-- The binary construction for `n ≥ 5` has length `|W| = 2(3n - 2) + (3n - 3) = 9n - 7`. -/
theorem length_bigW {n : ℕ} (hn : 1 ≤ n) : (bigW n).length = 9 * n - 7 := by
  rw [bigW, List.length_append, List.length_append, List.length_reverse, bigA,
    List.length_reverse, length_pre, bigB, length_fac]
  omega

/-! ### Theorem 3 and Corollary 2 -/

/-- **Theorem 3**, first part: for every `n ≥ 1` there is a nonempty finite binary word `W`
with `P(W) = n` and `F(W) = 2n - 1`. -/
theorem theorem3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ W : List (Fin 2), W ≠ [] ∧ P W = n ∧ F W = 2 * n - 1 := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | h5
  · exact ⟨[0], by decide, witness_one⟩
  · obtain ⟨-, -, -, hP, hF⟩ := witness_two
    exact ⟨W₂, by decide, hP, hF⟩
  · obtain ⟨-, hP, hF⟩ := table1_three
    exact ⟨_, by decide, hP, hF⟩
  · obtain ⟨-, hP, hF⟩ := table1_four
    exact ⟨_, by decide, hP, hF⟩
  · obtain ⟨hP, hF⟩ := bigW_spec h5
    exact ⟨bigW n, List.ne_nil_of_length_pos (by rw [length_bigW (by omega)]; omega), hP, hF⟩

/-- **Theorem 3**, second part: `M_q(n) = 2n - 1` for `q ≥ 2` and `n ≥ 1` (the binary
alphabet embeds injectively into `Fin q`). -/
theorem theorem3_Mq {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : Mq q n = ((2 * n - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (Mq_le q n) ?_
  obtain ⟨W, -, hP, hF⟩ := theorem3 n hn
  have hinj := Fin.castLE_injective hq
  refine le_sSup (Set.mem_union_left _ ⟨W.map (Fin.castLE hq), ?_, ?_⟩)
  · exact ((P_map hinj W).trans hP).le
  · rw [F_map hinj, hF]

/-- **Corollary 2**: `F(w) ≤ 2P(w) - 1` for every nonempty finite word `w`, `F(w) ≤ 2n - 1`
for every infinite word `w` with `P(w) = n < ∞`, and `M(n) = 2n - 1` for all `n ≥ 1`. -/
theorem corollary2 :
    (∀ w : List α, w ≠ [] → F w ≤ 2 * P w - 1) ∧
      (∀ (u : ℕ → α) (n : ℕ), Pinf u = n → Finf u ≤ ((2 * n - 1 : ℕ) : ℕ∞)) ∧
      ∀ n : ℕ, 1 ≤ n → M n = ((2 * n - 1 : ℕ) : ℕ∞) := by
  refine ⟨fun w _ => F_le_two_mul_P_sub_one w, fun u n hn => Finf_le_two_mul_sub_one hn,
    fun n hn => le_antisymm (M_le n) ?_⟩
  rw [← theorem3_Mq (q := 2) le_rfl hn]
  exact le_iSup₂ (f := fun q (_ : 1 ≤ q) => Mq q n) 2 (by decide)

end Papers.arxiv_2612_34732
