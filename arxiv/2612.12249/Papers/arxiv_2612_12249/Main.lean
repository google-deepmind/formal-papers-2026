/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Cusick's Sum-of-Digits
   Inequality Characterizes Base Two", arXiv:2612.12249 (v1), https://arxiv.org/abs/2612.12249.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2612_12249.Defs
public import Papers.arxiv_2612_12249.Compute
import Papers.arxiv_2612_12249.MuOne
import Papers.arxiv_2612_12249.Measure
import Papers.arxiv_2612_12249.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.SetNotation

/-!
# Theorem 1.1, Eqs. (3.1)–(3.2) and the common-median characterization

Main results of Sections 1 and 3 of arXiv:2612.12249v1.

* `theorem_1_1`: in each base `b ≥ 3`, infinitely many `c_t^{(b)} = μ_t^{(b)}(ℕ)` (`t ≥ 1`) lie
  strictly below `1/2` and infinitely many strictly above `1/2` (Theorem 1.1).
* `eq_3_1`, `eq_3_2` and the intermediate values: `c_{11}^{(4)} = 13/32` and
  `c_{23}^{(3)} = 110/243` (Eqs. (3.1), (3.2)).
* `common_median_iff`: `⋂_{t ≥ 1} Med(μ_t^{(b)}) ≠ ∅ ↔ b = 2` (Section 1), assuming the
  cited base-two inequalities Eq. (1.3); the direction `b ≥ 3 ⇒ no common median` is
  unconditional (`not_nonempty_common_median`).
* `abstract_iff`: `(μ_t^{(b)}(ℕ) ≥ 1/2 for every t ≥ 1) ↔ b = 2` (abstract), assuming Cusick's
  inequality Eq. (1.2); the direction `⇒` is unconditional (`eq_two_of_forall_half_le`).
-/

public section

namespace Papers.arxiv_2612_12249

variable {b : ℕ}

/-- `c_t^{(b)} = μ_t^{(b)}(ℕ)`, with `ℕ = {d ∈ ℤ : 0 ≤ d}` (Section 2). -/
theorem c_eq_muSet (t : ℕ) : c b t = muSet b t {d | 0 ≤ d} := rfl

/-- `μ_{b^k t} = μ_t` gives `c_{b^k t} = c_t` (Section 1, iterated). -/
theorem c_pow_mul (hb : 2 ≤ b) (k t : ℕ) : c b (b ^ k * t) = c b t := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih => rw [pow_succ', mul_assoc, c, H_mul_base hb, ← c, ih]

/-- If `c_t` satisfies `P` for some `t ≥ 1`, then so do infinitely many `c_s` (`s ≥ 1`),
namely `s = b^k t`. -/
theorem infinite_of_mem (hb : 2 ≤ b) {P : ℝ → Prop} {t : ℕ} (ht : 1 ≤ t) (hP : P (c b t)) :
    {s : ℕ | 1 ≤ s ∧ P (c b s)}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => b ^ k * t) ?_ fun k => ?_
  · intro i j hij
    exact Nat.pow_right_injective hb (Nat.eq_of_mul_eq_mul_right ht hij)
  · refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)), ?_⟩
    rw [c_pow_mul hb]
    exact hP

/-- Section 1 / Eq. (2.6): `c_1^{(b)} = (b - 1)/b > 1/2` for `b ≥ 3`. -/
theorem half_lt_c_one (hb : 3 ≤ b) : 1 / 2 < c b 1 := by
  have hb3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rw [c_digit (by omega) (by omega : 1 ≤ b - 2), Nat.cast_one,
    div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- `H_t^{(b)}(x)` from an exact rational value of the evaluator `Hq`. -/
theorem H_of_Hq (hb : 2 ≤ b) {fuel t : ℕ} {x : ℤ} {q : ℚ} (ht : t < fuel)
    (h : Hq b fuel t x = q) : H b t x = (q : ℝ) := by
  rw [H_eq_Hq hb fuel t x ht, h]

/-! ### Eq. (3.1): base four -/

/-- Section 3: `H_2^{(4)}(-3) = 1/2 + 1/2 H_1(-1) = 7/8`. -/
theorem H_four_two : H 4 2 (-3) = 7 / 8 := by
  refine (H_of_Hq (fuel := 3) (q := 7 / 8) (by norm_num) (by norm_num) ?_).trans (by norm_num)
  decide +kernel

/-- Section 3: `H_3^{(4)}(1) = 1/4 + 3/4 H_1(2) = 1/4`. -/
theorem H_four_three : H 4 3 1 = 1 / 4 := by
  refine (H_of_Hq (fuel := 4) (q := 1 / 4) (by norm_num) (by norm_num) ?_).trans (by norm_num)
  decide +kernel

/-- `c_{11}^{(4)} = 13/32`. -/
theorem c_four_eleven : c 4 11 = 13 / 32 := by
  refine (H_of_Hq (fuel := 12) (q := 13 / 32) (by norm_num) (by norm_num) ?_).trans
    (by norm_num)
  decide +kernel

/-- Eq. (3.1): `c_{11}^{(4)} = 1/4 H_2(-3) + 3/4 H_3(1) = 13/32 < 1/2`. -/
theorem eq_3_1 : c 4 11 = 1 / 4 * H 4 2 (-3) + 3 / 4 * H 4 3 1 ∧ c 4 11 = 13 / 32 ∧
    c 4 11 < 1 / 2 := by
  rw [c_four_eleven, H_four_two, H_four_three]
  norm_num

/-! ### Eq. (3.2): base three -/

/-- Section 3: `H_3^{(3)} = H_1^{(3)}` (from `μ_{bt} = μ_t`). -/
theorem H_three_three (x : ℤ) : H 3 3 x = H 3 1 x := H_mul_base (b := 3) (by norm_num) 1 x

/-- Section 3: `H_2^{(3)}(-3) = 25/27`. -/
theorem H_three_two_neg_three : H 3 2 (-3) = 25 / 27 := by
  refine (H_of_Hq (fuel := 3) (q := 25 / 27) (by norm_num) (by norm_num) ?_).trans
    (by norm_num)
  decide +kernel

/-- Section 3: `H_2^{(3)}(-1) = 7/9`. -/
theorem H_three_two_neg_one : H 3 2 (-1) = 7 / 9 := by
  refine (H_of_Hq (fuel := 3) (q := 7 / 9) (by norm_num) (by norm_num) ?_).trans (by norm_num)
  decide +kernel

/-- `H_1^{(3)}(0) = 2/3`. -/
theorem H_three_one_zero : H 3 1 0 = 2 / 3 := by
  refine (H_of_Hq (fuel := 2) (q := 2 / 3) (by norm_num) (by norm_num) ?_).trans (by norm_num)
  decide +kernel

/-- `H_1^{(3)}(2) = 0`. -/
theorem H_three_one_two : H 3 1 2 = 0 := H_one_of_gt (by norm_num) (by norm_num)

/-- Section 3: `H_7^{(3)}(-2) = 2/3 H_2(-3) + 1/3 H_1(0) = 68/81`. -/
theorem H_three_seven : H 3 7 (-2) = 2 / 3 * H 3 2 (-3) + 1 / 3 * H 3 1 0 ∧
    H 3 7 (-2) = 68 / 81 := by
  have h : H 3 7 (-2) = 68 / 81 := by
    refine (H_of_Hq (fuel := 8) (q := 68 / 81) (by norm_num) (by norm_num) ?_).trans
      (by norm_num)
    decide +kernel
  rw [h, H_three_two_neg_three, H_three_one_zero]
  norm_num

/-- Section 3: `H_8^{(3)}(1) = 1/3 H_2(-1) + 2/3 H_1(2) = 7/27`. -/
theorem H_three_eight : H 3 8 1 = 1 / 3 * H 3 2 (-1) + 2 / 3 * H 3 1 2 ∧
    H 3 8 1 = 7 / 27 := by
  have h : H 3 8 1 = 7 / 27 := by
    refine (H_of_Hq (fuel := 9) (q := 7 / 27) (by norm_num) (by norm_num) ?_).trans
      (by norm_num)
    decide +kernel
  rw [h, H_three_two_neg_one, H_three_one_two]
  norm_num

/-- `c_{23}^{(3)} = 110/243`. -/
theorem c_three_twentythree : c 3 23 = 110 / 243 := by
  refine (H_of_Hq (fuel := 24) (q := 110 / 243) (by norm_num) (by norm_num) ?_).trans
    (by norm_num)
  decide +kernel

/-- Eq. (3.2): `c_{23}^{(3)} = 1/3 H_7(-2) + 2/3 H_8(1) = 110/243 < 1/2`. -/
theorem eq_3_2 : c 3 23 = 1 / 3 * H 3 7 (-2) + 2 / 3 * H 3 8 1 ∧ c 3 23 = 110 / 243 ∧
    c 3 23 < 1 / 2 := by
  obtain ⟨-, h7⟩ := H_three_seven
  obtain ⟨-, h8⟩ := H_three_eight
  rw [c_three_twentythree, h7, h8]
  norm_num

/-! ### Theorem 1.1 -/

/-- Proof of Theorem 1.1: in each base `b ≥ 3` some `t ≥ 1` has `c_t^{(b)} < 1/2`
(`t = 23` for `b = 3`, `t = 11` for `b = 4`, `t = b - 2` for `b ≥ 5`). -/
theorem exists_c_lt_half (hb : 3 ≤ b) : ∃ t, 1 ≤ t ∧ c b t < 1 / 2 := by
  rcases (by omega : b = 3 ∨ b = 4 ∨ 5 ≤ b) with rfl | rfl | h5
  · obtain ⟨-, -, h⟩ := eq_3_2
    exact ⟨23, by norm_num, h⟩
  · obtain ⟨-, -, h⟩ := eq_3_1
    exact ⟨11, by norm_num, h⟩
  · refine ⟨b - 2, by omega, ?_⟩
    have hb5 : (5 : ℝ) ≤ b := by exact_mod_cast h5
    have e : ((b - 2 : ℕ) : ℝ) = b - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [c_digit (by omega) le_rfl, e, sub_sub_cancel, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- **Theorem 1.1.** In each base `b ≥ 3`, the sequence `(μ_t^{(b)}(ℕ))_{t ≥ 1}` has infinitely
many terms strictly below `1/2` and infinitely many strictly above `1/2`. -/
theorem theorem_1_1 (hb : 3 ≤ b) :
    {t : ℕ | 1 ≤ t ∧ muSet b t {d | 0 ≤ d} < 1 / 2}.Infinite ∧
      {t : ℕ | 1 ≤ t ∧ 1 / 2 < muSet b t {d | 0 ≤ d}}.Infinite := by
  obtain ⟨ℓ, hℓ, hc⟩ := exists_c_lt_half hb
  exact ⟨infinite_of_mem (P := (· < 1 / 2)) (by omega) hℓ hc,
    infinite_of_mem (P := (1 / 2 < ·)) (by omega) le_rfl (half_lt_c_one hb)⟩

/-- Non-vacuity of Theorem 1.1: its hypothesis holds for `b = 3`. -/
theorem theorem_1_1_witness :
    {t : ℕ | 1 ≤ t ∧ muSet 3 t {d | 0 ≤ d} < 1 / 2}.Infinite ∧
      {t : ℕ | 1 ≤ t ∧ 1 / 2 < muSet 3 t {d | 0 ≤ d}}.Infinite :=
  theorem_1_1 le_rfl

/-! ### The abstract: `μ_t(ℕ) ≥ 1/2` for all `t ≥ 1` characterizes base two -/

/-- Abstract, direction `⇒` (unconditional): if `μ_t^{(b)}(ℕ) ≥ 1/2` for every `t ≥ 1`,
then `b = 2`. -/
theorem eq_two_of_forall_half_le (hb : 2 ≤ b)
    (h : ∀ t : ℕ, 1 ≤ t → 1 / 2 ≤ muSet b t {d | 0 ≤ d}) : b = 2 := by
  by_contra hne
  obtain ⟨ℓ, hℓ, hc⟩ := exists_c_lt_half (by omega : 3 ≤ b)
  exact not_le.mpr hc (h ℓ hℓ)

/-- **Abstract.** Assuming Cusick's inequality Eq. (1.2) (cited by the paper), for `b ≥ 2`:
`(μ_t^{(b)}(ℕ) ≥ 1/2 for every t ≥ 1) ↔ b = 2`. -/
theorem abstract_iff (hb : 2 ≤ b) (hC : CusickInequality) :
    (∀ t : ℕ, 1 ≤ t → 1 / 2 ≤ muSet b t {d | 0 ≤ d}) ↔ b = 2 := by
  refine ⟨eq_two_of_forall_half_le hb, ?_⟩
  rintro rfl t ht
  exact (hC t ht).le

/-! ### Common medians (Section 1) -/

/-- `μ_1^{(b)}((-∞, 0]) = 1 - μ_1^{(b)}([1, ∞)) = 1/b`. -/
theorem muSet_one_compl (hb : 2 ≤ b) : muSet b 1 (Set.Ici 1)ᶜ = 1 / b := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := muSet_add_compl hb 1 (Set.Ici 1)
  have h1 := H_one_one hb
  rw [H] at h1
  have e : ((b : ℝ) - 1) / b = 1 - 1 / b := by rw [sub_div, div_self hb0]
  linarith

/-- For `b ≥ 3`, no `m < 1` is a median of `μ_1^{(b)}`, since `μ_1((-∞, m]) ≤ 1/b < 1/2`. -/
theorem not_mem_med_one (hb : 3 ≤ b) {m : ℝ} (hm : m < 1) : m ∉ Med (muSet b 1) := by
  rintro ⟨h1, -⟩
  have hsub : {d : ℤ | (d : ℝ) ≤ m} ⊆ (Set.Ici 1)ᶜ := fun d (hd : (d : ℝ) ≤ m) hd1 => by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Set.mem_Ici.mp hd1
    linarith
  have hle := muSet_mono (b := b) (by omega) 1 hsub
  rw [muSet_one_compl (b := b) (by omega)] at hle
  have : 1 / (b : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
  linarith

/-- If `c_ℓ^{(b)} < 1/2`, then no `m ≥ 0` is a median of `μ_ℓ^{(b)}`. -/
theorem not_mem_med_of_c_lt (hb : 2 ≤ b) {ℓ : ℕ} (hc : c b ℓ < 1 / 2) {m : ℝ} (hm : 0 ≤ m) :
    m ∉ Med (muSet b ℓ) := by
  rintro ⟨-, h2⟩
  have hsub : {d : ℤ | m ≤ (d : ℝ)} ⊆ Set.Ici 0 := fun d (hd : m ≤ (d : ℝ)) =>
    Set.mem_Ici.mpr (by exact_mod_cast hm.trans hd)
  have hle := muSet_mono hb ℓ hsub
  rw [← H, ← c] at hle
  linarith

/-- Section 1 (unconditional direction): for `b ≥ 3` the measures `μ_t^{(b)}`, `t ≥ 1`,
have no common median. -/
theorem not_nonempty_common_median (hb : 3 ≤ b) :
    ¬ (⋂ (t : ℕ) (_ : 1 ≤ t), Med (muSet b t)).Nonempty := by
  rintro ⟨m, hm⟩
  rw [Set.mem_iInter₂] at hm
  obtain ⟨ℓ, hℓ, hc⟩ := exists_c_lt_half hb
  rcases lt_or_ge m 1 with h | h
  · exact not_mem_med_one hb h (hm 1 le_rfl)
  · exact not_mem_med_of_c_lt (by omega) hc (by linarith) (hm ℓ hℓ)

/-- Section 1: Eq. (1.3) implies `0 ∈ Med(μ_t^{(2)})` for every `t ≥ 1`. -/
theorem zero_mem_med_two (h2 : BaseTwoMedianInequalities) {t : ℕ} (ht : 1 ≤ t) :
    (0 : ℝ) ∈ Med (muSet 2 t) := by
  obtain ⟨hpos, hneg⟩ := h2 t ht
  have e1 : {d : ℤ | (d : ℝ) ≤ 0} = {d | d ≤ 0} := by
    ext d
    exact ⟨fun (h : (d : ℝ) ≤ 0) => (by exact_mod_cast h : d ≤ 0),
      fun (h : d ≤ 0) => (by exact_mod_cast h : (d : ℝ) ≤ 0)⟩
  have e2 : {d : ℤ | (0 : ℝ) ≤ d} = {d | 0 ≤ d} := by
    ext d
    exact ⟨fun (h : (0 : ℝ) ≤ d) => (by exact_mod_cast h : 0 ≤ d),
      fun (h : 0 ≤ d) => (by exact_mod_cast h : (0 : ℝ) ≤ d)⟩
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact hneg
  · rw [e2]
    exact hpos.le

/-- **Section 1.** Assuming the cited base-two inequalities Eq. (1.3), for every base `b ≥ 2`:
`⋂_{t ≥ 1} Med(μ_t^{(b)}) ≠ ∅ ↔ b = 2`. -/
theorem common_median_iff (hb : 2 ≤ b) (h2 : BaseTwoMedianInequalities) :
    (⋂ (t : ℕ) (_ : 1 ≤ t), Med (muSet b t)).Nonempty ↔ b = 2 := by
  refine ⟨fun h => by_contra fun hne => not_nonempty_common_median (by omega) h, ?_⟩
  rintro rfl
  exact ⟨0, Set.mem_iInter₂.mpr fun t ht => zero_mem_med_two h2 ht⟩

end Papers.arxiv_2612_12249
