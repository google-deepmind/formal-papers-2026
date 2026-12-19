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
public import Papers.arxiv_2612_12249.Measure
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Papers.arxiv_2612_12249.Digits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The measure `μ_1` and one-digit shifts

Section 2 of arXiv:2612.12249v1.

* `H_one`: Eq. (2.4), `H_1(x) = 1 - b^{-1-⌊(1-x)/(b-1)⌋}` for `x ≤ 1` and `0` for `x > 1`.
* `mu_one`: Eq. (2.1), `μ_1 = ∑_{j ≥ 0} (b-1)/b^{j+1} δ_{1-(b-1)j}`.
* `mu_one_one`: `μ_1(1) = (b-1)/b` (Section 1).
* `H_digit`: Eq. (2.5); `c_digit`, `c_pred`: Eq. (2.6).
-/

public section

namespace Papers.arxiv_2612_12249

variable {b : ℕ}

/-- `H_1(x) = 0` for `x > 1 = s_b(1)`. -/
theorem H_one_of_gt (hb : 2 ≤ b) {x : ℤ} (hx : 1 < x) : H b 1 x = 0 :=
  H_eq_zero_of_lt hb (by rw [digitSum_one hb]; exact_mod_cast hx)

/-- Eq. (2.3) with `t = 0`, `r₀ = 1`, for `x ≤ 1`:
`H_1(x) = (b - 1)/b + 1/b · H_1(x + b - 1)`. -/
theorem H_one_rec (hb : 2 ≤ b) {x : ℤ} (hx : x ≤ 1) :
    H b 1 x = ((b : ℝ) - 1) / b + 1 / b * H b 1 (x + b - 1) := by
  have h := H_rec hb 0 (r := 1) (by omega) x
  simp only [Nat.zero_mul, Nat.zero_add, Nat.cast_one] at h
  rw [H_zero hb, ite_eq_left (by omega), mul_one] at h
  exact h

/-- Eq. (2.4) in integer form: if `k (b - 1) ≤ 1 - x < (k + 1)(b - 1)` then
`H_1(x) = 1 - 1/b^{k+1}`. -/
theorem H_one_of_mul_le (hb : 2 ≤ b) (k : ℕ) : ∀ x : ℤ, (k : ℤ) * (b - 1) ≤ 1 - x →
    1 - x < ((k : ℤ) + 1) * (b - 1) → H b 1 x = 1 - 1 / (b : ℝ) ^ (k + 1) := by
  have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction k with
  | zero =>
    intro x _ h₂
    rw [Nat.cast_zero, zero_add, one_mul] at h₂
    rw [H_one_rec hb (by omega), H_one_of_gt hb (by omega)]
    field_simp
    ring
  | succ k ih =>
    intro x h₁ h₂
    push_cast at h₁ h₂
    have hx : x ≤ 1 := by nlinarith
    rw [H_one_rec hb hx, ih (x + b - 1) (by linarith) (by linarith)]
    field_simp
    ring

/-- Eq. (2.4): `H_1(x) = 1 - b^{-1-⌊(1-x)/(b-1)⌋}` for `x ≤ 1`, and `H_1(x) = 0` for
`x > 1`. -/
theorem H_one (hb : 2 ≤ b) (x : ℤ) :
    H b 1 x = if x ≤ 1 then 1 - (b : ℝ) ^ (-1 - ⌊((1 : ℝ) - x) / ((b : ℝ) - 1)⌋) else 0 := by
  split_ifs with hx
  · have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
    have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx
    have hz0 : 0 ≤ ⌊((1 : ℝ) - x) / ((b : ℝ) - 1)⌋ :=
      Int.floor_nonneg.mpr (div_nonneg (by linarith) hb1.le)
    have h₁ := Int.floor_le (((1 : ℝ) - x) / ((b : ℝ) - 1))
    have h₂ := Int.lt_floor_add_one (((1 : ℝ) - x) / ((b : ℝ) - 1))
    rw [le_div_iff₀ hb1] at h₁
    rw [div_lt_iff₀ hb1] at h₂
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hz0
    rw [hk] at h₁ h₂
    rw [hk, H_one_of_mul_le hb k x (by exact_mod_cast h₁) (by exact_mod_cast h₂),
      show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      one_div]
  · exact H_one_of_gt hb (by omega)

/-- Eq. (2.1) at the atoms: `μ_1(1 - (b - 1)j) = (b - 1)/b^{j+1}`. -/
theorem mu_one_apply (hb : 2 ≤ b) (j : ℕ) :
    mu b 1 (1 - ((b : ℤ) - 1) * j) = ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) := by
  have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mu_eq_H_sub hb, H_one_of_mul_le hb j _ (by linarith) (by linarith)]
  rcases j with _ | j
  · rw [H_one_of_gt hb (by push_cast; omega)]
    field_simp
    ring
  · rw [H_one_of_mul_le hb j _ (by push_cast; linarith) (by push_cast; linarith)]
    field_simp
    ring

/-- `μ_1(d) = 0` unless `d = 1 - (b - 1)j` for some `j ∈ ℕ`. -/
theorem mu_one_of_ne (hb : 2 ≤ b) {d : ℤ} (h : ∀ j : ℕ, d ≠ 1 - ((b : ℤ) - 1) * j) :
    mu b 1 d = 0 := by
  have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
  rcases lt_or_ge 1 d with hd | hd
  · exact mu_eq_zero_of_lt hb (by rw [digitSum_one hb]; exact_mod_cast hd)
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  have e := Int.mul_ediv_add_emod (1 - d) ((b : ℤ) - 1)
  have hr₀ := Int.emod_nonneg (1 - d) hb1.ne'
  have hr₁ := Int.emod_lt_of_pos (1 - d) hb1
  have hq := Int.ediv_nonneg (by omega : 0 ≤ 1 - d) hb1.le
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hq
  rw [hk] at e
  have hr : (1 - d) % ((b : ℤ) - 1) ≠ 0 := fun h0 => h k (by linarith)
  have hr' : 1 ≤ (1 - d) % ((b : ℤ) - 1) := by omega
  rw [mu_eq_H_sub hb, H_one_of_mul_le hb k d (by linarith) (by linarith),
    H_one_of_mul_le hb k (d + 1) (by linarith) (by linarith), sub_self]

/-- Eq. (2.1): `μ_1 = ∑_{j ≥ 0} (b - 1)/b^{j+1} · δ_{1-(b-1)j}`, evaluated at `d ∈ ℤ`. -/
theorem mu_one (hb : 2 ≤ b) (d : ℤ) :
    mu b 1 d = ∑' j : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (j + 1) * dirac (1 - ((b : ℤ) - 1) * j) d := by
  have hb1 : (0 : ℤ) < (b : ℤ) - 1 := by omega
  by_cases h : ∃ j : ℕ, d = 1 - ((b : ℤ) - 1) * j
  · obtain ⟨j, rfl⟩ := h
    rw [mu_one_apply hb, tsum_eq_single j]
    · rw [dirac, ite_eq_left rfl, mul_one]
    · intro j' hj'
      rw [dirac, ite_eq_right, mul_zero]
      intro e
      have e' : ((b : ℤ) - 1) * j' = ((b : ℤ) - 1) * j := by linarith
      exact hj' (by exact_mod_cast mul_left_cancel₀ hb1.ne' e')
  · rw [mu_one_of_ne hb fun j hj => h ⟨j, hj⟩]
    refine Eq.symm ((tsum_congr fun j => ?_).trans tsum_zero)
    rw [dirac, ite_eq_right fun hj => h ⟨j, hj⟩, mul_zero]

/-- Section 1: `μ_1^{(b)}(1) = (b - 1)/b` for `b ≥ 2`. -/
theorem mu_one_one (hb : 2 ≤ b) : mu b 1 1 = ((b : ℝ) - 1) / b := by
  have h := mu_one_apply hb 0
  rw [Nat.cast_zero, mul_zero, sub_zero, zero_add, pow_one] at h
  exact h

/-- `H_1(1) = μ_1(1) = (b - 1)/b`. -/
theorem H_one_one (hb : 2 ≤ b) : H b 1 1 = ((b : ℝ) - 1) / b := by
  rw [← mu_one_one hb, mu_eq_H_sub hb, H_one_of_gt hb (by omega : (1 : ℤ) < 1 + 1), sub_zero]

/-- Eq. (2.5): `H_m(x) = (b - m)/b · 𝟙_{x ≤ m} + m/b · H_1(x + b - m)`. The paper states it
for `1 ≤ m < b`; it also holds for `m = 0`. -/
theorem H_digit (hb : 2 ≤ b) {m : ℕ} (hm : m < b) (x : ℤ) :
    H b m x = ((b : ℝ) - m) / b * (if x ≤ m then 1 else 0) + m / b * H b 1 (x + b - m) := by
  have h := H_rec hb 0 hm x
  simp only [Nat.zero_mul, Nat.zero_add] at h
  rw [h, H_zero hb]
  by_cases hx : x ≤ m
  · rw [ite_eq_left hx, ite_eq_left (by omega)]
  · rw [ite_eq_right hx, ite_eq_right (by omega)]

/-- Eq. (2.6), first case: `c_m^{(b)} = (b - m)/b` for `m ≤ b - 2` (the paper states it for
`1 ≤ m ≤ b - 2`; it also holds for `m = 0`). -/
theorem c_digit (hb : 2 ≤ b) {m : ℕ} (hm : m ≤ b - 2) : c b m = ((b : ℝ) - m) / b := by
  rw [c, H_digit hb (by omega), ite_eq_left (by omega), H_one_of_gt hb (by omega), mul_one,
    mul_zero, add_zero]

/-- Eq. (2.6), second case: `c_{b-1}^{(b)} = 1 - (b - 1)/b²`. -/
theorem c_pred (hb : 2 ≤ b) : c b (b - 1) = 1 - ((b : ℝ) - 1) / (b : ℝ) ^ 2 := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : (0 : ℤ) + b - ((b - 1 : ℕ) : ℤ) = 1 := by omega
  rw [c, H_digit hb (by omega), ite_eq_left (by omega), e, H_one_one hb,
    Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  field_simp
  ring

end Papers.arxiv_2612_12249
