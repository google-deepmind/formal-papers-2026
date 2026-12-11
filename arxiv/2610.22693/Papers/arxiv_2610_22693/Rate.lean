/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Defs

/-!
# Elementary facts about the rate `ε_{N,L}` (arXiv:2610.22693v1)

Elementary facts about the base `N² L² log N` and the rate `ε_{N,L} = (N² L² log N)^{-s/D}` of
Theorem 3.1 for `N ≥ 2`, `L ≥ 1`, shared by the proofs of Theorem 3.2, Corollary 3.3 and the
non-vacuity witnesses:

* `half_le_log` : `log N ≥ 1/2`;
* `two_le_rateBase` : `N² L² log N ≥ 2`;
* `approxRate_pos`, `approxRate_lt_one` : `0 < ε_{N,L} < 1` (for `s > 0`, `D ≥ 1`);
* `approxRate_rpow` : `ε_{N,L}^{-D/s} = N² L² log N`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22693

/-- For `N ≥ 2`, `log N ≥ 1/2`. -/
theorem half_le_log {N : ℕ} (hN : 2 ≤ N) : 1 / 2 ≤ Real.log N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < N)
  have hinv : (N : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The base `N² L² log N` of the rate `ε_{N,L}` is at least `2` for `N ≥ 2`, `L ≥ 1`. -/
theorem two_le_rateBase {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    2 ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog := half_le_log hN
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  calc (2 : ℝ) = 4 * 1 * (1 / 2) := by norm_num
    _ ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N := by gcongr

/-- The rate `ε_{N,L}` is positive for `N ≥ 2`, `L ≥ 1`. -/
theorem approxRate_pos (s : ℝ) (D : ℕ) {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    0 < approxRate s D N L :=
  Real.rpow_pos_of_pos (by linarith [two_le_rateBase hN hL]) _

/-- **Non-trivial error bound.** For `s > 0`, `D ≥ 1`, `N ≥ 2`, `L ≥ 1`, the rate
`ε_{N,L} = (N² L² log N)^{-s/D}` of Theorem 3.1 is strictly less than `1`. -/
theorem approxRate_lt_one (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) (N L : ℕ) (hN : 2 ≤ N)
    (hL : 1 ≤ L) : approxRate s D N L < 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [two_le_rateBase hN hL])
    (by rw [neg_div]; exact neg_neg_of_pos (div_pos hs hD'))

/-- Inverting the rate: `ε_{N,L}^{-D/s} = N² L² log N` for `s > 0`, `D ≥ 1`, `N ≥ 2`,
`L ≥ 1`. -/
theorem approxRate_rpow (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) {N L : ℕ}
    (hN : 2 ≤ N) (hL : 1 ≤ L) :
    approxRate s D N L ^ (-((D : ℝ) / s)) = (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold approxRate
  rw [← Real.rpow_mul (by linarith [two_le_rateBase hN hL])]
  have h : -s / (D : ℝ) * -((D : ℝ) / s) = 1 := by field_simp
  rw [h, Real.rpow_one]

end Papers.arxiv_2610_22693
