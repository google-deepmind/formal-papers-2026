/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.SharpChiCutoff
import Mathlib.Analysis.Real.Sqrt

/-! # The entropy margin at the rectangular Gaussian cutoff -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- For a tall matrix, the net entropy in dimension p is paid for even when
p/n tends to zero. The constant part of the cutoff gives the margin in that case. -/
theorem gaussianCutoff_tall_exponent {n p : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hpn : p ≤ n) :
    p * Real.log 9 - n * chiDeviationRate ((7/8) * ((2 + Real.sqrt (p/n))^2 - 1))
      ≤ -(n/1024) := by
  let r := Real.sqrt (p/n)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = p/n := Real.sq_sqrt (div_nonneg hp hn.le)
  have hrn : r^2 * n = p := (eq_div_iff hn.ne').mp hr2
  have hr1 : r ≤ 1 := by
    have h := (div_le_one hn).mpr hpn
    nlinarith [sq_nonneg (r-1)]
  have hr2le : r^2 ≤ 1 := hr2.trans_le ((div_le_one hn).mpr hpn)
  let z := (7/8 : ℝ) * ((2+r)^2-1)
  change p * Real.log 9 - n * chiDeviationRate z ≤ _
  have hrate : (9/4)*r^2 ≤ chiDeviationRate z := by
    apply (chiDeviationRate_aspect_lower hr hr1).trans
    apply chiDeviationRate_mono (by positivity)
    dsimp [z]
    nlinarith
  have hlarge : (9/4)*p ≤ n * chiDeviationRate z := by
    calc _ = n*((9/4)*r^2) := by rw [← hrn]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hrate hn.le
  have hlog := log_nine_le_cutoff_margin
  by_cases hm : n/4 ≤ p
  · linarith [mul_le_mul_of_nonneg_left hlog hp]
  · have hbase : 9/16 ≤ chiDeviationRate z := by
      apply chiDeviationRate_base_lower.trans
      apply chiDeviationRate_mono (by norm_num)
      dsimp [z]
      nlinarith [sq_nonneg r]
    have hl : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    have hent := mul_le_mul_of_nonneg_right (le_of_not_ge hm) hl
    nlinarith [mul_le_mul_of_nonneg_left hbase hn.le,
      mul_le_mul_of_nonneg_left hlog (show 0 ≤ n/4 by positivity)]

/-- For a wide matrix the transpose has n columns. Its quarter-net therefore
costs at most n log 9 in the Chernoff exponent. -/
theorem gaussianCutoff_wide_exponent {n p : ℝ} (hn : 0 < n) (hnp : n ≤ p) :
    n * Real.log 9 - p * chiDeviationRate ((7/8) * ((1 + 2*Real.sqrt (n/p))^2 - 1))
      ≤ -(n/1024) := by
  have hp := hn.trans_le hnp
  let r := Real.sqrt (n/p)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = n/p := Real.sq_sqrt (div_nonneg hn.le hp.le)
  have hrp : r^2 * p = n := (eq_div_iff hp.ne').mp hr2
  have hr1 : r ≤ 1 := by
    have h := (div_le_one hp).mpr hnp
    nlinarith [sq_nonneg (r-1)]
  have hz : (1 + 2*r)^2 - 1 = 4*r + 4*r^2 := by ring
  change n * Real.log 9 - p * chiDeviationRate ((7/8) * ((1+2*r)^2-1)) ≤ _
  rw [hz]
  have hrate := mul_le_mul_of_nonneg_left (chiDeviationRate_aspect_lower hr hr1) hp.le
  have heq : p*((9/4)*r^2) = (9/4)*n := by rw [← hrp]; ring
  rw [heq] at hrate
  linarith [mul_le_mul_of_nonneg_left log_nine_le_cutoff_margin hn.le]

/-- Rescaling the tall-side cutoff after transposing gives the original cutoff. -/
theorem gaussianCutoff_transpose_scale {n p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    (n/p) * (2+Real.sqrt (p/n))^2 = (1+2*Real.sqrt (n/p))^2 := by
  let r := Real.sqrt (n/p)
  let t := Real.sqrt (p/n)
  have hrt : r*t = 1 := by
    rw [show r*t = Real.sqrt ((n/p)*(p/n)) by exact
      (Real.sqrt_mul (div_nonneg hn.le hp.le) _).symm]
    rw [show (n/p)*(p/n) = 1 by field_simp, Real.sqrt_one]
  have hr2 : r^2 = n/p := Real.sq_sqrt (div_nonneg hn.le hp.le)
  change (n/p)*(2+t)^2 = (1+2*r)^2
  rw [← hr2, ← mul_pow, mul_add, hrt]
  ring

end Papers.arxiv_2612_42617
