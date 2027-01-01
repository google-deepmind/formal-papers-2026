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

public import Papers.arxiv_2612_42617.SharpRayleighNet
public import Papers.arxiv_2612_42617.SharpChiSquare

/-! # An explicit top sample eigenvalue tail for a standard Gaussian design -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix.Norms.L2Operator MatrixOrder ENNReal

namespace Papers.arxiv_2612_42617

/-- A union bound over a quarter-net combines the centered Rayleigh quotient
approximation with the chi-square Chernoff rate in each unit direction. -/
theorem gaussianRows_unit_net_operator_tail {n p : ℕ} (hn : 0 < n) {s : ℝ} (hs : 1 < s) :
    gaussianRows n (1 : Covariance p) {X | s < ‖sampleCovariance X‖} ≤
      ENNReal.ofReal (2 * Real.exp ((p : ℝ) * Real.log 9 -
        (n : ℝ) * chiDeviationRate ((7/8) * (s-1)))) := by
  classical
  let z := (7/8 : ℝ) * (s - 1)
  have hz : 0 < z := mul_pos (by norm_num) (sub_pos.mpr hs)
  obtain ⟨N, hcard, hunit, hnet⟩ := exists_sharp_quarter_net p
  let bad (v : Feature p) := {X : Design n p | z < |quadraticLoss (sampleCovariance X - 1) v|}
  have hone : ‖(1 : Covariance p)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp
  have hsub : {X : Design n p | s < ‖sampleCovariance X‖} ⊆ ⋃ v ∈ N, bad v := by
    intro X hX
    by_contra hno
    have hb (v : Feature p) (hv : v ∈ N) : |quadraticLoss (sampleCovariance X - 1) v| ≤ z :=
      le_of_not_gt fun he => hno (mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv, he⟩⟩)
    have hcov := hnet (sampleCovariance X - 1)
      ((sampleCovariance_posSemidef X).isHermitian.sub Matrix.isHermitian_one) z hz.le hb
    have htri := norm_add_le (sampleCovariance X - 1) (1 : Covariance p)
    rw [sub_add_cancel] at htri
    change s < ‖sampleCovariance X‖ at hX
    dsimp [z] at hcov
    linarith
  calc
    _ ≤ gaussianRows n (1 : Covariance p) (⋃ v ∈ N, bad v) := measure_mono hsub
    _ ≤ ∑ v ∈ N, gaussianRows n (1 : Covariance p) (bad v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ N, ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * chiDeviationRate z)) :=
      Finset.sum_le_sum fun v hv =>
        gaussianRows_identity_directional_sharp_tail hn v (hunit v hv) hz
    _ = (N.card : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * chiDeviationRate z)) := by simp
    _ ≤ (9 : ℝ≥0∞)^p * ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * chiDeviationRate z)) := by
      gcongr
      exact_mod_cast hcard
    _ = _ := by
      rw [show (9 : ℝ≥0∞)^p = ENNReal.ofReal ((9 : ℝ)^p) by simp,
        ← ENNReal.ofReal_mul (by positivity), show (9 : ℝ)^p = Real.exp ((p : ℝ) * Real.log 9) by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)],
        sub_eq_add_neg, Real.exp_add, neg_mul]
      congr 1
      ring

end Papers.arxiv_2612_42617
