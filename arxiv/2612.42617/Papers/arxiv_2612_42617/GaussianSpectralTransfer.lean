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

public import Papers.arxiv_2612_42617.CovarianceConcentration

/-!
# Spectral reduction of Gaussian covariance tails

An orthogonal change of rows conjugates the sample covariance, preserving both
its Euclidean operator norm and trace. A diagonal Gaussian design is itself a
coordinatewise scaling of a standard design, also for zero eigenvalues.
-/

@[expose] public section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- A diagonal covariance tail with a fixed numerical constant implies the general
Gaussian effective-rank inequality with the very same constant. -/
theorem gaussianEffectiveRankTail_of_diagonal {C : ℝ}
    (hdiag : ∀ {n p : ℕ} (d : Fin p → ℝ), 0 < n → (∀ i, 0 ≤ d i) →
      CovarianceTailBound (gaussianRows n (diagonal d)) (fun X => ‖sampleCovariance X - diagonal d‖)
        (C * ‖diagonal d‖) ((diagonal d).trace / ‖diagonal d‖) n) :
          GaussianEffectiveRankTail C := by
  intro n p B hn hB
  let d := hB.isHermitian.eigenvalues
  let D := diagonal d
  let U := hB.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Covariance p) U
  have hBD : B = φ D := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hB.isHermitian.spectral_theorem
  have hφ (A : Covariance p) : φ A = (U : Covariance p) * A * (U : Covariance p)ᵀ := by
    simp [φ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  have hnorm (A : Covariance p) : ‖φ A‖ = ‖A‖ := by
    simp only [φ, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have htrace : B.trace = D.trace := by
    rw [hBD]
    simp only [φ, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hnormB : ‖B‖ = ‖D‖ := hBD ▸ hnorm D
  have hlaw : (gaussianRows n D).map (transformRows (U : Covariance p)) = gaussianRows n B := by
    rw [gaussianRows_map_transformRows n _ (posSemidef_diagonal_iff.mpr hB.eigenvalues_nonneg)]
    exact congrArg (gaussianRows n) (hBD.trans (hφ D)).symm
  have herr (X : Design n p) : ‖sampleCovariance (transformRows (U : Covariance p) X) - B‖ =
      ‖sampleCovariance X - D‖ := by
    rw [sampleCovariance_transformRows, hBD, ← hφ, ← map_sub, hnorm]
  intro u hu
  let a := covarianceThreshold (C * ‖B‖) (B.trace / ‖B‖) n u
  let E := {X : Design n p | a < ‖sampleCovariance X - B‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_sampleCovariance.sub
    continuous_const).norm.measurable
  change gaussianRows n B E ≤ _
  rw [← hlaw, Measure.map_apply (continuous_transformRows _).measurable hE]
  have he : transformRows (U : Covariance p) ⁻¹' E = {X : Design n p | a <
    ‖sampleCovariance X - D‖} := by
    ext X; exact (congrArg (a < ·) (herr X)).to_iff
  rw [he]
  simpa only [a, hnormB, htrace, D] using hdiag d hn hB.eigenvalues_nonneg u hu

/-- Scaling standard Gaussian coordinates by the population square roots gives
an exact equality of matrix laws for the centered sample covariance. -/
theorem gaussianRows_diagonal_centered_map {n p : ℕ} (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i) :
    let W := diagonal (fun i => Real.sqrt (d i))
    (gaussianRows n (diagonal d)).map (fun X => sampleCovariance X - diagonal d) =
      (gaussianRows n (1 : Covariance p)).map (fun X => W * (sampleCovariance X - 1) * W) := by
  intro W
  have hW : Wᵀ = W := diagonal_transpose _
  have hD : W * 1 * Wᵀ = diagonal d := by
    rw [hW, Matrix.mul_one, show W = diagonal (fun i =>
      Real.sqrt (d i)) from rfl, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hd i))
  have hm : Measurable (fun X : Design n p => sampleCovariance X - diagonal d) := by fun_prop
  have hlaw := gaussianRows_map_transformRows (K := (1 : Covariance p)) n W PosSemidef.one
  rw [hD] at hlaw
  rw [← hlaw, Measure.map_map hm (continuous_transformRows W).measurable]
  congr 1; funext X
  simp only [Function.comp_apply, sampleCovariance_transformRows, ← hD,
    hW, Matrix.mul_sub, Matrix.sub_mul]

/-- Transfer a tail proved for the weighted standard-design error to the ordinary
diagonal Gaussian design. No constants or dimensions change. -/
theorem covarianceTailBound_diagonal_of_standard {n p : ℕ} (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    {C r : ℝ} (h : let W := diagonal (fun i => Real.sqrt (d i))
      CovarianceTailBound (gaussianRows n (1 : Covariance p)) (fun X => ‖W *
        (sampleCovariance X - 1) * W‖) C r n) :
    CovarianceTailBound (gaussianRows n (diagonal d)) (fun X =>
      ‖sampleCovariance X - diagonal d‖) C r n := by
  intro u hu
  let E := {A : Covariance p | covarianceThreshold C r n u < ‖A‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const measurable_norm
  let W := diagonal (fun i => Real.sqrt (d i))
  have hm : Measurable (fun X : Design n p => sampleCovariance X - diagonal d) := by fun_prop
  have hm' : Measurable (fun X : Design n p => W * (sampleCovariance X - 1) * W) :=
    ((continuous_const.matrix_mul (continuous_sampleCovariance.sub continuous_const)).matrix_mul
      continuous_const).measurable
  have he := congrArg (fun μ : Measure (Covariance p) =>
    μ E) (gaussianRows_diagonal_centered_map (n := n) d hd)
  rw [Measure.map_apply hm hE, Measure.map_apply hm' hE] at he
  exact he.le.trans (h u hu)

end Papers.arxiv_2612_42617
