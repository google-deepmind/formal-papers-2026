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

public import Papers.arxiv_2612_42617.InstanceWindowProjection
public import Papers.arxiv_2612_42617.InstanceComparator

/-! # Prediction bias from a residual on a spectral window -/

@[expose] public section

open Matrix MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

private theorem window_loss_mono {A B : Covariance p} (h : A ≤ B) (v : Feature p) :
    quadraticLoss A v ≤ quadraticLoss B v := by
  have hq := quadraticLoss_nonneg (Matrix.le_iff.mp h) v
  simpa only [quadraticLoss, sub_mulVec, dotProduct_sub, sub_nonneg] using hq

private theorem residual_projector_order {S : Covariance p} (hS : S.IsHermitian)
    {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} {J : Set ℝ}
    (hres : ∀ u ∈ J, 1 / 4 ≤ |1 - filterResponse f (c * u)|) :
    (1/16 : ℝ) • cfc (J.indicator (fun _ => (1 : ℝ))) (c⁻¹ • S) ≤
      (cfc (filterResponse f) S - 1)^2 := by
  let w := J.indicator (fun _ => (1 : ℝ))
  have hR : cfc (filterResponse f) S - 1 = cfc (fun t => filterResponse f t - 1) S := by
    rw [← cfc_const_one ℝ S hS.isSelfAdjoint,
      ← cfc_sub _ _ _ (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)]
  change (1/16 : ℝ) • cfc w (c⁻¹ • S) ≤ _
  rw [cfc_smul_covariance hS c⁻¹ w, ← cfc_const_mul _ _ _ (continuousOn_matrixSpectrum _ _), hR,
    ← cfc_pow _ 2 _ (continuousOn_matrixSpectrum _ _) hS.isSelfAdjoint]
  apply cfc_mono _ (continuousOn_matrixSpectrum _ _) (continuousOn_matrixSpectrum _ _)
  intro t _
  by_cases hu : c⁻¹*t ∈ J
  · have hr := hres (c⁻¹*t) hu
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hr
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hr 2
    rw [sq_abs] at hsq
    simp only [w, indicator_of_mem hu, mul_one]
    nlinarith
  · simpa only [w, indicator_of_notMem hu, mul_zero] using sq_nonneg (filterResponse f t - 1)

/-- A response residual of magnitude at least one quarter bounds the prediction bias
below by the signal energy in the corresponding normalized sample spectral window. -/
theorem window_spectralBias_lower (s : Fin p → ℝ) {c : ℝ} (hc : 0 < c)
    (hs : ∀ i, c ≤ s i) (β : Feature p) (X : Design n p) {f : ℝ → ℝ} {J : Set ℝ}
    (hres : ∀ u ∈ J, 1 / 4 ≤ |1 - filterResponse f (c * u)|) :
    c/16 * quadraticLoss (cfc (J.indicator (fun _ => (1 : ℝ))) (c⁻¹ • sampleCovariance X)) β ≤
      quadraticLoss (diagonal s) (spectralBias f β X) := by
  let S := sampleCovariance X
  let R := cfc (filterResponse f) S - 1
  let P := cfc (J.indicator (fun _ => (1 : ℝ))) (c⁻¹ • S)
  let b := spectralBias f β X
  have h₁ : (1/16 : ℝ) * quadraticLoss P β ≤ quadraticLoss (R^2) β := by
    simpa only [quadraticLoss, smul_mulVec, dotProduct_smul, smul_eq_mul] using
      window_loss_mono (residual_projector_order (sampleCovariance_posSemidef
        X).isHermitian hc hres) β
  have hT : Rᵀ = R :=
    ((show IsSelfAdjoint (cfc (filterResponse f) S) from cfc_predicate _ _).sub
      (IsSelfAdjoint.one (Covariance p))).isHermitian.isSymm.eq
  have h₂ : quadraticLoss (R^2) β = quadraticLoss 1 b := by
    change β.ofLp ⬝ᵥ (R^2 *ᵥ β.ofLp) = (R *ᵥ β.ofLp) ⬝ᵥ ((1 : Covariance p) *ᵥ (R *ᵥ β.ofLp))
    rw [one_mulVec, pow_two, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hT]
  have h₃ : c * quadraticLoss 1 b ≤ quadraticLoss (diagonal s) b := by
    simp only [quadraticLoss, one_mulVec, mulVec_diagonal, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_left_comm (b.ofLp i) (s i)] using
      mul_le_mul_of_nonneg_right (hs i) (mul_self_nonneg (b.ofLp i))
  change c/16 * quadraticLoss P β ≤ quadraticLoss (diagonal s) b
  rw [h₂] at h₁
  calc
    _ = c * (1/16 * quadraticLoss P β) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ hc.le).trans h₃

/-- In a diagonal Gaussian design, the expected prediction bias controls the sum of
the squared signal coordinates weighted by their expected spectral window masses.
The window projector is bounded even for filters with infinite expected bias. -/
theorem gaussian_window_bias_lower (n : ℕ) (s : Fin p → ℝ) {c : ℝ} (hc : 0 < c)
    (hs : ∀ i, c ≤ s i) (β : Feature p) {f : ℝ → ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hres : ∀ u ∈ J, 1 / 4 ≤ |1 - filterResponse f (c * u)|) :
    ENNReal.ofReal (c/16 * ∑ i, (β i)^2 * ∫ X, coordinateWindowMass
      (c⁻¹ • sampleCovariance X) i J ∂gaussianRows n (diagonal s)) ≤
      ∫⁻ X, ENNReal.ofReal (quadraticLoss (diagonal s) (spectralBias f β X))
        ∂gaussianRows n (diagonal s) := by
  let ρ := gaussianRows n (diagonal s)
  let q (X : Design n p) :=
    quadraticLoss (cfc (J.indicator (fun _ => (1 : ℝ))) (c⁻¹ • sampleCovariance X)) β
  have hs₀ (i : Fin p) := hc.le.trans (hs i)
  have hq : Integrable q ρ := integrable_quadraticLoss_windowProjection n s hs₀ c⁻¹ β hJ
  have hq₀ (X : Design n p) : 0 ≤ q X := by
    apply quadraticLoss_nonneg
    exact (cfc_nonneg (fun t _ => J.indicator_nonneg (fun _ _ => zero_le_one) t)).posSemidef
  rw [← integral_quadraticLoss_windowProjection n s hs₀ c⁻¹ β hJ]
  change ENNReal.ofReal (c/16 * ∫ X, q X ∂ρ) ≤ _
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hq.const_mul _)
    (ae_of_all _ (fun X => mul_nonneg (by positivity) (hq₀ X)))]
  exact lintegral_mono fun X => ENNReal.ofReal_le_ofReal
    (window_spectralBias_lower s hc hs β X hres)

end Papers.arxiv_2612_42617
