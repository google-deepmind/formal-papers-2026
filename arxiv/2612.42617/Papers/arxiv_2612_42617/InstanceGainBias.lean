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

public import Papers.arxiv_2612_42617.SpectralBiasRotation
import Mathlib.Probability.Moments.Variance

/-! # Mean diagonal spectral gains and prediction bias -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- Reflect all axes except the chosen axis. Two copies of the bias coordinate,
evaluated before and after reflection, cancel every off-diagonal gain. -/
private theorem reflected_bias_coordinate (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i)
    (f : ℝ → ℝ) (β : Feature p) (i : Fin p) :
    ∃ T : Design n p → Design n p,
      MeasurePreserving T (gaussianRows n (diagonal s)) (gaussianRows n (diagonal s)) ∧
      ∀ X, spectralBias f β X i + spectralBias f β (T X) i =
        2 * β i * (cfc (fun t => t * f t) (sampleCovariance X) i i - 1) := by
  classical
  let e (j : Fin p) : ℝ := if j = i then 1 else -1
  let U : Covariance p := diagonal e
  have hU : U * Uᵀ = 1 := by
    rw [show Uᵀ = diagonal e from diagonal_transpose _, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    by_cases h : j = i <;> simp [e, h]
  have hK : U * diagonal s * Uᵀ = diagonal s := by
    simp only [U, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : j = i <;> simp [e, h]
  refine ⟨transformRows U, ⟨(continuous_transformRows U).measurable, ?_⟩, ?_⟩
  · rw [gaussianRows_map_transformRows n U (posSemidef_diagonal_iff.mpr hs), hK]
  intro X
  let G := cfc (fun t => t * f t) (sampleCovariance X)
  have hrot : cfc (fun t => t * f t) (sampleCovariance (transformRows U X)) - 1 =
      U * (G - 1) * Uᵀ := by
    rw [sampleCovariance_transformRows,
      cfc_orthogonal_conjugation U hU (sampleCovariance_posSemidef X).isHermitian,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
  change ((G - 1) *ᵥ β.ofLp) i + ((_ - 1) *ᵥ β.ofLp) i = _
  rw [hrot]
  simp only [U, diagonal_transpose, mulVec, dotProduct, mul_diagonal, diagonal_mul,
    show e i = 1 by simp [e], one_mul, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j : Fin p, if j = i then 2 * β i * ((G - 1) i i) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [e]
        ring
      · simp [e, h]
        ring
    _ = _ := by simp [G]

/-- Jensen's inequality after reflection. Finiteness of the coordinate's second
moment suffices to integrate both reflected copies and recover the diagonal gain. -/
private theorem reflected_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {b g : Ω → ℝ} (hb : Measurable b) (a : ℝ)
    (hpair : ∀ x, b x + b (T x) = 2 * a * (g x - 1)) :
    ENNReal.ofReal (a^2 * (1 - ∫ x, g x ∂μ)^2) ≤ ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂μ := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases ht : (∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂μ) = ∞
  · simp [ht]
  have hnn : 0 ≤ᵐ[μ] fun x => b x ^ 2 := ae_of_all _ (fun x => sq_nonneg (b x))
  have hsq : Integrable (fun x => b x ^ 2) μ :=
    ⟨(hb.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.2 ht)⟩
  have hLp := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).2 hsq
  have hb₁ := hLp.integrable one_le_two
  have hbr : Integrable (fun x => b (T x)) μ :=
    (hLp.comp_measurePreserving hT).integrable one_le_two
  have hmean : (∫ x, b (T x) ∂μ) = ∫ x, b x ∂μ := by
    rw [← integral_map hT.measurable.aemeasurable (hb.aestronglyMeasurable), hT.map_eq]
  have hg : g = fun x => (b x + b (T x)) / (2 * a) + 1 := by
    funext x
    rw [hpair]
    field_simp
    ring
  have hquot : Integrable (fun x => (b x + b (T x)) / (2 * a)) μ :=
    (hb₁.add hbr).div_const _
  have he : (∫ x, g x ∂μ) = (∫ x, b x ∂μ) / a + 1 := by
    rw [hg, integral_add hquot (integrable_const (1 : ℝ)),
      integral_div, integral_add hb₁ hbr, hmean, integral_const]
    simp
    ring
  rw [he, show a ^ 2 * (1 - ((∫ x, b x ∂μ) / a + 1)) ^ 2 = (∫ x, b x ∂μ)^2 by
    field_simp
    ring, ← ofReal_integral_eq_lintegral_ofReal hsq hnn]
  apply ENNReal.ofReal_le_ofReal
  exact sub_nonneg.mp ((variance_eq_sub hLp) ▸ variance_nonneg b μ)

/-- For any measurable spectral filter, the expected diagonal-design prediction bias
dominates the population-coordinate bias evaluated at the mean diagonal gains. -/
theorem gaussian_meanGain_bias_lower (n : ℕ) (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i)
    (β : Feature p) {f : ℝ → ℝ} (hf : Measurable f) :
    ENNReal.ofReal (∑ i, s i * (β i)^2 *
      (1 - ∫ X, cfc (fun t => t * f t) (sampleCovariance X) i i
        ∂gaussianRows n (diagonal s))^2) ≤
      ∫⁻ X, ENNReal.ofReal (quadraticLoss (diagonal s) (spectralBias f β X))
        ∂gaussianRows n (diagonal s) := by
  let μ := gaussianRows n (diagonal s)
  let g (i : Fin p) (X : Design n p) := cfc (fun t => t * f t) (sampleCovariance X) i i
  let b (i : Fin p) (X : Design n p) := spectralBias f β X i
  have hβ : Measurable (fun X : Design n p => spectralBias f β X) := by
    simpa only [← linearResponseBias_spectralWeights] using!
      measurable_linearResponseBias (measurable_spectralWeights hf) β
  have hb (i : Fin p) : Measurable (b i) := by
    dsimp only [b]
    fun_prop
  have hloss (X : Design n p) : quadraticLoss (diagonal s) (spectralBias f β X) =
      ∑ i, s i * (b i X)^2 := by
    simp only [quadraticLoss, dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b]
    ring
  change ENNReal.ofReal (∑ i, s i * (β i)^2 * (1 - ∫ X, g i X ∂μ)^2) ≤
    ∫⁻ X, ENNReal.ofReal (quadraticLoss (diagonal s) (spectralBias f β X)) ∂μ
  simp_rw [hloss, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hs i) (sq_nonneg _))]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (mul_nonneg (hs i)
    (sq_nonneg _)) (sq_nonneg _)),
    lintegral_finsetSum (f := fun i X => ENNReal.ofReal (s i * b i X ^ 2)) _ (fun i _ =>
      (measurable_const.mul ((hb i).pow_const 2)).ennreal_ofReal)]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨T, hT, hpair⟩ := reflected_bias_coordinate (n := n) s hs f β i
  simp_rw [mul_assoc, ENNReal.ofReal_mul (hs i)]
  rw [lintegral_const_mul _ ((hb i).pow_const 2).ennreal_ofReal]
  exact mul_le_mul_right (reflected_mean_sq_le hT (hb i) (β i) hpair) _

end Papers.arxiv_2612_42617
