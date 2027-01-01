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

public import Papers.arxiv_2612_42617.InstanceGainMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The variance cost of the mean coordinate gains -/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- Integrated Cauchy–Schwarz with extended nonnegative moments. This includes
the case in which one of the moments vanishes and the other is infinite. -/
private theorem ofReal_sq_integral_le_moment_product {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b g : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha₀ : ∀ x, 0 ≤ a x) (hg : ∀ x, (g x) ^ 2 ≤ a x * b x) :
    ENNReal.ofReal ((∫ x, g x ∂μ)^2) ≤
      (∫⁻ x, ENNReal.ofReal (a x) ∂μ) * ∫⁻ x, ENNReal.ofReal (b x) ∂μ := by
  have hsq (t : ℝ) : ‖t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t^2) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg t), sq_abs]
  have hhalf : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  rw [← hsq, ← ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2 : ℝ)),
    ENNReal.mul_rpow_of_nonneg _ _ hhalf]
  apply (eNorm_integral_le_lintegral_eNorm g).trans
  refine (lintegral_mono (fun x => ?_)).trans
    (ENNReal.lintegral_mul_norm_pow_le ha.ennreal_ofReal.aemeasurable
      hb.ennreal_ofReal.aemeasurable hhalf hhalf (by norm_num))
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hhalf,
    ENNReal.le_rpow_inv_iff (by norm_num : 0 < (2 : ℝ)), hsq,
    ← ENNReal.ofReal_mul (ha₀ x)]
  exact ENNReal.ofReal_le_ofReal (hg x)

private theorem measurable_sampleFilter_diagonal {n p : ℕ} {g : ℝ → ℝ}
    (hg : Measurable g) (i : Fin p) :
    Measurable (fun X : Design n p => (cfc g (sampleCovariance X)) i i) := by
  have hm := measurable_matrixSpectralFilter (p :=
    p) (continuous_sampleCovariance (n := n)).measurable
    (fun X => (sampleCovariance_posSemidef X).isHermitian) hg
  exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hm)

/-- Gaussian design variance controls the squared mean gain of every coordinate,
even for unbounded Borel filters and singular population covariance. -/
theorem gaussian_meanGain_variance_lower {n p : ℕ} (hn : 0 < n)
    {s : Fin p → ℝ} (hs : ∀ i, 0 ≤ s i) {f : ℝ → ℝ} (hf : Measurable f)
    {v : ℝ} (hv : 0 ≤ v) :
    ENNReal.ofReal (∑ i, v / n * (∫ X,
        (cfc (fun t : ℝ => t * f t) (sampleCovariance X)) i i ∂gaussianRows n (diagonal s))^2) ≤
      ∫⁻ X, ENNReal.ofReal (v / n *
        (diagonal s * cfc (fun t : ℝ => t * (f t)^2) (sampleCovariance X)).trace)
        ∂gaussianRows n (diagonal s) := by
  let ρ := gaussianRows n (diagonal s)
  let w := v / (n : ℝ)
  let G (X : Design n p) := cfc (fun t : ℝ => t * f t) (sampleCovariance X)
  let V (X : Design n p) := cfc (fun t : ℝ => t * (f t)^2) (sampleCovariance X)
  have hw : 0 ≤ w := div_nonneg hv (Nat.cast_nonneg n)
  have hVentry (i : Fin p) : Measurable (fun X => V X i i) :=
    measurable_sampleFilter_diagonal (measurable_id.mul (hf.pow_const 2)) i
  have hV₀ (X : Design n p) (i : Fin p) : 0 ≤ V X i i :=
    coordinate_filterVariance_nonneg (sampleCovariance_posSemidef X) f i
  have htrace (X : Design n p) : ENNReal.ofReal (w * (diagonal s * V X).trace) =
      ∑ i, ENNReal.ofReal (w * (s i * V X i i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, diagonal_mul, Finset.mul_sum]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hw (mul_nonneg (hs i) (hV₀ X i))
  change ENNReal.ofReal (∑ i, w * (∫ X, G X i i ∂ρ)^2) ≤
    ∫⁻ X, ENNReal.ofReal (w * (diagonal s * V X).trace) ∂ρ
  simp_rw [htrace]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hw (sq_nonneg _)),
    lintegral_finsetSum Finset.univ (f := fun i X => ENNReal.ofReal (w * (s i * V X i i)))
      (fun i _ => (measurable_const.mul (measurable_const.mul
      (hVentry i))).ennreal_ofReal)]
  apply Finset.sum_le_sum
  intro i _
  have hS₀ (X : Design n p) : 0 ≤ sampleCovariance X i i :=
    (sampleCovariance_posSemidef X).diag_nonneg
  have hS : (∫⁻ X, ENNReal.ofReal (sampleCovariance X i i) ∂ρ) = ENNReal.ofReal (s i) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sampleCovariance_diag_gaussianRows n s i)
      (ae_of_all _ hS₀), integral_sampleCovariance_diag_gaussianRows hn hs i]
  have hcoord := ofReal_sq_integral_le_moment_product (μ := ρ)
    (a := fun X => sampleCovariance X i i) (b := fun X => V X i i) (g := fun X => G X i i)
    ((measurable_pi_apply i).comp ((measurable_pi_apply i).comp
      continuous_sampleCovariance.measurable))
    (hVentry i) hS₀ (fun X => coordinate_filterGain_sq_le (sampleCovariance_posSemidef X) f i)
  rw [hS] at hcoord
  simp_rw [ENNReal.ofReal_mul hw, ENNReal.ofReal_mul (hs i)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right hcoord _

/-- Finite variance at positive noise makes each diagonal gain integrable. On a
zero population coordinate the gain vanishes almost surely. -/
theorem integrable_coordinate_filterGain_of_variance_ne_top {n p : ℕ} (hn : 0 < n)
    {s : Fin p → ℝ} (hs : ∀ i, 0 ≤ s i) {f : ℝ → ℝ} (hf : Measurable f)
    {v : ℝ} (hv : 0 < v)
    (hvar : (∫⁻ X, ENNReal.ofReal (v / n *
      (diagonal s * cfc (fun t : ℝ => t * (f t)^2) (sampleCovariance X)).trace)
        ∂gaussianRows n (diagonal s)) ≠ ⊤) (i : Fin p) :
    Integrable (fun X : Design n p => (cfc (fun t : ℝ => t * f t) (sampleCovariance X)) i i)
      (gaussianRows n (diagonal s)) := by
  let ρ := gaussianRows n (diagonal s)
  let w := v / (n : ℝ)
  let V (X : Design n p) := cfc (fun t : ℝ => t * (f t)^2) (sampleCovariance X)
  rcases (hs i).eq_or_lt with hi | hi
  · apply (integrable_zero (Design n p) ℝ ρ).congr
    filter_upwards [ae_coordinate_filterGain_eq_zero hn hs hi.symm] with X hX using (hX f).symm
  have hw : 0 < w := div_pos hv (Nat.cast_pos.mpr hn)
  have hwV (X : Design n p) (j : Fin p) : 0 ≤ w * s j * V X j j :=
    mul_nonneg (mul_nonneg hw.le (hs j)) (coordinate_filterVariance_nonneg
      (sampleCovariance_posSemidef X) f j)
  have hterm : (∫⁻ X, ENNReal.ofReal (w * s i * V X i i) ∂ρ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hvar (lintegral_mono fun X => ENNReal.ofReal_le_ofReal ?_)
    change w * s i * V X i i ≤ w * (diagonal s * V X).trace
    simpa only [Matrix.trace, Matrix.diag_apply, diagonal_mul, Finset.mul_sum, mul_assoc] using
      (Finset.single_le_sum (f := fun j => w * s j * V X j j)
        (fun j _ => hwV X j) (Finset.mem_univ i))
  have hVm : Measurable (fun X => V X i i) :=
    measurable_sampleFilter_diagonal (measurable_id.mul (hf.pow_const 2)) i
  have hVi : Integrable (fun X => V X i i) ρ :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (mul_pos hw hi).ne') _).mp
      ((lintegral_ofReal_ne_top_iff_integrable (measurable_const.mul hVm).aestronglyMeasurable
        (ae_of_all _ fun X => hwV X i)).mp hterm)
  apply ((integrable_sampleCovariance_diag_gaussianRows n s i).add hVi).mono'
    (measurable_sampleFilter_diagonal (measurable_id.mul hf) i).aestronglyMeasurable
  apply ae_of_all
  intro X
  let g := (cfc (fun t : ℝ => t * f t) (sampleCovariance X)) i i
  change ‖g‖ ≤ sampleCovariance X i i + V X i i
  rw [Real.norm_eq_abs]
  have hsq : |g|^2 ≤ sampleCovariance X i i * V X i i := by
    rw [sq_abs]
    exact coordinate_filterGain_sq_le (sampleCovariance_posSemidef X) f i
  have h := two_mul_le_add_of_sq_le_mul (sampleCovariance_posSemidef X).diag_nonneg
    (coordinate_filterVariance_nonneg (sampleCovariance_posSemidef X) f i) hsq
  linarith [abs_nonneg g]

end Papers.arxiv_2612_42617
