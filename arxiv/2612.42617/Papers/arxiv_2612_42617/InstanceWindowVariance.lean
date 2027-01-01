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

public import Papers.arxiv_2612_42617.InstanceComparator
public import Papers.arxiv_2612_42617.InstanceWindowProjection

/-! # The large-response branch on a measurement window -/

@[expose] public section

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2612_42617

/-- An eigenvalue with rescaled location in the window contributes at least
`1 / (16 * hi)` after weighting its variance by the covariance floor. -/
private theorem window_indicator_le_varianceKernel {lo hi c : ℝ} (hc : 0 < c)
    (hlo : 0 < lo) {f : ℝ → ℝ}
    (hresponse : ∀ u ∈ Icc lo hi, 1 / 4 ≤ |filterResponse f (c * u)|)
    (t : ℝ) (ht : 0 ≤ t) :
    1 / (16 * hi) * (Icc lo hi).indicator (fun _ => (1 : ℝ)) (c⁻¹ * t) ≤
      c * (t * (f t)^2) := by
  let u := c⁻¹ * t
  have hcu : c * u = t := by simp [u, hc.ne']
  by_cases hu : u ∈ Icc lo hi
  · rw [indicator_of_mem hu, mul_one]
    have hu₀ : 0 < u := hlo.trans_le hu.1
    have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 4 : ℝ)) (hresponse u hu) 2
    rw [sq_abs, filterResponse] at hsq
    calc 1 / (16 * hi) ≤ 1 / (16 * u) :=
           div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hu.2])
         _ ≤ _ := by
           rw [div_le_iff₀ (by positivity), ← hcu]
           nlinarith only [hsq]
  · rw [indicator_of_notMem hu, mul_zero]
    exact mul_nonneg hc.le (mul_nonneg ht (sq_nonneg _))

private theorem window_trace_le_varianceTrace {p : ℕ} {S : Covariance p} (hS : S.PosSemidef)
    {lo hi c : ℝ} (hc : 0 < c) (hlo : 0 < lo) {s : Fin p → ℝ} (hs : ∀ i, c ≤ s i)
    {f : ℝ → ℝ} (hresponse : ∀ u ∈ Icc lo hi, 1 / 4 ≤ |filterResponse f (c * u)|) :
    1 / (16 * hi) * (cfc (fun t : ℝ => (Icc lo hi).indicator (fun _ =>
      (1 : ℝ)) (c⁻¹ * t)) S).trace ≤
      (diagonal s * cfc (fun t : ℝ => t * (f t)^2) S).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, diagonal_mul,
    coordinate_cfc_eq_spectral_sum hS.isHermitian,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let t := hS.isHermitian.eigenvalues j
  let w := ((hS.isHermitian.eigenvectorUnitary : Covariance p) i j)^2
  have hw : 0 ≤ w := sq_nonneg _
  have ht : 0 ≤ t := hS.eigenvalues_nonneg j
  have hk := (window_indicator_le_varianceKernel hc hlo hresponse t ht).trans
    (mul_le_mul_of_nonneg_right (hs i) (mul_nonneg ht (sq_nonneg _)))
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hk hw

/-- When the response stays above one quarter in absolute value on the rescaled
window, its expected eigenvalue count gives a lower bound on Gaussian design
variance. Only the bounded projector trace needs to be integrable. -/
theorem gaussian_window_variance_lower {n p : ℕ} (hn : 0 < n)
    {s : Fin p → ℝ} {c lo hi v : ℝ} (hc : 0 < c) (hs : ∀ i, c ≤ s i)
    (hlo : 0 < lo) (hhi : lo < hi) (hv : 0 ≤ v) {f : ℝ → ℝ}
    (hresponse : ∀ u ∈ Icc lo hi, 1 / 4 ≤ |filterResponse f (c * u)|) :
    ENNReal.ofReal ((v / (16 * n * hi)) * (∫ X,
      (cfc ((Icc lo hi).indicator (fun _ => (1 : ℝ))) (c⁻¹ • sampleCovariance X)).trace
        ∂gaussianRows n (diagonal s))) ≤
      ∫⁻ X, ENNReal.ofReal (v / n *
        (diagonal s * cfc (fun t : ℝ => t * (f t)^2) (sampleCovariance X)).trace)
          ∂gaussianRows n (diagonal s) := by
  let S (X : Design n p) := c⁻¹ • sampleCovariance X
  let J := Icc lo hi
  let count (X : Design n p) := (cfc (J.indicator (fun _ => (1 : ℝ))) (S X)).trace
  have hSm : Measurable S := continuous_sampleCovariance.measurable.const_smul c⁻¹
  have hS (X : Design n p) : (S X).IsHermitian :=
    ((sampleCovariance_posSemidef X).smul (inv_nonneg.mpr hc.le)).isHermitian
  have hcount : Integrable count (gaussianRows n (diagonal s)) :=
    integrable_finsetSum Finset.univ (fun i _ => integrable_coordinateWindowMass hSm hS i
      (show MeasurableSet J from measurableSet_Icc))
  have hcount₀ (X : Design n p) : 0 ≤ count X :=
    Finset.sum_nonneg (fun i _ => (coordinateWindowMass_mem_unitInterval (hS X) i J).1)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhi' : 0 < hi := hlo.trans hhi
  let k := v / (16 * n * hi)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  change ENNReal.ofReal (k * (∫ X, count X ∂gaussianRows n (diagonal s))) ≤ _
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hcount.const_mul k)
    (ae_of_all _ (fun X => mul_nonneg hk (hcount₀ X)))]
  refine lintegral_mono (fun X => ENNReal.ofReal_le_ofReal ?_)
  have hscale := cfc_smul_covariance (sampleCovariance_posSemidef X).isHermitian c⁻¹
    (J.indicator (fun _ => (1 : ℝ)))
  change k * (cfc (J.indicator (fun _ => (1 : ℝ))) (c⁻¹ • sampleCovariance X)).trace ≤ _
  rw [hscale, show k = (v / n) * (1 / (16 * hi)) by dsimp [k]; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (window_trace_le_varianceTrace (sampleCovariance_posSemidef X) hc hlo hs hresponse)
    (div_nonneg hv hn'.le)

end Papers.arxiv_2612_42617
