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

public import Papers.arxiv_2612_42617.BulkWindowMass
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Coordinate gains and Gaussian sample covariance moments -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- The coordinate variance of a filter is nonnegative for every PSD matrix. -/
theorem coordinate_filterVariance_nonneg {S : Covariance p} (hS : S.PosSemidef)
    (f : ℝ → ℝ) (i : Fin p) :
    0 ≤ (cfc (fun t : ℝ => t * (f t)^2) S) i i := by
  rw [coordinate_cfc_eq_spectral_sum hS.isHermitian]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hS.eigenvalues_nonneg j) (sq_nonneg _))

/-- Cauchy–Schwarz for the coordinate spectral measure, weighted by the eigenvalue.
This includes zero eigenvalues and requires no boundedness or regularity of the filter. -/
theorem coordinate_filterGain_sq_le {S : Covariance p} (hS : S.PosSemidef)
    (f : ℝ → ℝ) (i : Fin p) :
    ((cfc (fun t : ℝ => t * f t) S) i i)^2 ≤
      S i i * (cfc (fun t : ℝ => t * (f t)^2) S) i i := by
  have hid := coordinate_cfc_eq_spectral_sum hS.isHermitian (fun t : ℝ => t) i
  rw [cfc_id' ℝ S hS.isHermitian.isSelfAdjoint] at hid
  rw [hid, coordinate_cfc_eq_spectral_sum hS.isHermitian,
    coordinate_cfc_eq_spectral_sum hS.isHermitian]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun j _ => mul_nonneg (sq_nonneg _) (hS.eigenvalues_nonneg j)
  · exact fun j _ => mul_nonneg (sq_nonneg _)
      (mul_nonneg (hS.eigenvalues_nonneg j) (sq_nonneg _))
  · intro j _
    exact le_of_eq (by ring)

private theorem integrable_rowCoord_mul_self (r : Fin n) (s : Fin p → ℝ) (i : Fin p) :
    Integrable (fun X : Design n p => X r i * X r i) (gaussianRows n (diagonal s)) := by
  let ν := multivariateGaussian (0 : Feature p) (diagonal s)
  have hrow : MemLp (fun x : Feature p => x i) 2 ν :=
    IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hcoord : MemLp (fun X : Design n p => X r i) 2 (gaussianRows n (diagonal s)) :=
    hrow.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => ν) r)
  exact hcoord.integrable_mul hcoord

/-- The empirical variance at any coordinate is integrable. -/
theorem integrable_sampleCovariance_diag_gaussianRows (n : ℕ) (s : Fin p → ℝ) (i : Fin p) :
    Integrable (fun X : Design n p => sampleCovariance X i i) (gaussianRows n (diagonal s)) := by
  exact (integrable_finsetSum Finset.univ (f := fun r (X : Design n p) => X r i * X r i)
    (fun r _ => integrable_rowCoord_mul_self r s i)).const_mul _

/-- The Gaussian sample covariance has the population variance on average in each coordinate. -/
theorem integral_sampleCovariance_diag_gaussianRows (hn : 0 < n) {s : Fin p → ℝ}
    (hs : ∀ j, 0 ≤ s j) (i : Fin p) :
    (∫ X, sampleCovariance X i i ∂gaussianRows n (diagonal s)) = s i := by
  let ν := multivariateGaussian (0 : Feature p) (diagonal s)
  let ρ := gaussianRows n (diagonal s)
  have hr (r : Fin n) : (∫ X : Design n p, X r i * X r i ∂ρ) = s i := by
    have hlaw : HasLaw (fun X : Design n p => X r i) (gaussianReal 0 (s i).toNNReal) ρ := by
      simpa [ν, ρ, gaussianRows, Function.comp_def] using
        ((measurePreserving_eval_multivariateGaussian (μ := (0 : Feature p)) (i := i)
          (posSemidef_diagonal_iff.mpr hs)).comp
          (measurePreserving_eval (fun _ : Fin n => ν) r)).hasLaw
    obtain ⟨_, hmean, hvar⟩ := gaussianReal_zero_moments hlaw (hs i)
    rw [variance_of_integral_eq_zero hlaw.aemeasurable hmean] at hvar
    simpa only [pow_two] using hvar
  change (∫ X : Design n p, (n : ℝ)⁻¹ * ∑ r, X r i * X r i ∂ρ) = _
  rw [integral_const_mul, integral_finsetSum _ fun r _ => integrable_rowCoord_mul_self r s i]
  change (n : ℝ)⁻¹ * ∑ r, (∫ X : Design n p, X r i * X r i ∂ρ) = s i
  simp [hr, hn.ne']

/-- A zero population coordinate has zero sample variance almost surely. -/
theorem ae_sampleCovariance_diag_eq_zero (hn : 0 < n) {s : Fin p → ℝ}
    (hs : ∀ j, 0 ≤ s j) {i : Fin p} (hi : s i = 0) :
    ∀ᵐ X ∂gaussianRows n (diagonal s), sampleCovariance X i i = 0 :=
  (integral_eq_zero_iff_of_nonneg (fun X => (sampleCovariance_posSemidef X).diag_nonneg)
    (integrable_sampleCovariance_diag_gaussianRows n s i)).mp
      ((integral_sampleCovariance_diag_gaussianRows hn hs i).trans hi)

/-- On a zero population coordinate every spectral filter has zero gain almost surely. -/
theorem ae_coordinate_filterGain_eq_zero (hn : 0 < n) {s : Fin p → ℝ}
    (hs : ∀ j, 0 ≤ s j) {i : Fin p} (hi : s i = 0) :
    ∀ᵐ X ∂gaussianRows n (diagonal s), ∀ f : ℝ → ℝ,
      (cfc (fun t : ℝ => t * f t) (sampleCovariance X)) i i = 0 := by
  filter_upwards [ae_sampleCovariance_diag_eq_zero hn hs hi] with X hX f
  have hb := coordinate_filterGain_sq_le (sampleCovariance_posSemidef X) f i
  rw [hX, zero_mul] at hb
  exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))

end Papers.arxiv_2612_42617
