/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianDeletedScoreMoments
public import Papers.arxiv_2612_50207.DeletedResidualOrthogonality
public import Papers.arxiv_2612_50207.ResidualAverage
import Mathlib.Tactic

/-! # Averaging the centered leave-one-out moments under a leading-root gap -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Filter Real
open scoped Matrix.Norms.L2Operator Topology

variable {pDim qDim : ℕ → ℕ} {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)]
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)

/-- All distinct cross-moments are bounded by the same vanishing sequence. The
diagonal terms contribute at most 3σ⁴/n under the covariance bound ‖Σ‖ ≤ σ². -/
theorem gaussian_leaveOneOutResidual_bounds
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    (fallback : ∀ n, EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n)))
    (ha : ∀ n, ‖(fallback n).1‖ ≤ 1) (hb : ∀ n, ‖(fallback n).2‖ ≤ 1) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, 0 < n → ∀ k l : Fin 2,
      let e := fun i ω ↦ oneDeletedResidual (S n) (dim n) (x n) (y n) (fallback n)
                  (fun t ↦ R n t ω) i k l
      (∀ i j, i ≠ j → |∫ ω, e i ω * e j ω ∂P n| ≤ b n) ∧
        (∫ ω, ((n : ℝ)⁻¹ * ∑ i, e i ω)^2 ∂P n) ≤ 3*(σ^2)^2/n + b n := by
  obtain ⟨c,hc,hdist⟩ := gaussian_deletedScoreDirectionDistance_mean_bound P R S hS hi hlaw
    dim x y hx hy hℓ hσ hM hg hD hd hgap fallback ha hb
  let C := 3*(σ^2)^2
  let δ := fun n ↦ 12*(σ^2)^2*c n
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul (12*(σ^2)^2)
  have hs : Tendsto (fun n ↦ √(δ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hδ
  refine ⟨fun n ↦ 2*√C*√(δ n), ?_, ?_⟩
  · simpa only [mul_zero] using hs.const_mul (2*√C)
  intro n hn k l e
  let d := fun i j ω ↦ twoDeletedResidual (S n) (dim n) (x n) (y n) (fallback n)
                 (fun t ↦ R n t ω) i j k l
  have hm (i j : Fin n) : MemLp (e i) 2 (P n) ∧ MemLp (d i j) 2 (P n) ∧
      (∫ ω, (e i ω)^2 ∂P n) ≤ C ∧ (∫ ω, (d i j ω)^2 ∂P n) ≤ C :=
    gaussian_deletedResidual_moments (P n) (R n) (S n) (hS n) (hi n) (hlaw n) (hM n)
      (dim n) (x n) (y n) (fallback n) (ha n) (hb n) i j k l
  have herr (i j : Fin n) (hij : i ≠ j) : (∫ ω, (e i ω - d i j ω)^2 ∂P n) ≤ δ n := by
    obtain ⟨_,_,hcent,hraw⟩ := gaussian_deletedScoreMomentChange_bounds (P n) (R n) (S n)
      (hS n) (hi n) (hlaw n) (hM n) (dim n) (x n) (y n) (fallback n) (ha n) (hb n) i j k l
    exact (hcent.trans hraw).trans (mul_le_mul_of_nonneg_left (hdist n i j hij) (by positivity))
  have horth (i j : Fin n) (hij : i ≠ j) : (∫ ω, d i j ω * d j i ω ∂P n) = 0 :=
    (gaussian_twoDeletedResidual_cross (P n) (R n) (S n) (hS n) (hi n) (hlaw n) (dim n)
      (x n) (y n) (fallback n) (ha n) (hb n) i j hij k l).2
  have he i := (hm i i).1
  have hd' i j (_ : i ≠ j) := (hm i j).2.1
  have he₂ i := (hm i i).2.2.1
  have hd₂ i j (_ : i ≠ j) := (hm i j).2.2.2
  exact ⟨fun _ _ hij ↦ residualCrossMoment_abs_le (P n) e d he hd' he₂ hd₂ herr horth hij,
    residualAverage_sq_le (P n) e d hn he hd' he₂ hd₂ herr horth⟩

/-- The average of each centered leave-one-out score moment converges to zero in L². -/
theorem gaussian_leaveOneOutResidualAverage_tendsto_zero
    (P : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → W n → EuclideanSpace ℝ (Idx n))
    (S : ∀ n, Matrix (Idx n) (Idx n) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Idx n)) (x y : ℕ → ℝ) {σ ℓ g D : ℝ}
    (hx : ∀ n, ℓ ≤ x n) (hy : ∀ n, ℓ ≤ y n) (hℓ : 0 < ℓ) (hσ : 0 < σ)
    (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Idx n) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω |
      g ≤ leadingRidgeGap (dim n) (x n) (y n) (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    (fallback : ∀ n, EuclideanSpace ℝ (Fin (pDim n)) × EuclideanSpace ℝ (Fin (qDim n)))
    (ha : ∀ n, ‖(fallback n).1‖ ≤ 1) (hb : ∀ n, ‖(fallback n).2‖ ≤ 1) (k l : Fin 2) :
    Tendsto (fun n ↦ ∫ ω, ((n : ℝ)⁻¹ * ∑ i, oneDeletedResidual (S n) (dim n)
      (x n) (y n) (fallback n) (fun t ↦ R n t ω) i k l)^2 ∂P n) atTop (𝓝 0) := by
  obtain ⟨b,hb',hbound⟩ := gaussian_leaveOneOutResidual_bounds P R S hS hi hlaw dim x y
    hx hy hℓ hσ hM hg hD hd hgap fallback ha hb
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (3*(σ^2)^2)).add hb'
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact .of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hbound n hn k l).2

end Papers.arxiv_2612_50207
