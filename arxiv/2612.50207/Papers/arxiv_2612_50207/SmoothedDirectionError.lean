/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSmoothedFreshCorrelationFromGram
import Mathlib.Tactic

/-! # Smoothed squared correlation for a specified leading direction -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

/-- Compute the smoothed squared correlation from the training scores of `w`,
using the same trace factor and zero convention as for the reported ridge fit. -/
noncomputable def smoothedDirectionCorrSqWithDivisor {n p q : ℕ} (ν : ℕ)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (pen : ℝ × ℝ) (η : ℝ)
    (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (w : (Fin p ⊕ Fin q) → ℝ) : ℝ :=
  let S := empiricalGram Z
  let A := (smoothedRidgeTraceFactor ν S dim pen.1 pen.2 η)⁻¹
  let V := scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
  let s := selectedRidgeRoot pen.1 pen.2 ((0 : Fin 2).castLE dim) S
  reportedCovarianceCorrSq s (A * V * Aᵀ)

namespace SphericalDesign

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Theorem 7.1 controls the errors of both smoothed estimates on the same event,
over every penalty in the compact set and every normalized leading direction. -/
theorem gaussian_smoothed_direction_errors_on_compact
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n : ℝ)*(η n)^4 / Real.log n) atTop atTop) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let target := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      IsNormalizedLeadingRidgeDirection (empiricalGram (Z n c ω)) (dim n) z w ∧
      ε ≤ max |smoothedTraceCorrSqWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 (η n)
                (Z n c ω) - target n w|
              |smoothedDirectionCorrSqWithDivisor (bulkRowCount c n) (dim n) z (η n)
                (Z n c ω) w - target n w|}) atTop (𝓝 0) := by
  intro dim Z target ε hε
  have uniform := (gaussian_smoothedCorrSq_uniform_to_fresh_of_gramLimits
    hGram hEdge hLaw hFSW P R m u v hu hv hρ hi hl hg hk hp hq hK hpos hposη hzero hquartic).1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (uniform ε hε)
    (fun _ ↦ zero_le) ?_
  exact fun n ↦ measure_mono fun _ ⟨c, z, hz, w, hw, h⟩ ↦
    ⟨c, z, hz, w, hw, Or.inr h⟩

end SphericalDesign
end Papers.arxiv_2612_50207
