/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCorrectedCovarianceLimit
public import Papers.arxiv_2612_50207.GaussianInverseCorrectionFromGram
import Mathlib.Tactic

/-! # Uniform convergence of the corrected covariance from the Gaussian spectral estimates -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- The corrected score covariance converges uniformly in operator norm to the continuous
matrix `Astar * Vstar * Astarᵀ` on compact sets of positive penalties. The probability bound
holds jointly for both centerings and every normalized leading direction at a tie. -/
theorem gaussian_smoothedCovariance_uniform_to_congruence_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
    let Aη := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      (smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) z.1 z.2 (η n))⁻¹
    let Vw := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦ scoreCovariance (S n c ω).toBlocks₁₁
      (S n c ω).toBlocks₁₂ (S n c ω).toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let s := fullRootLimit g k ρ
    let Astar := fun z ↦ (schurTraceMatrixAt g k z (s z))⁻¹ * dysonCoefficient (s z)
    let Vstar := limitingTrainingScoreCovariance g k ρ
    let Mstar := fun z ↦ Astar z * Vstar z * (Astar z)ᵀ
    ContinuousOn Mstar K ∧
      (∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤
        ‖smoothedTraceCovarianceWithDivisor (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
          - Mstar z‖}) atTop (𝓝 0)) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w ∧
          δ ≤ ‖Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ - Mstar z‖}) atTop (𝓝 0) := by
  intro dim Z S Aη Vw s Astar Vstar Mstar
  obtain ⟨hAstar, _, hinverse⟩ :=
    gaussian_smoothedTrace_inverse_uniform_to_schur_of_gramLimits hGram hEdge hLaw hFSW P R m u v
      hu hv hρ hi hl hg hk hp hq hK hpos hposη hzero hquartic
  have hVstar : ContinuousOn Vstar K := fun z hz ↦
    (limitingTrainingScoreCovariance_continuousAt (ρ := ρ) hg hk
      (hpos z hz).1 (hpos z hz).2).continuousWithinAt
  have htraining := (gaussian_trainingScoreCovariance_uniform_on_compact hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos).1
  exact smoothedCovariance_uniform_of_inverse_and_training P Z hK hpos Astar Vstar
    hAstar hVstar (η := η) hinverse htraining

end Papers.arxiv_2612_50207.SphericalDesign
