/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSmoothedFreshCorrelation
public import Papers.arxiv_2612_50207.GaussianSmoothedFreshCovarianceFromGram
import Mathlib.Tactic

/-! # Uniform consistency of the smoothed squared correlation in Theorem 7.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- The smoothed squared correlation estimates the fresh-score squared correlation uniformly
over a compact set of positive penalties. Both centerings, the reported fit, and all normalized
leading directions at ties are covered by the same probability bound. -/
theorem gaussian_smoothedCorrSq_uniform_to_fresh_of_gramLimits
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
    let estimate := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCovarianceWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let corrected := fun n c z (ω : Ω n) w ↦ Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ
    let root := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
    let reported := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCorrSqWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let target := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w
    let err := fun n c z (ω : Ω n) w ↦ max |reported n c z ω - target n w|
      |reportedCovarianceCorrSq (root n c z ω) (corrected n c z ω w) - target n w|
    let positive := fun n c z (ω : Ω n) w ↦ 0 < root n c z ω ∧
      0 < estimate n c z ω 0 0 ∧ 0 < estimate n c z ω 1 1 ∧
      0 < corrected n c z ω w 0 0 ∧ 0 < corrected n c z ω w 1 1
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ (¬positive n c z ω w ∨ ε ≤ err n c z ω w)}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // fit n c ω z.1 w}, err n c z.1 ω w.1) := by
  apply gaussian_smoothedCorrSq_uniform_to_fresh_of_covariance hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos (η := η)
  exact (gaussian_smoothedCovariance_uniform_to_fresh_of_gramLimits hGram hEdge hLaw hFSW
    P R m u v hu hv hρ hi hl hg hk hp hq hK hpos hposη hzero hquartic).1

end Papers.arxiv_2612_50207.SphericalDesign
