/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedBandwidthTrace
public import Papers.arxiv_2612_50207.FixedBandwidthBoundary
public import Papers.arxiv_2612_50207.FixedBandwidthCovariance
import Mathlib.Tactic

/-! # The fixed-bandwidth covariance and correlation limits in Proposition C.4 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- At fixed positive penalties, choose the common bulk spectral measure before choosing
the bandwidth. For every sufficiently small fixed bandwidth, the reported covariance
and squared correlation converge in probability for both centerings. The deterministic
covariance in this iterated limit tends to the fresh-score covariance as the bandwidth
decreases to zero. -/
theorem gaussian_fixedBandwidth_limits_of_gramLimits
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
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let s := fullRootLimit g k ρ (x,y)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      (∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
        (fun n ↦ canonicalBulkGram n (p n) (q n) c) (fun _ ↦ x) (fun _ ↦ y) μ) ∧
      let G := fun η : ℝ ↦ -(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)
      let H := fun η ↦ 1 + G η * dysonCoefficient s
      let M := fun η ↦ (H η)⁻¹ * limitingTrainingScoreCovariance g k ρ (x,y) * ((H η)⁻¹)ᵀ
      Tendsto M (𝓝[>] 0) (𝓝 (limitingScoreMatrix g k ρ (x,y))) ∧
      Tendsto (fun η ↦ covarianceCorrSq (M η)) (𝓝[>] 0) (𝓝 (limitingScoreCorrSq g k ρ (x,y))) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), (IsUnit (H η) ∧ 0 < M η 0 0 ∧ 0 < M η 1 1) ∧
        (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ ‖smoothedTraceCovarianceWithDivisor
          (bulkRowCount c n) (dim n) x y η (Z n c ω) - M η‖}) atTop (𝓝 0)) ∧
        ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |smoothedTraceCorrSqWithDivisor
          (bulkRowCount c n) (dim n) x y η (Z n c ω) - covarianceCorrSq (M η)|}) atTop (𝓝 0) := by
  intro s dim Z
  have hp' := (bulk_aspect_of_full_aspect hg hp).1
  have hq' := (bulk_aspect_of_full_aspect hk hq).1
  obtain ⟨μ,ν,hν,hpos,htr,hw⟩ := canonicalBulk_weakLimit p q hg hk hx hy hp' hq'
    (fun _ ↦ x) (fun _ ↦ y) tendsto_const_nhds tendsto_const_nhds
  let _ : IsFiniteMeasure ν := hν
  refine ⟨μ,ν,hν,hpos,htr,hw,?_⟩
  intro G H M
  obtain ⟨_,hM,hreg⟩ := canonicalBulk_fixedBandwidth_boundary_of_gramLimits
    hGram hEdge hLaw hFSW p q hg hk hx hy hp' hq' μ ν hpos htr hw hρ
  have entry (i j : Fin 2) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) j
  have pos (c : Bool) := explicitScoreVariance_pos (p := (x,y)) c hg hk hx hy hρ
  refine ⟨hM, ((entry 0 1).pow 2).div ((entry 0 0).mul (entry 1 1))
    (mul_ne_zero (pos false).ne' (pos true).ne'), ?_⟩
  filter_upwards [self_mem_nhdsWithin,hreg] with η (hη : 0 < η) h
  have hfit := gaussian_fittedTrace_fixedBandwidth_of_weakLimit hFSW P R m u v hu hv hρ hi hl
    hg hk hp hq hx hy hη μ hw
  exact ⟨h,gaussian_fixedBandwidth_covariance_correlation_of_trace hFSW P R m u v hu hv hρ hi hl
    hg hk hp hq (z := (x,y)) hx hy η (G η) hfit h.1 h.2.1 h.2.2⟩

end Papers.arxiv_2612_50207.SphericalDesign
