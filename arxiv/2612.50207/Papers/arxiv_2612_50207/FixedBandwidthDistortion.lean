/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedBandwidthEdgeLimit
public import Papers.arxiv_2612_50207.FixedBandwidthLimits
public import Papers.arxiv_2612_50207.FixedBandwidthSchur

/-! # Proposition C.4 for the Gaussian model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Proposition C.4. One bulk measure determines the limit at every sufficiently small
fixed bandwidth. After the sample-size limit, the squared correlation has a positive
linear term at the bulk edge and an error of at most quadratic order at a separated root.
The sample statement includes both centerings and every normalized fit at a tie. -/
theorem gaussian_fixedBandwidth_distortion_of_gramLimits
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
      let e := (candidateEdgeValues g k (x,y)).1
      (∃ F : Fin 2 → Fin 2 → ℂ → ℂ,
        (∀ i j (z : ℂ), z.im ≠ 0 ∨ e < z.re → AnalyticAt ℂ (F i j) z) ∧
        (∀ t > e,
          let uv := exteriorTracePair g k x y t
          let U : Two := diagonal ![uv.1,uv.2]
          ∀ i j, F i j t = ↑((-((1 + U * dysonCoefficient t)⁻¹ * U)) i j)) ∧
        ∀ η > (0 : ℝ), ∀ i j, (F i j ((s : ℂ) + η * Complex.I)).re = (G η) i j) ∧
      Tendsto M (𝓝[>] 0) (𝓝 (limitingScoreMatrix g k ρ (x,y))) ∧
      Tendsto (fun η ↦ covarianceCorrSq (M η)) (𝓝[>] 0) (𝓝 (limitingScoreCorrSq g k ρ (x,y))) ∧
      (∀ᶠ η in 𝓝[>] (0 : ℝ), (IsUnit (H η) ∧ 0 < M η 0 0 ∧ 0 < M η 1 1) ∧
        (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ ‖smoothedTraceCovarianceWithDivisor
          (bulkRowCount c n) (dim n) x y η (Z n c ω) - M η‖}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |smoothedTraceCorrSqWithDivisor
          (bulkRowCount c n) (dim n) x y η (Z n c ω) - covarianceCorrSq (M η)|}) atTop (𝓝 0)) ∧
        HasFixedBandwidthDirectionLimit P Z (x,y) η (M η)) ∧
      (e < s →
        ((fun η ↦ M η - limitingScoreMatrix g k ρ (x,y)) =O[𝓝[>] 0] fun η : ℝ ↦ η^2) ∧
        ((fun η ↦ covarianceCorrSq (M η) - limitingScoreCorrSq g k ρ (x,y)) =O[𝓝[>] 0]
          fun η : ℝ ↦ η^2)) ∧
      (s = e →
        let ax := explicitScoreVariance false g k ρ (x,y)
        let ay := explicitScoreVariance true g k ρ (x,y)
        let cx := signedTraceSlope g k g x (x,y)
        let cy := signedTraceSlope g k k y (x,y)
        let F := boundaryTraceMatrix g k (x,y)
        let D : Two := diagonal ![ax,ay]
        let C : Two := diagonal ![cx,cy]
        let L := C * F * D + D * F * C
        let b := F 0 1 ^ 2 * (cx * ay + cy * ax)^2 / (2 * ax * ay)
        limitingScoreCorrSq g k ρ (x,y) = 0 ∧
        ((fun η ↦ M η - (D - Real.sqrt (η/2) • L)) =O[𝓝[>] 0] fun η : ℝ ↦ η) ∧
        0 < b ∧ ((fun η ↦ covarianceCorrSq (M η) - η*b) =O[𝓝[>] 0]
          fun η : ℝ ↦ η^(3/2:ℝ))) := by
  intro s dim Z
  obtain ⟨μ,ν,hν,hpos,htr,hw,hM,hQ,hr⟩ := gaussian_fixedBandwidth_limits_of_gramLimits
    hGram hEdge hLaw hFSW P R m u v hu hv hρ hi hl hg hk hp hq hx hy
  let _ : IsFiniteMeasure ν := hν
  have hp' := (bulk_aspect_of_full_aspect hg hp).1
  have hq' := (bulk_aspect_of_full_aspect hk hq).1
  refine ⟨μ,ν,hν,hpos,htr,hw,?_⟩
  intro G H M e
  obtain ⟨F,hF,hreal,hG⟩ := canonicalBulk_fixedBandwidth_analyticSchur hGram hEdge hLaw hFSW
    p q hg hk hx hy hp' hq' μ ν hpos htr hw
  refine ⟨⟨F,hF,hreal,hG s⟩,hM,hQ,?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,hr] with η (hη : 0 < η) h
    have hfit := gaussian_fittedTrace_fixedBandwidth_of_weakLimit hFSW P R m u v hu hv hρ hi hl
      hg hk hp hq hx hy hη μ hw
    exact ⟨h.1,h.2.1,h.2.2,gaussian_fixedBandwidth_directionLimit_of_trace
      hFSW P R m u v hu hv hρ hi hl hg hk hp hq (z := (x,y)) hx hy η (G η)
      hfit h.1.1 h.1.2.1 h.1.2.2⟩
  · exact canonicalBulk_fixedBandwidth_separated_of_gramLimits hGram hEdge hLaw hFSW
      p q hg hk hx hy hp' hq' μ ν hpos htr hw hρ
  · intro hs
    refine ⟨limitingScoreCorrSq_eq_zero_of_le_critical (le_of_not_gt ?_),?_⟩
    · intro hcritical
      exact hs.le.not_gt ((candidateEdge_lt_fullRootLimit_iff hg hk hx hy).mpr hcritical)
    · exact canonicalBulk_fixedBandwidth_edge_distortion_of_gramLimits hGram hEdge hLaw hFSW
        p q hg hk hx hy hp' hq' μ ν hpos htr hw hρ hs

end Papers.arxiv_2612_50207.SphericalDesign
