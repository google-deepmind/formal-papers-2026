/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedBandwidthEdgeTrace
public import Papers.arxiv_2612_50207.EdgeTraceCovarianceExpansion
public import Papers.arxiv_2612_50207.FixedBandwidthEdgeRatio

/-! # Fixed-bandwidth covariance and squared correlation at the bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The edge clause of Proposition C.4. The covariance and squared correlation use
the same weighted measure as the fixed-bandwidth sample limit. -/
theorem canonicalBulk_fixedBandwidth_edge_distortion_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x y ρ : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) (fun _ ↦ x) (fun _ ↦ y) μ) (hρ : |ρ| < 1)
    (hs : fullRootLimit g k ρ (x,y) = (candidateEdgeValues g k (x,y)).1) :
    let s := fullRootLimit g k ρ (x,y)
    let G := fun η : ℝ ↦ -(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)
    let A := fun η ↦ (1 + G η * dysonCoefficient s)⁻¹
    let M := fun η ↦ A η * limitingTrainingScoreCovariance g k ρ (x,y) * (A η)ᵀ
    let ax := explicitScoreVariance false g k ρ (x,y)
    let ay := explicitScoreVariance true g k ρ (x,y)
    let cx := signedTraceSlope g k g x (x,y)
    let cy := signedTraceSlope g k k y (x,y)
    let F := boundaryTraceMatrix g k (x,y)
    let D : Two := diagonal ![ax,ay]
    let C : Two := diagonal ![cx,cy]
    let L := C * F * D + D * F * C
    let b := F 0 1 ^ 2 * (cx * ay + cy * ax)^2 / (2 * ax * ay)
    ((fun η ↦ M η - (D - Real.sqrt (η/2) • L)) =O[𝓝[>] 0] fun η : ℝ ↦ η) ∧
      0 < b ∧ ((fun η ↦ covarianceCorrSq (M η) - η*b) =O[𝓝[>] 0] fun η : ℝ ↦ η^(3/2:ℝ)) := by
  intro s G A M ax ay cx cy F D C L b
  have traceBound := canonicalBulk_fixedBandwidth_edge_trace_of_gramLimits hGram hEdge hLaw hFSW
    p q hg hk hx hy hp hq μ ν hpos htr hw hs
  have edgeEq : s = (candidateEdgeValues g k (x,y)).1 := hs
  have cov : (fun η ↦ M η - (D - Real.sqrt (η/2) • L)) =O[𝓝[>] 0] fun η : ℝ ↦ η := by
    dsimp only [M,A]
    rw [edgeEq]
    apply fixedBandwidth_edge_covariance_of_trace (z := (x,y)) hg hk hx hy hρ hs G
    simpa only [G,edgeEq,boundaryTraceCoefficient,Matrix.mul_assoc] using traceBound
  obtain ⟨hb,hq'⟩ := fixedBandwidth_edge_squaredCorrelation_of_covariance
    (z := (x,y)) hg hk hx hy hρ M
  exact ⟨cov,hb,hq' cov⟩

end Papers.arxiv_2612_50207.SphericalDesign
