/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRandomLevelExtension
public import Papers.arxiv_2612_50207.SchurWeightedBoundaryIntegral

/-! # The weighted resolvent integral at the Gaussian bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- For the prescribed weak limit of the canonical Gaussian Grams, the exterior integral
has its ordinary right limit at every level down to the Dyson edge. -/
theorem canonicalBulk_weightedIntegral_boundary_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (p q : ℕ → ℕ)
    {g k x₀ y₀ : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (μ : VectorMeasure ℝ Two) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimitAtSize id (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) x y μ) :
    let e := (candidateEdgeValues g k (x₀,y₀)).1
    (∀ᵐ z ∂ν, z ≤ e) ∧ ν {e} = 0 ∧ μ.Integrable (fun z ↦ (e-z)⁻¹) ∧
      ∀ s ≥ e, Tendsto (fun t : ℝ ↦ -(∫ᵛ z, (t-z)⁻¹ ∂•μ)) (𝓝[>] s)
        (𝓝 (-(∫ᵛ z, (s-z)⁻¹ ∂•μ))) := by
  intro e
  let P n := canonicalBulkLaw n (p n) (q n)
  let (n : ℕ) : IsProbabilityMeasure (P n) := by
    dsimp only [P, canonicalBulkLaw]
    infer_instance
  -- The support and integrability conclusions use the same weak limit for any bandwidth.
  have bw := EdgeTruncationBandwidth.power (c := 1) (κ := 1/3) (ε := 1/2)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hsupp, hatom, hlevels⟩ := canonicalBulk_randomLevel_with_boundary_on_extension
    hGram hEdge hLaw p q P (fun _ ↦ id) (fun _ ↦ HasLaw.id)
    hg hk hp hq x y hx hy hx₀ hy₀ μ ν hpos htr hw bw
  have hI := (hlevels e le_rfl).1
  have hdom := matrixTrace_variation_le μ ν hpos htr
  have hatom' : μ.variation {e} = 0 := nonpos_iff_eq_zero.mp ((hdom {e}).trans_eq hatom)
  exact ⟨hsupp, hatom, hI, fun _ hs ↦ neg_weightedInverseIntegral_tendsto_from_right
    μ μ.variation le_rfl (ae_mono hdom hsupp) hatom' hI.integrableOn hs⟩

end Papers.arxiv_2612_50207.SphericalDesign
