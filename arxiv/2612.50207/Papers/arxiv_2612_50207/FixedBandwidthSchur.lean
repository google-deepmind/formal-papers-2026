/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FixedBandwidthAnalytic
public import Papers.arxiv_2612_50207.GaussianFittedSchurFromGram
import Mathlib.Tactic

/-! # Analytic continuation of the exterior Schur trace in Proposition C.4 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- On the real exterior branch, the weighted trace equals the marginal-trace expression
in the fixed-bandwidth formula, including at spectral level one. -/
theorem dysonWeightedTrace_eq_neg_inverse_mul {t u v : ℝ} (h : dysonDenom t u v ≠ 0) :
    let D : Two := diagonal ![u,v]
    dysonWeightedTrace t u v = -((1 + D * dysonCoefficient t)⁻¹ * D) := by
  intro D
  let E := dysonCoefficient t
  let A := 1 + D*E
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ h)
  have key : -(1 : Two) + D*E*A⁻¹ = -A⁻¹ := calc
    _ = -(A*A⁻¹) + D*E*A⁻¹ := by rw [Matrix.mul_nonsing_inv A ha]
    _ = _ := by dsimp only [A]; noncomm_ring
  change -D + D*(E*A⁻¹)*D = -(A⁻¹*D)
  calc
    _ = (-(1 : Two)+D*E*A⁻¹)*D := by noncomm_ring
    _ = _ := by rw [key, neg_mul]

/-- The smoothed integral is the real part of a holomorphic continuation of the exterior
Schur trace. The continuation is defined on the slit plane, so the evaluation at
`s + iη` also covers a fitted root at the edge. -/
theorem canonicalBulk_fixedBandwidth_analyticSchur
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (μ : VectorMeasure ℝ Two) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ D, MeasurableSet D → (μ D).PosSemidef)
    (htr : ∀ D, MeasurableSet D → (μ D).trace = ν.real D)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) (fun _ ↦ x) (fun _ ↦ y) μ) :
    let e := (candidateEdgeValues g k (x,y)).1
    ∃ G : Fin 2 → Fin 2 → ℂ → ℂ,
      (∀ i j (z : ℂ), z.im ≠ 0 ∨ e < z.re → AnalyticAt ℂ (G i j) z) ∧
      (∀ t > e,
        let uv := exteriorTracePair g k x y t
        let U : Two := diagonal ![uv.1,uv.2]
        ∀ i j, G i j t = ↑((-((1 + U * dysonCoefficient t)⁻¹ * U)) i j)) ∧
      ∀ s : ℝ, ∀ η > (0 : ℝ), ∀ i j, (G i j ((s : ℂ) + η * Complex.I)).re =
        (-(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)) i j := by
  intro e
  obtain ⟨hsupp,_,_,hright⟩ := canonicalBulk_weightedIntegral_boundary_of_gramLimits
    hGram hEdge hLaw p q hg hk hp hq _ _ tendsto_const_nhds tendsto_const_nhds hx hy μ ν hpos htr hw
  have dom := matrixTrace_variation_le μ ν hpos htr
  let _ : IsFiniteMeasure μ.variation := isFiniteMeasure_of_le ν dom
  have hsupp' := ae_mono dom hsupp
  refine ⟨weightedCauchyEntry μ e, fun i j _ h ↦ analyticAt_weightedCauchyEntry μ e i j h, ?_,
    fun s _ hη i j ↦ weightedCauchyEntry_re μ hsupp' i j s hη⟩
  intro t ht uv U i j
  have lim := weightedTrace_eq_dysonWeightedTrace_exterior hg hk hx hy
    (fun a ↦ -(∫ᵛ z, (a-z)⁻¹ ∂•μ)) (hright 1 (scalarSpectral_stationary_lt_one hg hk hx hy).le)
    (fun r hr ↦ canonicalBulk_weightedResolvent_exterior hFSW p q hg hk hx hy hp hq
      _ _ tendsto_const_nhds tendsto_const_nhds μ hw hsupp' hr) ht
  have eqn := lim.trans (dysonWeightedTrace_eq_neg_inverse_mul
    (exteriorTracePair_dyson_spec hg hk hx hy ht).2.2.2.2)
  rw [weightedCauchyEntry_real μ hsupp' i j ht, eqn]

end Papers.arxiv_2612_50207.SphericalDesign
