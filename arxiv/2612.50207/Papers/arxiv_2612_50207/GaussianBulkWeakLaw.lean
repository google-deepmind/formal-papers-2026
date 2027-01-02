/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBulkTransformLimit
public import Papers.arxiv_2612_50207.WeakBulkMatrixLimit
public import Papers.arxiv_2612_50207.WeakBulkScalarSupport
public import Papers.arxiv_2612_50207.RandomCenterBounds
public import Papers.arxiv_2612_50207.MatrixTraceVariation
import Mathlib.Tactic

/-! # Global weak convergence for the Gaussian bulk -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology Matrix.Norms.L2Operator NNReal

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The two centerings share a positive matrix-valued spectral limit along each
converging penalty sequence. This follows from the Gaussian exterior transforms. -/
theorem canonicalBulk_weakLimit
    (p q : ℕ → ℕ) {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) (xn yn : ℕ → ℝ)
    (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y)) :
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
        (fun n ↦ canonicalBulkGram n (p n) (q n) c) xn yn μ := by
  let P n := canonicalBulkLaw n (p n) (q n)
  let S c n := canonicalBulkGram n (p n) (q n) c
  have hdim : ∃ M : ℝ≥0, ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/n ≤ M := by
    refine ⟨⟨g+k+1,by positivity⟩,?_⟩
    filter_upwards [(hp.add hq).eventually_lt_const (show g+k < g+k+1 by linarith)] with n hn
    change ((p n+q n:ℕ):ℝ)/n ≤ g+k+1
    rw [Nat.cast_add,add_div]
    exact hn.le
  have hPSD : ∀ᶠ n in atTop, ∀ c d, (S c n d).PosSemidef :=
    .of_forall fun n c d ↦ empiricalGram_posSemidef _
  exact weightedBulk_weakLimit_of_transforms P S xn yn hdim hPSD
    ((hxn.eventually_const_lt hx).and (hyn.eventually_const_lt hy))
    (bulkCauchyLimit g k x y) (canonicalBulk_transform_tendsto p q hg hk hx hy hp hq xn yn hxn hyn)

/-- The trace measure of the common weak limit is supported below the candidate
bulk edge. Strong convergence of Gaussian matrix polynomials gives the sharp upper bound. -/
theorem canonicalBulk_weakLimit_with_edge (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) (xn yn : ℕ → ℝ)
    (hxn : Tendsto xn atTop (𝓝 x)) (hyn : Tendsto yn atTop (𝓝 y)) :
    ∃ (μ : VectorMeasure ℝ Two) (ν : Measure ℝ), IsFiniteMeasure ν ∧
      (∀ D, MeasurableSet D → (μ D).PosSemidef) ∧
      (∀ D, MeasurableSet D → (μ D).trace = ν.real D) ∧
      (∀ᵐ z ∂ν, z ≤ (candidateEdgeValues g k (x,y)).1) ∧
      ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
        (fun n ↦ canonicalBulkGram n (p n) (q n) c) xn yn μ := by
  let P n := canonicalBulkLaw n (p n) (q n)
  let S c n := canonicalBulkGram n (p n) (q n) c
  let e := (candidateEdgeValues g k (x,y)).1
  obtain ⟨μ,ν,hν,hpos,htr,hw⟩ := canonicalBulk_weakLimit p q hg hk hx hy hp hq xn yn hxn hyn
  let _ : IsFiniteMeasure ν := hν
  refine ⟨μ,ν,hν,hpos,htr,?_,hw⟩
  apply ridgeEdgeTraceTest_ae_le_of_weakLimit P (S false) xn yn ν
  · apply (hw false).trace
    intro f
    exact matrixTrace_integral_eq μ ν hpos htr (f.integrable ν)
  · intro b hb
    have hu := canonicalBulk_edge_upper hFSW p q hg hk hx hy hp hq xn yn hxn hyn false
      (b-e) (sub_pos.mpr hb)
    simpa only [show (candidateEdgeValues g k (x,y)).1+(b-e) = b by dsimp [e]; ring] using hu

/-- The local inputs of Proposition C.2 along each convergent penalty sequence.
They include a local law for the normalized Schur trace, a square-root bound,
and two estimates for the least Schur eigenvalue near the conditional center. -/
def StandardGaussianLocalSchurEstimates (p q : ℕ → ℕ)
    (hp₁ : ∀ n, 0 < p n) (g k : ℝ) (K : Set (ℝ × ℝ)) : Prop :=
  ∀ (z : ℕ → ℝ × ℝ), (∀ n, z n ∈ K) → ∀ z₀ ∈ K, Tendsto z atTop (𝓝 z₀) →
    HasBulkSchurEdgeEstimates (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun c n ↦ ccaAnalysisRows
        (fun i (d : CanonicalBulkSample n (p n) (q n)) ↦ toLp 2 (d i ∘ Sum.inl)) 0 c)
      (fun c n ↦ ccaAnalysisRows
        (fun i (d : CanonicalBulkSample n (p n) (q n)) ↦ toLp 2 (d i ∘ Sum.inr)) 0 c)
      (fun n ↦ (z n).1) (fun n ↦ (z n).2) hp₁ g z₀.1 (candidateEdgeValues g k z₀).1

/-- On positive penalty sets the only model-specific input remaining in the
moving bulk estimates, in addition to Gaussian strong convergence, is local. -/
theorem StandardGaussianMovingBulkEstimates.of_local (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) (hp₁ : ∀ n, 0 < p n) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k)) {K : Set (ℝ × ℝ)}
    (hK : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    (hloc : StandardGaussianLocalSchurEstimates p q hp₁ g k K) :
    StandardGaussianMovingBulkEstimates p q hp₁ g k K := by
  intro z hz z₀ hz₀ hlim
  exact ⟨hloc z hz z₀ hz₀ hlim, canonicalBulk_weakLimit_with_edge hFSW p q hg hk
    (hK z₀ hz₀).1 (hK z₀ hz₀).2 hp hq _ _ (continuous_fst.continuousAt.tendsto.comp hlim)
    (continuous_snd.continuousAt.tendsto.comp hlim)⟩

end Papers.arxiv_2612_50207.SphericalDesign
