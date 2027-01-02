/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFittedSchurFromGram
public import Papers.arxiv_2612_50207.ExpectedTraceCentered
public import Papers.arxiv_2612_50207.ExpectedTraceMatrix
public import Papers.arxiv_2612_50207.QuarticEdgeBandwidth
import Mathlib.Tactic

/-! # Compact-uniform convergence of the Gaussian fitted trace -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- On any compact set of positive penalties, the entrywise expectation and the observed
smoothed trace converge uniformly in operator norm to the continuous fitted Schur limit.
The probability bound is joint over known means and sample centering. -/
theorem gaussian_expectedTrace_uniform_to_explicitSchur_of_gramLimits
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
    let G := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) z.1 z.2 (η n)
    let E : ℕ → Bool → ℝ × ℝ → Two := fun n c z ↦ Matrix.of fun i j ↦ ∫ ω, G n c z ω i j ∂P n
    let L := fittedSchurTraceLimit g k ρ
    ContinuousOn L K ∧
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ c z, z ∈ K → ‖E n c z - L z‖ < δ) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤ ‖G n c z ω - L z‖})
        atTop (𝓝 0) := by
  intro dim G E L
  have hη := EdgeTruncationBandwidth.of_quartic hposη hzero hquartic
  apply uniformTrace_of_convergent_sequences P K hK G L
  · intro z _ z₀ hz₀ hzlim
    obtain ⟨_, _, _, _, _, _, _, hfit⟩ :=
      gaussian_fittedTraceMatrix_tendsTo_explicitSchur_of_gramLimits hGram hEdge hLaw hFSW
        p q hg hk (hpos z₀ hz₀).1 (hpos z₀ hz₀).2 hp hq (fun n ↦ (z n).1) (fun n ↦ (z n).2)
        (continuous_fst.continuousAt.tendsto.comp hzlim)
        (continuous_snd.continuousAt.tendsto.comp hzlim) P
    exact (hfit R m u v hu hv ρ hρ hi hl η (1/8) hη).2
  · exact gaussian_fittedTrace_entry_sub_expectation_uniform_tail P R m u v hu hv hρ.le
      hi hl hp hq hK hpos hposη hzero hquartic

end Papers.arxiv_2612_50207.SphericalDesign
