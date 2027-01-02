/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExpectedTraceSpectralInputs
public import Papers.arxiv_2612_50207.ExpectedTraceIdentification
public import Papers.arxiv_2612_50207.ExpectedTraceCentered
public import Papers.arxiv_2612_50207.ExpectedTraceCompact
public import Papers.arxiv_2612_50207.ExpectedTraceMatrix
public import Papers.arxiv_2612_50207.QuarticEdgeBandwidth
import Mathlib.Tactic

/-! # Uniform limit of the expected smoothed trace at the fitted leading root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The expected smoothed trace converges uniformly in operator norm to the
explicit Schur trace, and the observed trace converges uniformly in probability
to the same limit. Both statements hold jointly for known means and sample
centering. The bulk hypotheses are required along convergent penalty sequences
and include levels at which the fitted root tends to the bulk edge. -/
theorem gaussian_expectedTrace_uniform_to_explicitSchur
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k)) (hp₁ : ∀ n, 0 < p n)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
    (A : ∀ n, Matrix (Fin (p n+1)) (Fin (p n+1)) ℝ)
    (B : ∀ n, Matrix (Fin (q n+1)) (Fin (q n+1)) ℝ)
    (hA : ∀ n, (A n)ᵀ*A n=1) (hB : ∀ n, (B n)ᵀ*B n=1)
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1) :
    let X := fun c n ↦ ccaAnalysisRows (reducedBulkXRow (R n) (m n) (A n) (B n)) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (reducedBulkYRow (R n) (m n) (A n) (B n)) 0 c
    HasMovingBulkTraceEstimatesOn P X Y hp₁ g k K →
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let G := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) z.1 z.2 (η n)
    let E : ℕ → Bool → ℝ × ℝ → Two := fun n c z ↦ Matrix.of fun i j ↦ ∫ ω, G n c z ω i j ∂P n
    let L := fittedSchurTraceLimit g k ρ
    ContinuousOn L K ∧
      (∀ δ > 0, ∀ᶠ n in atTop, ∀ c z, z ∈ K → ‖E n c z - L z‖ < δ) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ δ ≤ ‖G n c z ω - L z‖})
        atTop (𝓝 0) := by
  intro X Y hbulk dim G E L
  have hη := EdgeTruncationBandwidth.of_quartic hposη hzero hquartic
  apply uniformTrace_of_convergent_sequences P K hK G L
  · intro z hz z₀ hz₀ hzlim
    obtain ⟨hlocal, μ, ν, hν, hpsd, htrace, hsupp, hweak⟩ := hbulk z hz z₀ hz₀ hzlim
    let : IsFiniteMeasure ν := hν
    exact (gaussian_fittedTraceMatrix_tendsTo_explicitSchur hFSW P R m u v hu hv hρ hi hl
      hg hk hp hq hp₁ _ _ (continuous_fst.continuousAt.tendsto.comp hzlim)
      (continuous_snd.continuousAt.tendsto.comp hzlim) (hpos _ hz₀).1 (hpos _ hz₀).2 hη
      A B hA hB ha hb μ ν hpsd htrace hsupp hlocal hweak).2.2
  · exact gaussian_fittedTrace_entry_sub_expectation_uniform_tail P R m u v hu hv hρ.le
      hi hl hp hq hK hpos hposη hzero hquartic

end Papers.arxiv_2612_50207.SphericalDesign
