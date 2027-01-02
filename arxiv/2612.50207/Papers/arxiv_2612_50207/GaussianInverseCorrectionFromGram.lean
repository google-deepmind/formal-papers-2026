/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianInverseCorrectionLimit
public import Papers.arxiv_2612_50207.GaussianUniformSchurFromGram
import Mathlib.Tactic

/-! # Uniform convergence of the inverse correction from the Gaussian spectral estimates -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- For both centerings, the probability of a singular fitted correction factor or an inverse
error at least `δ > 0` anywhere on a compact set of positive penalties tends to zero.
The same Schur formula holds where the limiting fitted root equals the bulk edge. -/
theorem gaussian_smoothedTrace_inverse_uniform_to_schur_of_gramLimits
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
    let S := fun n c (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (m n) c ω)
    let H := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedRidgeTraceFactor (bulkRowCount c n)
      (S n c ω) (dim n) z.1 z.2 (η n)
    let s := fullRootLimit g k ρ
    let E := fun z ↦ dysonCoefficient (s z)
    let F := fun z ↦ schurTraceMatrixAt g k z (s z)
    let Astar := fun z ↦ (F z)⁻¹ * E z
    ContinuousOn Astar K ∧ (∃ C > 0, ∀ z ∈ K, ‖(F z)⁻¹‖ ≤ C) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
        (¬IsUnit (H n c z ω) ∨ δ ≤ ‖(H n c z ω)⁻¹ - Astar z‖)}) atTop (𝓝 0) := by
  intro dim S H s E F Astar
  obtain ⟨hGcont, _, hGtail⟩ :=
    gaussian_expectedTrace_uniform_to_explicitSchur_of_gramLimits hGram hEdge hLaw hFSW P R m u v
      hu hv hρ hi hl hg hk hp hq hK hpos hposη hzero hquartic
  have hroot := (gaussian_paired_full_root_uniform_on_compacts_of_fanSunWang hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos).1
  exact smoothedTrace_inverse_uniform_of_trace_and_root P S hg hk hρ hK hpos (η := η)
    hGcont hGtail hroot

end Papers.arxiv_2612_50207.SphericalDesign
