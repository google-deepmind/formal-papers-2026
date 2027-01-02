/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianRandomCenterLimit
import Mathlib.Tactic

/-! # The local spectral hypotheses for the fitted-root application of Lemma C.3 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix MeasureTheory ProbabilityTheory Set SphericalDesign
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The local hypotheses of Proposition C.2 on the two bulk samples. The conditional
centers converge to e, the two marginal estimates have scale n^(-2/3), and the
averaged local law and square-root density bound hold on the stated window. -/
def HasBulkSchurEdgeEstimates (P : ∀ n, Measure (Ω n))
    (X : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (Y : Bool → ∀ n, Ω n → Matrix (Fin n) (Fin (q n)) ℝ)
    (x y : ℕ → ℝ) (hp : ∀ n, 0 < p n) (γ x₀ e : ℝ) : Prop :=
  ∃ (a R₀ A : ℝ) (eₙ : Bool → ∀ n, Ω n → ℝ) (L : Bool → ∀ n, Ω n → ℝ → ℝ)
    (m₀ : Bool → ∀ n, Ω n → ℝ → ℂ) (G : Bool → ∀ n, Set (Ω n)),
    let d := fun n : ℕ ↦ (n:ℝ)^(-(2/3:ℝ))
    let C := x₀+1 + (1+(a^2)⁻¹)*(gaussianDesignBound (γ+1) 1)^2
    let err := fun c n ω t ↦
      signedSampleSchurMinEigenvalue n (X c n ω) (Y c n ω) (x n) (y n) (hp n) t - L c n ω t
    0 < a ∧ 0 < R₀ ∧ 0 ≤ A ∧
    (∀ c, TendsToZeroInProbability P (fun n ω ↦ eₙ c n ω-e)) ∧
    (∀ c, Tendsto (fun n ↦ (P n).real (G c n)ᶜ) atTop (𝓝 0)) ∧
    (∀ c, ∀ᶠ n in atTop, ∀ ω ∈ G c n, a+R₀ ≤ eₙ c n ω ∧
      L c n ω (eₙ c n ω-d n) ≤ 0 ∧ 0 ≤ L c n ω (eₙ c n ω+d n)) ∧
    (∀ c, IsBoundedInProbabilityAtRate P
      (fun n ↦ (G c n).indicator (fun ω ↦ err c n ω (eₙ c n ω-d n))) d) ∧
    (∀ c, IsBoundedInProbabilityAtRate P
      (fun n ↦ (G c n).indicator (fun ω ↦ err c n ω (eₙ c n ω+d n))) d) ∧
    (∀ c, ∀ᶠ n in atTop, ∀ ω ∈ G c n, ∀ w : ℝ, d n ≤ w → w ≤ C*R₀ →
      (m₀ c n ω w).im ≤ A*Real.sqrt w) ∧
    (∀ c, HasAveragedLocalLawOn P (G c)
      (fun n ω w ↦ signedSampleSchurNormalizedTrace n (X c n ω) (Y c n ω)
        (x n) (y n) (eₙ c n ω) w) (m₀ c) (1/3) (C*R₀))

/-- Lemma C.3 with a common limiting weighted measure for the two centering
conventions. All conditions on the random center are stated on the original space. -/
theorem bulkTrace_randomCenter_of_schurEdgeEstimates (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (p n)))
    (T : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (q n)))
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 1) (P n))
    (hp : ∀ n, 0 < p n) {g k x₀ y₀ e s : ℝ} (hg : 0 < g)
    (hgp : Tendsto (fun n ↦ (p n:ℝ)/n) atTop (𝓝 g))
    (hkq : Tendsto (fun n ↦ (q n:ℝ)/n) atTop (𝓝 k))
    (x y : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (μ : VectorMeasure ℝ Two) (ν : Measure ℝ)
    [IsFiniteMeasure ν] (hpos : ∀ A, MeasurableSet A → (μ A).PosSemidef)
    (htrace : ∀ A, MeasurableSet A → (μ A).trace = ν.real A) (hsupp : ∀ᵐ z ∂ν, z ≤ e)
    {η : ℕ → ℝ} {ε : ℝ} (hη : EdgeTruncationBandwidth η ε) (he : e ≤ s)
    (t : Bool → ∀ n, Ω n → ℝ)
    (ht : ∀ c, TendsToZeroInProbability P (fun n ω ↦ t c n ω-s)) :
    let X := fun c n ↦ ccaAnalysisRows (R n) 0 c
    let Y := fun c n ↦ ccaAnalysisRows (T n) 0 c
    let S := fun c n (ω : Ω n) ↦ bulkGram n (fromCols (X c n ω) (Y c n ω))
    let first := fun n ↦ (⟨0, by have := hp n; simp; omega⟩ : Fin (Fintype.card (Fin (p n) ⊕ Fin (q n))))
    HasBulkSchurEdgeEstimates P X Y x y hp g x₀ e →
    (∀ c, HasRidgeMatrixWeakLimit P (S c) x y μ) →
    (∀ᶠ n in atTop, ∀ᵐ ω ∂(P n), ∀ c,
      selectedRidgeRoot (x n) (y n) (first n) (S c n ω) ≤ t c n ω) →
    μ.Integrable (fun z ↦ (s-z)⁻¹) ∧
      ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c,
        δ ≤ ‖smoothedRidgeTrace n (S c n ω) (x n) (y n) (η n) (t c n ω) -
          (-(∫ᵛ z, (s-z)⁻¹ ∂•μ))‖}) atTop (𝓝 0) := by
  intro X Y S first hloc hweak habove
  obtain ⟨a,R₀,A,eₙ,L,m₀,G,ha,hR₀,hA,hcenter,hG,hshape,hminus,hplus,hsqrt,hlaw⟩ := hloc
  have h := gaussian_smoothedRidgeTrace_randomCenter P R T hi hl hp hg hgp hkq x y hx hy
    hx₀ hy₀ ha eₙ e hcenter (fun _ ↦ ν) (fun _ ↦ μ) (fun _ ↦ hpos) (fun _ ↦ htrace)
    (fun _ ↦ hsupp) L m₀ G hG hR₀ hA hshape hminus hplus hsqrt hlaw hweak hη he t ht habove
  exact ⟨h.1 false,h.2⟩

end Papers.arxiv_2612_50207
