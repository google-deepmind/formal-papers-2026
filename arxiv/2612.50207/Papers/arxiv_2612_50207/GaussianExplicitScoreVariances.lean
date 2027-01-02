/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExplicitScoreVariance
public import Papers.arxiv_2612_50207.GaussianUniformScoreVariances

/-! # Uniform convergence to the explicit variances of Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- The diagonal entries of the fresh-score covariance converge uniformly to the two
piecewise formulas, under either centering and for every choice at a tie. -/
theorem gaussian_paired_explicit_score_variances_uniform_of_fanSunWang
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (I n)) (μ : ∀ n, EuclideanSpace ℝ (I n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2) :
    let dim := fun n : ℕ ↦ (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega : 2 ≤ Fintype.card (I n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let err := fun (n : ℕ) (z : ℝ × ℝ) (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      let M := scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
      max |M 0 0 - explicitScoreVariance false g k ρ z| |M 1 1 - explicitScoreVariance true g k ρ z|
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
        IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧ ε ≤ err n z w}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}, err n z w) := by
  intro dim S err
  let f := fun z ↦ Real.log (fullRootLimit g k ρ z)
  let d (n : ℕ) (z : ℝ × ℝ) (w : (I n) → ℝ) :=
    let H := covariance ρ (u n) (v n)
    let M := scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    max |M 0 0 - (-deriv (fun x ↦ f (x,z.2)) z.1)| |M 1 1 - (-deriv (fun y ↦ f (z.1,y)) z.2)|
  have h (n) (z) (hz : z ∈ K) (w) : err n z w = d n z w := by
    obtain ⟨hx,hy⟩ := hpos z hz
    simp [err,d,f,explicitScoreVariance_eq_neg_penaltyPartial false hg hk hx hy,
      explicitScoreVariance_eq_neg_penaltyPartial true hg hk hx hy,penaltyPartial]
  obtain ⟨htail,hsup⟩ := gaussian_paired_score_variances_uniform_on_compacts_of_fanSunWang
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hK hpos
  constructor
  · intro ε hε
    have hevent (n : ℕ) :
        {ω | ∃ c z, z ∈ K ∧ ∃ w, IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧
          ε ≤ err n z w} =
        {ω | ∃ c z, z ∈ K ∧ ∃ w, IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w ∧
          ε ≤ d n z w} := by
      ext ω
      constructor <;> rintro ⟨c,z,hz,w,hw,he⟩ <;> refine ⟨c,z,hz,w,hw,?_⟩
      · rwa [← h n z hz w]
      · rwa [h n z hz w]
    simp_rw [hevent]
    exact htail ε hε
  · have heq (n : ℕ) (ω : Ω n) :
        (⨆ c : Bool, ⨆ z : K,
          ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}, err n z w) =
        ⨆ c : Bool, ⨆ z : K,
          ⨆ w : {w // IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) z w}, d n z w :=
      iSup_congr fun c ↦ iSup_congr fun z ↦ iSup_congr fun w ↦ h n z z.2 w
    simp_rw [heq]
    exact hsup

end Papers.arxiv_2612_50207.SphericalDesign
