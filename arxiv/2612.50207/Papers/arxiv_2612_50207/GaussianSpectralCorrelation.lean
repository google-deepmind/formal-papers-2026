/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSpectralPenaltyCompact
public import Papers.arxiv_2612_50207.SpectralScoreDirection
public import Papers.arxiv_2612_50207.SmoothedDirectionError
import Mathlib.Tactic

/-! # Consistency of the squared correlation estimate for the spectral procedure -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- Corollary C.5. At the implied penalties the reported squared correlation and
the correction computed from each spectral direction's own scores both estimate
the fresh-score squared correlation of that direction. The tail bound holds for
both centerings and all nonzero leading eigenvectors on the same sample, including
ties. Both estimates use zero when the largest spectral eigenvalue is nonpositive. -/
theorem gaussian_spectralCorrSq_consistent_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 k)) (hprod : g*k < 1)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n : ℝ)*(η n)^4 / Real.log n) atTop atTop) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let gx := fun n : ℕ ↦ ((p n+1 : ℕ) : ℝ)/n
    let gy := fun n : ℕ ↦ ((q n+1 : ℕ) : ℝ)/n
    let κ := fun n ↦ (gx n * gy n)^(1/4 : ℝ)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (μ n) c
    let L := fun n c (ω : Ω n) ↦
      (spectralMatrix_isHermitian (Z n c ω) (κ n)).eigenvalues₀ ((0 : Fin 2).castLE (dim n))
    let pen := fun n c (ω : Ω n) ↦ (gx n*L n c ω/κ n, gy n*L n c ω/κ n)
    let lead := fun n c (ω : Ω n) (z : (J n) → ℝ) ↦
      z ≠ 0 ∧ spectralMatrix (Z n c ω) (κ n) *ᵥ z = L n c ω • z
    let fresh := fun n (z : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (z ∘ Sum.inl) (z ∘ Sum.inr)
    let report := fun n c (ω : Ω n) ↦ if 0 < L n c ω then
      smoothedTraceCorrSqWithDivisor (bulkRowCount c n) (dim n)
        (pen n c ω).1 (pen n c ω).2 (η n) (Z n c ω) else 0
    let corrected := fun n c (ω : Ω n) (z : (J n) → ℝ) ↦ if 0 < L n c ω then
      smoothedDirectionCorrSqWithDivisor (bulkRowCount c n) (dim n) (pen n c ω) (η n)
        (Z n c ω) (normalizedSpectralDirection (Z n c ω) (pen n c ω) z) else 0
    let err := fun n c (ω : Ω n) (z : (J n) → ℝ) ↦
      max |report n c ω - fresh n z| |corrected n c ω z - fresh n z|
    (∃ K : Set (ℝ × ℝ), IsCompact K ∧ K.Nonempty ∧ (∀ a ∈ K, 0 < a.1 ∧ 0 < a.2) ∧
      Tendsto (fun n ↦ P n {ω | ∀ c : Bool, 0 < L n c ω ∧ pen n c ω ∈ K}) atTop (𝓝 1)) ∧
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, lead n c ω z ∧ ε ≤ err n c ω z})
      atTop (𝓝 0)) ∧
    ∀ (c : ∀ n, Ω n → Bool) (z : ∀ n, Ω n → (J n) → ℝ),
      (∀ n, ∀ᵐ ω ∂P n, lead n (c n ω) ω (z n ω)) →
      TendsToZeroInProbability P (fun n ω ↦ report n (c n ω) ω - fresh n (z n ω)) ∧
      TendsToZeroInProbability P
        (fun n ω ↦ corrected n (c n ω) ω (z n ω) - fresh n (z n ω)) := by
  intro dim gx gy κ Z L pen lead fresh report corrected err
  obtain ⟨K,hK,hne,hpos,hgood,hfail⟩ := gaussian_paired_spectralPenalties_compact
    hFSW P R μ u v hu hv hρ hi hl hg hk hp hq hprod
  refine ⟨⟨K,hK,hne,hpos,hgood⟩, ?_⟩
  have uniform := gaussian_smoothed_direction_errors_on_compact hGram hEdge hLaw hFSW
    P R μ u v hu hv hρ hi hl hg hk hp hq hK hpos hposη hzero hquartic
  have tail (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P n {ω | ∃ c z, lead n c ω z ∧ ε ≤ err n c ω z}) atTop (𝓝 0) := by
    have sum := hfail.add (uniform ε hε)
    rw [zero_add] at sum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sum
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,z,hz,herr⟩
    by_cases good : ∀ d : Bool, 0 < L n d ω ∧ pen n d ω ∈ K
    · apply Or.inr
      obtain ⟨hL,hmem⟩ := good c
      obtain ⟨hw,heq⟩ := spectral_normalizedDirection_spec (Z n c ω) hn (Nat.succ_pos _)
        (Nat.succ_pos _) hL z hz.1 hz.2
      let w := normalizedSpectralDirection (Z n c ω) (pen n c ω) z
      have hfresh : fresh n w = fresh n z :=
        heq (covariance ρ (u n) (v n)).toBlocks₁₁ (covariance ρ (u n) (v n)).toBlocks₁₂
          (covariance ρ (u n) (v n)).toBlocks₂₂
      refine ⟨c,pen n c ω,hmem,w,hw,?_⟩
      change ε ≤ max
        |smoothedTraceCorrSqWithDivisor (bulkRowCount c n) (dim n)
          (pen n c ω).1 (pen n c ω).2 (η n) (Z n c ω) - fresh n w|
        |smoothedDirectionCorrSqWithDivisor (bulkRowCount c n) (dim n)
          (pen n c ω) (η n) (Z n c ω) w - fresh n w|
      rw [hfresh]
      simpa only [err,report,corrected,ite_eq_left hL,w] using herr
    · exact Or.inl good
  refine ⟨tail, ?_⟩
  intro c z hz
  have selected (f : ∀ n, Ω n → ℝ)
      (hf : ∀ n ω, |f n ω| ≤ err n (c n ω) ω (z n ω)) :
      TendsToZeroInProbability P f := by
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tail ε hε)
      (fun _ ↦ zero_le) ?_
    intro n
    apply measure_mono_ae
    filter_upwards [hz n] with ω hw
    exact fun h ↦ ⟨c n ω,z n ω,hw,le_trans h (hf n ω)⟩
  exact ⟨selected _ (fun _ _ ↦ le_max_left _ _), selected _ (fun _ _ ↦ le_max_right _ _)⟩

end Papers.arxiv_2612_50207.SphericalDesign
