/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSmoothedFreshCorrelation
import Mathlib.Tactic

/-! # The common limiting criterion for smoothed ridge CCA tuning -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Uniform tracking of the fresh score and Proposition A.2 give a common deterministic
limit for the reported criterion and all fresh-score squared correlations on the search set. -/
theorem gaussian_smoothed_grid_score_limits_of_tracking
    (hFSW : FanSunWangGOEPolynomialConvergence)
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
    {η : ℕ → ℝ} :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
    let report := fun n c (ω : Ω n) (z : ℝ × ℝ) ↦ smoothedTraceCorrSqWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let fresh := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w
    let L := limitingScoreCorrSq g k ρ
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w, fit n c ω z w ∧
      ε ≤ |report n c ω z - fresh n w|}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ε ≤ |report n c ω z - L z|})
      atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w, fit n c ω z w ∧
      ε ≤ |fresh n w - L z|}) atTop (𝓝 0)) := by
  intro dim Z S report fresh fit L hreport
  have htarget := (gaussian_paired_score_limits_uniform_on_compacts hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK (fun z hz ↦ hpos z hz)).1
  constructor
  · intro ε hε
    have total := (hreport (ε/2) (half_pos hε)).add (htarget (ε/2) (half_pos hε))
    rw [zero_add] at total
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total (fun _ ↦ zero_le) ?_
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,z,hz,he⟩
    let w := selectedRidgeDirection z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
    have hw : fit n c ω z w := selectedRidgeDirection_isNormalizedLeading _
      (empiricalGram_posSemidef _) (dim n) (hpos z hz).1 (hpos z hz).2
    by_cases h : ε/2 ≤ |report n c ω z - fresh n w|
    · exact Or.inl ⟨c,z,hz,w,hw,h⟩
    refine Or.inr ⟨c,z,hz,w,hw,Or.inr ?_⟩
    have ht := abs_sub_le (report n c ω z) (fresh n w) (L z)
    change ε ≤ |report n c ω z - L z| at he
    change ε/2 ≤ |fresh n w - L z|
    linarith only [he, ht, lt_of_not_ge h]
  · intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htarget ε hε)
      (fun _ ↦ zero_le) ?_
    intro n
    apply measure_mono
    rintro ω ⟨c,z,hz,w,hw,he⟩
    exact ⟨c,z,hz,w,hw,Or.inr he⟩

/-- Uniform convergence to the deterministic squared correlation of Proposition A.2,
for the reported criterion and every fresh-score target, under both centerings. -/
theorem gaussian_smoothed_grid_score_limits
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
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)
    let report := fun n c (ω : Ω n) (z : ℝ × ℝ) ↦ smoothedTraceCorrSqWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let fresh := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w
    let L := limitingScoreCorrSq g k ρ
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ε ≤ |report n c ω z - L z|})
      atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w, fit n c ω z w ∧
      ε ≤ |fresh n w - L z|}) atTop (𝓝 0)) := by
  intro X Y hbulk
  apply gaussian_smoothed_grid_score_limits_of_tracking hFSW P R m u v hu hv hρ
    hi hl hg hk hp hq hK hpos (η := η)
  have hreport := (gaussian_smoothedCorrSq_uniform_to_fresh hFSW P R m u v hu hv hρ
    hi hl hg hk hp hq hp₁ hK hpos hposη hzero hquartic A B hA hB ha hb hbulk).1
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hreport ε hε)
    (fun _ ↦ zero_le) ?_
  exact fun n ↦ measure_mono fun _ ⟨c, z, hz, w, hw, h⟩ ↦
    ⟨c, z, hz, w, hw, Or.inr (h.trans (le_max_left _ _))⟩

end Papers.arxiv_2612_50207.SphericalDesign
