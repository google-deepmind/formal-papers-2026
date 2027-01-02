/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianCorrectedCovarianceLimit
public import Papers.arxiv_2612_50207.GaussianCompactScoreLimits
public import Papers.arxiv_2612_50207.OutlierCorrectedCovariance
public import Papers.arxiv_2612_50207.NormalizedTraceBounds
import Mathlib.Tactic

/-! # Uniform estimation of the covariance of fresh scores in the one-pair model -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- If the corrected covariance of every normalized leading fit converges uniformly to
the Schur formula, Proposition A.2 identifies its fresh-score target, also at a tied root. -/
theorem gaussian_smoothedCovariance_uniform_to_fresh_of_corrected_limit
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
    let Aη := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      (smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) z.1 z.2 (η n))⁻¹
    let Vw := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦ scoreCovariance (S n c ω).toBlocks₁₁
      (S n c ω).toBlocks₁₂ (S n c ω).toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let estimate := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCovarianceWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let corrected := fun n c z (ω : Ω n) w ↦ Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ
    let target := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w
    let err := fun n c z (ω : Ω n) w ↦ max ‖estimate n c z ω - target n w‖
      ‖corrected n c z ω w - target n w‖
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w, fit n c ω z w ∧
      ε ≤ ‖corrected n c z ω w - limitingCorrectedScoreCovariance g k ρ z‖}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ ε ≤ err n c z ω w}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // fit n c ω z.1 w}, err n c z.1 ω w.1) := by
  intro dim Z S Aη Vw estimate corrected target fit err hcorrected
  let M := limitingScoreMatrix g k ρ
  have hfresh := (gaussian_paired_score_limits_uniform_on_compacts hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK (fun z hz ↦ hpos z hz)).1
  have tail (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ ε ≤ err n c z ω w}) atTop (𝓝 0) := by
    have both := (hcorrected (ε/2) (half_pos hε)).add (hfresh (ε/6) (by positivity))
    rw [zero_add] at both
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both (fun _ ↦ zero_le) ?_
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,z,hz,w,hw,herr⟩
    -- The reported estimate uses one of the admissible directions, also at a tie.
    obtain ⟨w',hw',hbad⟩ : ∃ w', fit n c ω z w' ∧ ε ≤ ‖corrected n c z ω w' - target n w‖ := by
      rcases le_max_iff.mp herr with h | h
      · let w₀ := selectedRidgeDirection z.1 z.2 ((0 : Fin 2).castLE (dim n)) (S n c ω)
        refine ⟨w₀, selectedRidgeDirection_isNormalizedLeading _ (empiricalGram_posSemidef _)
          (dim n) (hpos z hz).1 (hpos z hz).2, ?_⟩
        have heq : estimate n c z ω = corrected n c z ω w₀ :=
          congrArg (fun T : Two ↦ Aη n c z ω * T * (Aη n c z ω)ᵀ)
            (trainingScoreCovariance_eq_scoreCovariance (dim n) z.1 z.2 (Z n c ω))
        rwa [← heq]
      · exact ⟨w,hw,h⟩
    by_cases hc : ε/2 ≤ ‖corrected n c z ω w' - limitingCorrectedScoreCovariance g k ρ z‖
    · exact Or.inl ⟨c,z,hz,w',hw',hc⟩
    right
    refine ⟨c,z,hz,w,hw,Or.inl ?_⟩
    by_contra! hentries
    have ht := two_opNorm_le_of_entries (target n w - M z) (by positivity : 0 ≤ ε/6)
      (fun i j ↦ (hentries i j).le)
    rw [limitingCorrectedScoreCovariance_eq_fresh hg hk (hpos z hz).1 (hpos z hz).2 hρ] at hc
    change ¬ ε/2 ≤ ‖corrected n c z ω w' - M z‖ at hc
    have tri := dist_triangle (corrected n c z ω w') (M z) (target n w)
    rw [dist_comm (M z) (target n w)] at tri
    simp only [dist_eq_norm] at tri
    linarith only [lt_of_not_ge hc, ht, tri, hbad, hε]
  refine ⟨tail, ?_⟩
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tail (ε/2) (half_pos hε)) (fun _ ↦ zero_le) ?_
  intro n
  apply measure_mono
  intro ω hsup
  by_contra h
  have bound (c : Bool) (z : K) (w : {w // fit n c ω z.1 w}) :
      err n c z.1 ω w.1 ≤ ε/2 := le_of_not_ge (fun hh ↦ h ⟨c,z.1,z.2,w.1,w.2,hh⟩)
  change ε ≤ |⨆ c : Bool, ⨆ z : K, ⨆ w : {w // fit n c ω z.1 w}, err n c z.1 ω w.1| at hsup
  rw [abs_of_nonneg (Real.iSup_nonneg fun c ↦ Real.iSup_nonneg fun z ↦ Real.iSup_nonneg fun w ↦
    (norm_nonneg _).trans (le_max_left _ _))] at hsup
  exact (half_lt_self hε).not_ge (hsup.trans (Real.iSup_le (fun c ↦ Real.iSup_le
    (fun z ↦ Real.iSup_le (bound c z) (half_pos hε).le) (half_pos hε).le) (half_pos hε).le))

/-- On a compact set of positive penalties, the reported smoothed estimate tracks the
population covariance of the scores of every normalized leading direction. Using that
direction's own training scores in the correction gives the same consistency guarantee.
One event controls both centering conventions, including at tied leading roots. -/
theorem gaussian_smoothedCovariance_uniform_to_fresh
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
    let Aη := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦
      (smoothedRidgeTraceFactor (bulkRowCount c n) (S n c ω) (dim n) z.1 z.2 (η n))⁻¹
    let Vw := fun n c (ω : Ω n) (w : (J n) → ℝ) ↦ scoreCovariance (S n c ω).toBlocks₁₁
      (S n c ω).toBlocks₁₂ (S n c ω).toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let estimate := fun n c (z : ℝ × ℝ) (ω : Ω n) ↦ smoothedTraceCovarianceWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let corrected := fun n c z (ω : Ω n) w ↦ Aη n c z ω * Vw n c ω w * (Aη n c z ω)ᵀ
    let target := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w
    let err := fun n c z (ω : Ω n) w ↦ max ‖estimate n c z ω - target n w‖
      ‖corrected n c z ω w - target n w‖
    (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w,
      fit n c ω z w ∧ ε ≤ err n c z ω w}) atTop (𝓝 0)) ∧
      TendsToZeroInProbability P (fun n ω ↦ ⨆ c : Bool, ⨆ z : K,
        ⨆ w : {w // fit n c ω z.1 w}, err n c z.1 ω w.1) := by
  intro X Y hbulk
  apply gaussian_smoothedCovariance_uniform_to_fresh_of_corrected_limit hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hK hpos (η := η)
  exact (gaussian_smoothedCovariance_uniform_to_congruence hFSW P R m u v
    hu hv hρ hi hl hg hk hp hq hp₁ hK hpos hposη hzero hquartic A B hA hB ha hb hbulk).2.2

end Papers.arxiv_2612_50207.SphericalDesign
