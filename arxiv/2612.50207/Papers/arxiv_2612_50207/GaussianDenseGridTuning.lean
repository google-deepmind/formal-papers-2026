/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianGridScoreLimits
public import Papers.arxiv_2612_50207.DenseGridOracleAttainment
public import Papers.arxiv_2612_50207.DenseGridOracleUpper
public import Papers.arxiv_2612_50207.DenseGridScoreSelection
public import Papers.arxiv_2612_50207.DenseGridScoreMean
public import Papers.arxiv_2612_50207.PosteriorGaussianInnovations
public import Papers.arxiv_2612_50207.ScoreCorrelationBounds
import Mathlib.Tactic

/-! # Corollary 7.2. Oracle performance on increasingly dense grids -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- Both score errors converge to zero, uniformly over the two centerings and all fitted
directions at the selected penalties. The second clause gives the two scalar limits for
each admissible choice of fitted direction, together with mean absolute convergence
and convergence of the expectations for measurable scores. -/
def SelectedGridScoreLimits {W : ℕ → Type*} (P : ∀ n, Measure (Ω n))
    (report : ∀ n, Bool → Ω n → ℝ) (fresh : ∀ n, W n → ℝ)
    (fit : ∀ n, Bool → Ω n → W n → Prop) (value : ℝ) : Prop :=
  (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c, ε ≤ |report n c ω - value| ∨
    ∃ w, fit n c ω w ∧ ε ≤ |fresh n w - value|}) atTop (𝓝 0)) ∧
  ∀ (c : Bool) (w : ∀ n, Ω n → W n), (∀ n, ∀ᵐ ω ∂P n, fit n c ω (w n ω)) →
    TendsToZeroInProbability P (fun n ω ↦ report n c ω - value) ∧
    TendsToZeroInProbability P (fun n ω ↦ fresh n (w n ω) - value) ∧
    ((∀ n, Measurable (fun ω ↦ fresh n (w n ω))) → (∀ n, Measurable (report n c)) →
      (Tendsto (fun n ↦ ∫ ω, |fresh n (w n ω) - value| ∂P n) atTop (𝓝 0) ∧
       Tendsto (fun n ↦ ∫ ω, fresh n (w n ω) ∂P n) atTop (𝓝 value)) ∧
      (Tendsto (fun n ↦ ∫ ω, |report n c ω - value| ∂P n) atTop (𝓝 0) ∧
       Tendsto (fun n ↦ ∫ ω, report n c ω ∂P n) atTop (𝓝 value)))

/-- A common uniform score limit gives oracle performance at exact and approximate
maximizers on dense grids. Theorem 4.1 supplies the oracle value of the limiting criterion. -/
theorem gaussian_denseGrid_oracle_tuning_of_uniform_scores
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ}
    (hint : (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) ∈ interior K)
    (grid : ℕ → List (ℝ × ℝ)) (hne : ∀ n, grid n ≠ [])
    (hGK : ∀ n z, z ∈ grid n → z ∈ K)
    (hmesh : Tendsto (fun n ↦ ⨆ z : K, Metric.infDist z.val
      (↑((grid n).toFinset) : Set (ℝ × ℝ))) atTop (𝓝 0)) :
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    let Z := fun n c ↦ ccaAnalysisRows (R n) (m n) c
    let S := fun n c (ω : Ω n) ↦ empiricalGram (Z n c ω)

    let report := fun n c (ω : Ω n) (z : ℝ × ℝ) ↦ smoothedTraceCorrSqWithDivisor
      (bulkRowCount c n) (dim n) z.1 z.2 (η n) (Z n c ω)
    let fresh := fun n (w : (J n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCorrSq H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    let fit := fun n c (ω : Ω n) z w ↦ IsNormalizedLeadingRidgeDirection (S n c ω) (dim n) z w

    let reaches := fun (chosen : ∀ n, Bool → Ω n → ℝ × ℝ) ↦ SelectedGridScoreLimits P
      (fun n c ω ↦ report n c ω (chosen n c ω)) fresh (fun n c ω ↦ fit n c ω (chosen n c ω))
    let first := fun n c (ω : Ω n) ↦ firstGridMaximizer (grid n) (report n c ω)
    ((∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧
      ε ≤ |report n c ω z - limitingScoreCorrSq g k ρ z|}) atTop (𝓝 0)) ∧
     (∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c z, z ∈ K ∧ ∃ w, fit n c ω z w ∧
      ε ≤ |fresh n w - limitingScoreCorrSq g k ρ z|}) atTop (𝓝 0))) →
    ∃ X Y : ℝ,
      (if g*k < (ρ^2)^2 then
        X ∈ Ioo 0 1 ∧ Y ∈ Ioo 0 1 ∧ oracleOverlapEquations g k (ρ^2) X Y ∧
          ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
            oracleOverlapEquations g k (ρ^2) x y → x = X ∧ y = Y
       else X = 0 ∧ Y = 0) ∧
      (∀ c : Bool, SphericalOracleDecisionLimits p q ρ c (X*Y)) ∧
      reaches first (ρ^2*X*Y) ∧
      ∀ (chosen : ∀ n, Bool → Ω n → ℝ × ℝ) (slack : ∀ n, Ω n → ℝ),
        (∀ n c ω, chosen n c ω ∈ grid n) → TendsToZeroInProbability P slack →
        (∀ n, ∀ᵐ ω ∂P n, ∀ c z, z ∈ grid n →
          report n c ω z ≤ report n c ω (chosen n c ω) + slack n ω) →
        reaches chosen (ρ^2*X*Y) := by
  classical
  intro dim Z S report fresh fit reaches first hlim
  obtain ⟨X,Y,hspec,hdecision,heq⟩ := denseGrid_oracle_attainment hFSW p q hρ hρ₁ hg hk
    hp hq hK hpos hint
  let zStar := (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ)
  have hz : zStar ∈ K := interior_subset hint
  have haρ : |ρ| < 1 := by rwa [abs_of_pos hρ]
  have hc := limitingScoreCorrSq_continuousAt hg hk (hpos _ hz).1 (hpos _ hz).2 haρ
  have hupper (z : ℝ × ℝ) (hz' : z ∈ K) :
      limitingScoreCorrSq g k ρ z ≤ limitingScoreCorrSq g k ρ zStar := by
    dsimp only [zStar]
    rw [heq]
    simpa only [mul_assoc] using limitingScoreCorrSq_le_oracle hFSW p q hρ hρ₁ hg hk hp hq
      (hdecision false) (hpos z hz').1 (hpos z hz').2
  let G := fun n ↦ (grid n).toFinset
  have hneG (n : ℕ) : (G n).Nonempty := by
    obtain ⟨z,hz'⟩ := List.exists_mem_of_ne_nil (grid n) (hne n)
    exact ⟨z,List.mem_toFinset.mpr hz'⟩
  have hdense := denseGrid_of_coverRadius_tendsto K hK G hneG hmesh
  have rule (chosen : ∀ n, Bool → Ω n → ℝ × ℝ) (slack : ∀ n, Ω n → ℝ)
      (hmem : ∀ n c ω, chosen n c ω ∈ grid n) (hs : TendsToZeroInProbability P slack)
      (hm : ∀ n, ∀ᵐ ω ∂P n, ∀ c z, z ∈ grid n →
        report n c ω z ≤ report n c ω (chosen n c ω) + slack n ω) : reaches chosen (ρ^2*X*Y) := by
    have ht := denseGrid_score_selection P K G (fun n z hz' ↦ hGK n z (List.mem_toFinset.mp hz'))
      hdense (limitingScoreCorrSq g k ρ) zStar hz hc hupper report (fun n _ _ _ ↦ fresh n) fit
      chosen (fun n c ω ↦ List.mem_toFinset.mpr (hmem n c ω)) slack hs
      (fun n ↦ (hm n).mono (fun _ h c z hzg ↦ h c z (List.mem_toFinset.mp hzg))) hlim.1 hlim.2
    change limitingScoreCorrSq g k ρ zStar = _ at heq
    rw [heq] at ht
    refine ⟨ht, ?_⟩
    intro c w hw
    obtain ⟨hr,hf⟩ := selected_scores_tendsto_of_joint_tail P _ (fun n _ _ ↦ fresh n) _ _ ht c w hw
    refine ⟨hr,hf,?_⟩
    intro hfm hrm
    have hXY : X ∈ Icc (0 : ℝ) 1 ∧ Y ∈ Icc (0 : ℝ) 1 := by
      split at hspec
      · exact ⟨⟨hspec.1.1.le,hspec.1.2.le⟩,⟨hspec.2.1.1.le,hspec.2.1.2.le⟩⟩
      · simp [hspec.1,hspec.2]
    have hvalue : ρ^2*X*Y ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hXY.1.1) hXY.2.1,?_⟩
      calc
        ρ^2*X*Y ≤ ρ^2*1*1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hXY.1.2 (sq_nonneg _)) hXY.2.2 hXY.2.1
          (by positivity)
        _ ≤ 1 := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁.le)]
    apply denseGrid_score_pair_mean P _ _ hvalue hfm hrm _ _ hf hr
    · intro n ω
      exact covarianceCorrSq_mem_Icc _ (scoreCovariance_posSemidef _
        (posterior_spherical_covariance_posSemidef (u n) (v n) ρ (hu n) (hv n) haρ.le) _ _)
    · intro n ω
      exact smoothedTraceCorrSqWithDivisor_mem_Icc _ (dim n) _ _ _ _
  refine ⟨X,Y,hspec,hdecision,?_,rule⟩
  apply rule first (fun _ _ ↦ 0)
  · intro n c ω
    exact (firstGridMaximizer_spec (grid n) (report n c ω) (hne n)).1
  · intro ε hε
    simp [not_le.mpr hε]
  · intro n
    apply Filter.Eventually.of_forall
    intro ω c z hz'
    simpa only [add_zero] using (firstGridMaximizer_spec (grid n) (report n c ω) (hne n)).2.1 z hz'

/-- Corollary 7.2. Maximizing the smoothed squared correlation on a finite ordered grid
whose covering radius tends to zero attains the oracle score. Approximate maximizers
with optimization error tending to zero in probability have the same limits. -/
theorem gaussian_denseGrid_oracle_tuning
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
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
    (ha : ∀ n, (A n)ᵀ *ᵥ u n = Pi.single 0 1) (hb : ∀ n, (B n)ᵀ *ᵥ v n = Pi.single 0 1)
    (hint : (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) ∈ interior K)
    (grid : ℕ → List (ℝ × ℝ)) (hne : ∀ n, grid n ≠ [])
    (hGK : ∀ n z, z ∈ grid n → z ∈ K)
    (hmesh : Tendsto (fun n ↦ ⨆ z : K, Metric.infDist z.val
      (↑((grid n).toFinset) : Set (ℝ × ℝ))) atTop (𝓝 0)) :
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

    let reaches := fun (chosen : ∀ n, Bool → Ω n → ℝ × ℝ) ↦ SelectedGridScoreLimits P
      (fun n c ω ↦ report n c ω (chosen n c ω)) fresh (fun n c ω ↦ fit n c ω (chosen n c ω))
    let first := fun n c (ω : Ω n) ↦ firstGridMaximizer (grid n) (report n c ω)
    ∃ X Y : ℝ,
      (if g*k < (ρ^2)^2 then
        X ∈ Ioo 0 1 ∧ Y ∈ Ioo 0 1 ∧ oracleOverlapEquations g k (ρ^2) X Y ∧
          ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
            oracleOverlapEquations g k (ρ^2) x y → x = X ∧ y = Y
       else X = 0 ∧ Y = 0) ∧
      (∀ c : Bool, SphericalOracleDecisionLimits p q ρ c (X*Y)) ∧
      reaches first (ρ^2*X*Y) ∧
      ∀ (chosen : ∀ n, Bool → Ω n → ℝ × ℝ) (slack : ∀ n, Ω n → ℝ),
        (∀ n c ω, chosen n c ω ∈ grid n) → TendsToZeroInProbability P slack →
        (∀ n, ∀ᵐ ω ∂P n, ∀ c z, z ∈ grid n →
          report n c ω z ≤ report n c ω (chosen n c ω) + slack n ω) →
        reaches chosen (ρ^2*X*Y) := by
  intro bulkX bulkY hbulk
  apply gaussian_denseGrid_oracle_tuning_of_uniform_scores hFSW P R m u v hu hv hρ hρ₁
    hg hk hp hq hK hpos (η := η) hint grid hne hGK hmesh
  have haρ : |ρ| < 1 := by rwa [abs_of_pos hρ]
  exact gaussian_smoothed_grid_score_limits hFSW P R m u v hu hv haρ hi hl hg hk hp hq
    hp₁ hK hpos hposη hzero hquartic A B hA hB ha hb hbulk

end Papers.arxiv_2612_50207.SphericalDesign
