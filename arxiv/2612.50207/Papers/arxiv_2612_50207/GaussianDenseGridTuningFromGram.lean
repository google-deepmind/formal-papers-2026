/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianDenseGridTuning
public import Papers.arxiv_2612_50207.GaussianSmoothedFreshCorrelationFromGram
import Mathlib.Tactic

/-! # Oracle scores at the maximizer of the smoothed criterion in Corollary 7.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- On finite ordered grids with vanishing covering radius, the reported and fresh-score
squared correlations at the maximizer converge to the oracle value for both centerings.
The same limits hold for any approximate maximizer with vanishing optimization error. -/
theorem gaussian_denseGrid_oracle_tuning_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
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
  apply gaussian_denseGrid_oracle_tuning_of_uniform_scores hFSW P R m u v hu hv hρ hρ₁
    hg hk hp hq hK hpos (η := η) hint grid hne hGK hmesh
  have haρ : |ρ| < 1 := by rwa [abs_of_pos hρ]
  apply gaussian_smoothed_grid_score_limits_of_tracking hFSW P R m u v hu hv haρ
    hi hl hg hk hp hq hK hpos (η := η)
  have hreport := (gaussian_smoothedCorrSq_uniform_to_fresh_of_gramLimits hGram hEdge hLaw hFSW
    P R m u v hu hv haρ hi hl hg hk hp hq hK hpos hposη hzero hquartic).1
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hreport ε hε)
    (fun _ ↦ zero_le) ?_
  exact fun n ↦ measure_mono fun _ ⟨c, z, hz, w, hw, h⟩ ↦
    ⟨c, z, hz, w, hw, Or.inr (h.trans (le_max_left _ _))⟩

end Papers.arxiv_2612_50207.SphericalDesign
