/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianDenseGridDecision
public import Papers.arxiv_2612_50207.GaussianDenseGridTuningFromGram
public import Papers.arxiv_2612_50207.DenseGridOracleUpper
public import Papers.arxiv_2612_50207.OracleMinimaxLimit
import Mathlib.Tactic

/-! # Decision limits for the tuned estimator in Corollary 7.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

local notation "D[" n "," p "," q "]" => SphericalSample n (p n) (q n)

/-- Under the four spectral inputs of Theorem 7.1, maximizing the smoothed score on
increasingly dense grids attains the Bayes utility and minimax loss of Theorem 4.1.
Both conclusions hold for either centering and measurable approximate maximizers. -/
theorem gaussian_denseGrid_bayes_minimax_of_gramLimits
    (hGram : StandardGaussianFeatureGramLimits) (hEdge : FanJohnstoneGaussianLeftEdgeEstimate)
    (hLaw : FanJohnstoneGaussianAveragedEstimate) (hFSW : FanSunWangGOEPolynomialConvergence)
    (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n : ℕ ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n : ℕ ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
    (hint : (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) ∈ interior K)
    (grid : ℕ → List (ℝ × ℝ)) (hne : ∀ n, grid n ≠ [])
    (hGK : ∀ n z, z ∈ grid n → z ∈ K)
    (hmesh : Tendsto (fun n ↦ ⨆ z : K, Metric.infDist z.val
      (↑((grid n).toFinset) : Set (ℝ × ℝ))) atTop (𝓝 0)) :
    let first := fun n c ↦ gridFirstPenalty n (p n) (q n) (bulkRowCount c n) (η n) (grid n)
    ∃ X Y : ℝ,
      (if g*k < (ρ^2)^2 then
        X ∈ Ioo 0 1 ∧ Y ∈ Ioo 0 1 ∧ oracleOverlapEquations g k (ρ^2) X Y ∧
          ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
            oracleOverlapEquations g k (ρ^2) x y → x = X ∧ y = Y
       else X = 0 ∧ Y = 0) ∧
      (∀ c, SphericalOracleDecisionLimits p q ρ c (X*Y)) ∧
      SphericalGridDecisionLimits p q ρ first (X*Y) ∧
      ∀ chosen : ∀ n, Bool → D[n,p,q] → ℝ × ℝ,
        (∀ n c d, chosen n c d ∈ grid n) → (∀ n c, Measurable (chosen n c)) →
        SphericalGridOptimization p q ρ η grid chosen →
        SphericalGridDecisionLimits p q ρ chosen (X*Y) := by
  apply gaussian_denseGrid_bayes_minimax_of_utility_lower hFSW p q hρ hρ₁ hg hk hp hq
    hK hpos η hint grid hne
  intro U hdecision chosen hmem hmeas hopt θ c b hb
  apply sphericalGrid_selected_utility_lower_of_score_limits p q hρ η hpos grid hGK
    chosen hmem hmeas θ c b hb
  let P n := sphericalSamplingKernel n (p n) (q n) ρ (θ n)
  let chosenRaw n c (d : D[n,p,q]) := chosen n c (sphericalAnalysisSample c d)
  obtain ⟨X,Y,_,hbench,_,hselected⟩ := gaussian_denseGrid_oracle_tuning_of_gramLimits
    hGram hEdge hLaw hFSW P
    (fun _ i d ↦ d i) (fun _ ↦ 0) (fun n ↦ (θ n).1.val) (fun n ↦ (θ n).2.val)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).1.property)
    (fun n ↦ mem_sphere_zero_iff_norm.mp (θ n).2.property) hρ hρ₁
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2)
    hg hk hp hq hK hpos hposη hzero hquartic hint grid hne hGK hmesh
  have hU : X*Y = U := tendsto_nhds_unique (hbench false).1 hdecision.1
  obtain ⟨slack,hs,hop⟩ := hopt θ
  rw [← hU, ← mul_assoc]
  exact hselected chosenRaw slack (fun n c' d ↦ hmem n c' _) hs hop

end Papers.arxiv_2612_50207.SphericalDesign
