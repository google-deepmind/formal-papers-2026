/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DenseGridDecisionLower
public import Papers.arxiv_2612_50207.DenseGridDecisionRisk
public import Papers.arxiv_2612_50207.GaussianMovingBulkTransport
public import Papers.arxiv_2612_50207.OracleMinimaxLimit
import Mathlib.Tactic

/-! # Bayes and minimax limits for data-dependent ridge tuning -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

local notation "D[" n "," p "," q "]" => SphericalSample n (p n) (q n)

/-- The canonical Gaussian bulk law supplies the spectral estimates along every
deterministic sequence of population directions. -/
theorem StandardGaussianMovingBulkEstimates.sphericalGrid
    {p q : ℕ → ℕ} {hp₁ : ∀ n, 0 < p n} {g k ρ : ℝ} {K : Set (ℝ × ℝ)}
    (h : StandardGaussianMovingBulkEstimates p q hp₁ g k K) (hρ : |ρ| < 1) :
    SphericalGridBulkEstimates p q ρ hp₁ g k K := by
  intro θ
  have hu n := mem_sphere_zero_iff_norm.mp (θ n).1.property
  have hv n := mem_sphere_zero_iff_norm.mp (θ n).2.property
  choose A B hA hB ha hb using fun n ↦
    exists_aligned_view_frames (θ n).1.val (θ n).2.val (hu n) (hv n)
  refine ⟨A,B,hA,hB,ha,hb,?_⟩
  exact h.of_aligned_rows (fun n ↦ sphericalSamplingKernel n (p n) (q n) ρ (θ n))
    (fun n i (d : D[n,p,q]) ↦ d i) (fun _ ↦ 0)
    (fun n ↦ (θ n).1.val) (fun n ↦ (θ n).2.val) hu hv hρ
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).1)
    (fun n ↦ (sphericalSamplingKernel_rows n (p n) (q n) ρ (θ n)).2) A B hA hB ha hb

/-- Prior utility and worst-case loss of the actual normalized grid fit, with its excess
losses compared to randomized competitors observing the full data. -/
def SphericalGridDecisionLimits (p q : ℕ → ℕ) (ρ : ℝ)
    (chosen : ∀ n, Bool → D[n,p,q] → ℝ × ℝ) (U : ℝ) : Prop :=
  let a := fun n c (d : D[n,p,q]) ↦ gridRidgeAction n (p n) (q n) (chosen n c d) d
  ∃ ha : ∀ n c, Measurable (a n c), ∀ c : Bool,
    let W := fun n ↦ sphericalWorstLoss n (p n) (q n) ρ c
      (SphericalRandomizedRule.ofDeterministic (a n c) (ha n c))
    let V := fun n ↦ sphericalRuleUtility n (p n) (q n) ρ c (a n c)
    Tendsto V atTop (𝓝 U) ∧ Tendsto W atTop (𝓝 (1-U)) ∧
    Tendsto (fun n ↦ sphericalRandomizedBayesValue n (p n) (q n) ρ false - V n)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ W n - sphericalMinimaxValue n (p n) (q n) ρ false) atTop (𝓝 0)

/-- Expected utility along every deterministic orientation sequence suffices to attain
the full-data Bayes and minimax limits, for exact and approximate grid maximizers. -/
theorem gaussian_denseGrid_bayes_minimax_of_utility_lower
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n : ℕ ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n : ℕ ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    (η : ℕ → ℝ)
    (hint : (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) ∈ interior K)
    (grid : ℕ → List (ℝ × ℝ)) (hne : ∀ n, grid n ≠ [])
    (hlower : ∀ U : ℝ, SphericalOracleDecisionLimits p q ρ false U →
      ∀ chosen : ∀ n, Bool → D[n,p,q] → ℝ × ℝ,
      (∀ n c d, chosen n c d ∈ grid n) → (∀ n c, Measurable (chosen n c)) →
      SphericalGridOptimization p q ρ η grid chosen →
      ∀ (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool) (b : ℝ), b < U →
        ∀ᶠ n in atTop, b ≤ sphericalFixedRuleUtility n (p n) (q n) ρ c
          (fun d ↦ gridRidgeAction n (p n) (q n) (chosen n c d) d) (θ n)) :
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
  intro first
  obtain ⟨X,Y,hspec,hdecision,_⟩ := denseGrid_oracle_attainment hFSW p q hρ hρ₁ hg hk
    hp hq hK hpos hint
  have rule (chosen : ∀ n, Bool → D[n,p,q] → ℝ × ℝ)
      (hmem : ∀ n c d, chosen n c d ∈ grid n) (hm : ∀ n c, Measurable (chosen n c))
      (ho : SphericalGridOptimization p q ρ η grid chosen) :
      SphericalGridDecisionLimits p q ρ chosen (X*Y) := by
    let a := fun n c (d : D[n,p,q]) ↦ gridRidgeAction n (p n) (q n) (chosen n c d) d
    have ha (n) (c) : Measurable (a n c) :=
      measurable_gridRidgeAction_of_mem n (p n) (q n) (grid n) (chosen n c) (hm n c) (hmem n c)
    refine ⟨ha,?_⟩
    intro c
    have lower := hlower (X*Y) (hdecision false) chosen hmem hm ho
    obtain ⟨hv,hw⟩ := denseGrid_decision_limits_of_utility_lower p q c (fun n ↦ a n c)
      (fun n ↦ ha n c) (hdecision c) (fun θ b hb ↦ lower θ c b hb)
    exact ⟨hv,hw,by simpa only [sub_self] using (hdecision false).1.sub hv,
      by simpa only [sub_self] using hw.sub (hdecision false).2.1⟩
  refine ⟨X,Y,hspec,hdecision,?_,rule⟩
  apply rule first
  · exact fun n c d ↦ (firstGridMaximizer_spec (grid n)
      (gridReportedScore n (p n) (q n) (bulkRowCount c n) (η n) d) (hne n)).1
  · exact fun n c ↦ measurable_gridFirstPenalty n (p n) (q n) (bulkRowCount c n) (η n) (grid n)
  · intro θ
    refine ⟨fun _ _ ↦ 0,?_,?_⟩
    · intro ε hε
      simp [not_le.mpr hε]
    · intro n
      apply Filter.Eventually.of_forall
      intro raw c z hz
      let f := gridReportedScore n (p n) (q n) (bulkRowCount c n) (η n) (sphericalAnalysisSample c raw)
      change f z ≤ f (firstGridMaximizer (grid n) f) + 0
      rw [add_zero]
      exact (firstGridMaximizer_spec (grid n) f (hne n)).2.1 z hz

/-- Decision conclusion of Corollary 7.2. Maximizing over an increasingly dense ordered
grid attains the Bayes utility and minimax loss of Theorem 4.1. The same holds for a
measurable approximate maximizer with vanishing error along every orientation sequence. -/
theorem gaussian_denseGrid_bayes_minimax
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n : ℕ ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n : ℕ ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k)) (hp₁ : ∀ n, 0 < p n)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hpos : ∀ z ∈ K, 0 < z.1 ∧ 0 < z.2)
    {η : ℕ → ℝ} (hposη : ∀ᶠ n in atTop, 0 < η n) (hzero : Tendsto η atTop (𝓝 0))
    (hquartic : Tendsto (fun n : ℕ ↦ (n:ℝ)*(η n)^4 / Real.log n) atTop atTop)
    (hint : (oracleRidgePenalty g ρ, oracleRidgePenalty k ρ) ∈ interior K)
    (grid : ℕ → List (ℝ × ℝ)) (hne : ∀ n, grid n ≠ [])
    (hGK : ∀ n z, z ∈ grid n → z ∈ K)
    (hmesh : Tendsto (fun n ↦ ⨆ z : K, Metric.infDist z.val
      (↑((grid n).toFinset) : Set (ℝ × ℝ))) atTop (𝓝 0))
    (hbulk : StandardGaussianMovingBulkEstimates p q hp₁ g k K) :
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
  intro U hdecision
  exact sphericalGrid_selected_utility_lower hFSW p q hρ hρ₁ hg hk hp hq hp₁ hK hpos
    hposη hzero hquartic hint grid hne hGK hmesh
    (hbulk.sphericalGrid (ρ := ρ) (by rwa [abs_of_pos hρ])) hdecision

end Papers.arxiv_2612_50207.SphericalDesign
