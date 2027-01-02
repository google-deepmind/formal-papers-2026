/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleDecisionBounds
public import Papers.arxiv_2612_50207.OracleDecisionRule
public import Papers.arxiv_2612_50207.OraclePriorValue
import Mathlib.Tactic

/-! # The strict-regime Bayes and minimax limits in Theorem 4.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set SphericalDesign
open scoped Topology

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

/-- The Bayes utility and minimax loss over randomized rules, followed by the
prior utility and worst-case loss of the normalized oracle ridge rule itself.
The centering flag specifies what is observed by a rule. -/
def SphericalOracleDecisionLimits (p q : ℕ → ℕ) (ρ : ℝ) (c : Bool) (u : ℝ) : Prop :=
  Tendsto (fun n ↦ sphericalRandomizedBayesValue n (p n) (q n) ρ c) atTop (𝓝 u) ∧
  Tendsto (fun n ↦ sphericalMinimaxValue n (p n) (q n) ρ c) atTop (𝓝 (1-u)) ∧
  Tendsto (fun n ↦ sphericalRuleUtility n (p n) (q n) ρ c
    (sphericalOracleUnitAction n (p n) (q n) ρ)) atTop (𝓝 u) ∧
  Tendsto (fun n ↦ sphericalWorstLoss n (p n) (q n) ρ c
    (SphericalRandomizedRule.ofDeterministic (sphericalOracleUnitAction n (p n) (q n) ρ)
      (measurable_sphericalOracleUnitAction n (p n) (q n) ρ))) atTop (𝓝 (1-u))

/-- When the two observations give the same limiting values, even an oracle fit
that discards the sample mean attains the benchmarks for full-data competitors. -/
theorem spherical_oracle_regret_against_full_data (p q : ℕ → ℕ) (ρ u : ℝ) (c : Bool)
    (hfull : SphericalOracleDecisionLimits p q ρ false u)
    (hfit : SphericalOracleDecisionLimits p q ρ c u) :
    Tendsto (fun n ↦ sphericalRandomizedBayesValue n (p n) (q n) ρ false -
      sphericalRuleUtility n (p n) (q n) ρ c (sphericalOracleUnitAction n (p n) (q n) ρ))
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ sphericalWorstLoss n (p n) (q n) ρ c
      (SphericalRandomizedRule.ofDeterministic (sphericalOracleUnitAction n (p n) (q n) ρ)
        (measurable_sphericalOracleUnitAction n (p n) (q n) ρ)) -
      sphericalMinimaxValue n (p n) (q n) ρ false) atTop (𝓝 0) := by
  obtain ⟨hB,hM,_⟩ := hfull
  obtain ⟨_,_,hU,hW⟩ := hfit
  exact ⟨by simpa only [sub_self] using hB.sub hU, by simpa only [sub_self] using hW.sub hM⟩

/-- If the mean full-data posterior optimum and the prior mean oracle utility
converge to the same value, the Bayes and minimax comparisons follow for the
chosen observation. The full-data upper bound applies also to centered fits. -/
theorem spherical_oracle_decision_limits_of_bounds (p q : ℕ → ℕ) {ρ u : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (c : Bool)
    (hpost : Tendsto (fun n ↦ ∫ d, sphericalOptimalUtility n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 u))
    (hscore : Tendsto (fun n ↦ (∫ z, sphericalOracleFreshScoreSquaredCorrelation
      n (p n) (q n) ρ (sphericalAnalysisSample c z.1) z.2 ∂J[n,p n,q n,ρ]) / ρ^2)
      atTop (𝓝 u)) :
    SphericalOracleDecisionLimits p q ρ c u := by
  let a n := sphericalOracleUnitAction n (p n) (q n) ρ
  have ha n : Measurable (a n) := measurable_sphericalOracleUnitAction n (p n) (q n) ρ
  let s n := (∫ z, sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
    (sphericalAnalysisSample c z.1) z.2 ∂J[n,p n,q n,ρ]) / ρ^2
  have fixed n (hn : 2 ≤ n) (θ : SphericalParameters (p n) (q n)) :
      sphericalFixedRuleUtility n (p n) (q n) ρ c (a n) θ = s n :=
    spherical_fixed_oracle_unit_utility_eq_prior n (p n) (q n) hn hρ hρ₁ c θ
  have horacle n (hn : 2 ≤ n) :=
    sphericalRuleUtility_worstLoss_of_fixed n (p n) (q n) ρ c (a n) (ha n) (fixed n hn)
  have haU : Tendsto (fun n ↦ sphericalRuleUtility n (p n) (q n) ρ c (a n)) atTop (𝓝 u) :=
    hscore.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ (horacle n hn).1.symm)
  have hdet : Tendsto (fun n ↦ sphericalDecisionValue n (p n) (q n) ρ c) atTop (𝓝 u) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le haU hpost
      (fun n ↦ sphericalRuleUtility_le_decisionValue n (p n) (q n) ρ c (a n) (ha n))
      (fun n ↦ (sphericalDecisionValue_bounds n (p n) (q n) ρ c).2)
  have hlow : Tendsto (fun n ↦ 1 - sphericalDecisionValue n (p n) (q n) ρ c)
      atTop (𝓝 (1-u)) := tendsto_const_nhds.sub hdet
  have hhigh : Tendsto (fun n ↦ 1 - s n) atTop (𝓝 (1-u)) := tendsto_const_nhds.sub hscore
  have bounds n (hn : 2 ≤ n) :=
    sphericalMinimaxValue_sandwich n (p n) (q n) ρ c (a n) (ha n) (fixed n hn)
  refine ⟨hdet.congr (fun n ↦ (sphericalRandomizedBayesValue_eq_decisionValue
    n (p n) (q n) ρ c).symm), ?_, haU, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      ((eventually_ge_atTop 2).mono fun n hn ↦ (bounds n hn).1)
      ((eventually_ge_atTop 2).mono fun n hn ↦ (bounds n hn).2)
  · exact hhigh.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ (horacle n hn).2.symm)

/-- Above the detection threshold one interior solution gives the sharp Bayes
utility and minimax loss, and oracle ridge attains both for either centering. -/
theorem spherical_supercritical_oracle_bayes_minimax
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (ht : g*k < (ρ^2)^2) :
    ∃ X ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ Ioo (0 : ℝ) 1, oracleOverlapEquations g k (ρ^2) X Y ∧
      ∀ c : Bool, SphericalOracleDecisionLimits p q ρ c (X*Y) := by
  obtain ⟨X,hX,Y,hY,he⟩ := (interior_overlaps_iff_above_threshold hg hk (sq_pos_of_pos hρ)
    ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hρ]))).2 ht
  refine ⟨X,hX,Y,hY,he,fun c ↦ spherical_oracle_decision_limits_of_bounds p q hρ hρ₁ c ?_ ?_⟩
  · exact spherical_supercritical_expected_posterior_value
      hFSW p q hρ hρ₁ hg hk hp hq hX hY he ht
  · exact spherical_supercritical_prior_score_div_mean hFSW p q hρ hρ₁ hg hk hp hq hX hY he c

/-- Strictly below threshold the best prior utility tends to zero, the minimax
loss tends to one, and the oracle fit has the same two limits. -/
theorem spherical_subcritical_oracle_bayes_minimax
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (ht : (ρ^2)^2 < g*k) (c : Bool) :
    SphericalOracleDecisionLimits p q ρ c 0 := by
  exact spherical_oracle_decision_limits_of_bounds p q hρ hρ₁ c
    (spherical_subcritical_optimal_expected_utility hFSW p q hρ.le hρ₁ hg hk hp hq ht).1
    (spherical_subcritical_prior_score_div_mean hFSW p q hρ hρ₁ hg hk hp hq ht c)

end Papers.arxiv_2612_50207
