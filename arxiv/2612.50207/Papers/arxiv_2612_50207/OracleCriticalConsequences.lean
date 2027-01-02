/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleMinimaxLimit
public import Papers.arxiv_2612_50207.FixedOrientationOracleLimit
import Mathlib.Tactic

/-! # Vanishing decision value and the oracle score at criticality -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set
open scoped Topology

/-- Once the Bayes value tends to zero, the oracle attains the minimax loss
one and its fresh-score squared correlation tends to zero in mean square
at every deterministic sequence of population orientations. -/
theorem oracle_limits_of_vanishing_decision_value (p q : ℕ → ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (c : Bool)
    (hV : Tendsto (fun n ↦ sphericalDecisionValue n (p n) (q n) ρ c) atTop (𝓝 0)) :
    SphericalOracleDecisionLimits p q ρ c 0 ∧
      ∀ θ : (n : ℕ) → SphericalParameters (p n) (q n),
        Tendsto (fun n ↦ ∫ d, (sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
          (sphericalAnalysisSample c d) (θ n))^2
            ∂sphericalSamplingKernel n (p n) (q n) ρ (θ n)) atTop (𝓝 0) := by
  let a n := sphericalOracleUnitAction n (p n) (q n) ρ
  have ha n : Measurable (a n) := measurable_sphericalOracleUnitAction n (p n) (q n) ρ
  let U n := sphericalRuleUtility n (p n) (q n) ρ c (a n)
  have hu : Tendsto U atTop (𝓝 0) := squeeze_zero
    (fun n ↦ integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun n ↦ sphericalRuleUtility_le_decisionValue n (p n) (q n) ρ c (a n) (ha n)) hV
  have hconst n (hn : 2 ≤ n) (θ : SphericalParameters (p n) (q n)) :
      sphericalFixedRuleUtility n (p n) (q n) ρ c (a n) θ = U n :=
    (spherical_fixed_oracle_unit_utility_eq_prior n (p n) (q n) hn hρ hρ₁ c θ).trans
      (spherical_oracle_rule_utility_eq_prior_score n (p n) (q n) hn hρ hρ₁ c).symm
  have hL : Tendsto (fun n ↦ 1 - sphericalDecisionValue n (p n) (q n) ρ c)
      atTop (𝓝 (1-0)) := tendsto_const_nhds.sub hV
  have hR : Tendsto (fun n ↦ 1 - U n) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub hu
  have bounds n (hn : 2 ≤ n) :=
    sphericalMinimaxValue_sandwich n (p n) (q n) ρ c (a n) (ha n) (hconst n hn)
  constructor
  · refine ⟨hV.congr (fun n ↦ (sphericalRandomizedBayesValue_eq_decisionValue _ _ _ _ _).symm),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hR
        ((eventually_ge_atTop 2).mono fun n hn ↦ (bounds n hn).1)
        ((eventually_ge_atTop 2).mono fun n hn ↦ (bounds n hn).2), hu, ?_⟩
    exact hR.congr' ((eventually_ge_atTop 2).mono fun n hn ↦
      (sphericalRuleUtility_worstLoss_of_fixed n (p n) (q n) ρ c (a n) (ha n) (hconst n hn)).2.symm)
  · intro θ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV
    · exact .of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h := fixed_score_mse_eq n (p n) (q n) hn hρ.le hρ₁ c (θ n) 0
      simp only [sub_zero] at h
      rw [h]
      exact spherical_oracle_fresh_score_second_moment_le_decisionValue n (p n) (q n)
        ((abs_of_pos hρ).trans_le hρ₁.le) c

end Papers.arxiv_2612_50207
