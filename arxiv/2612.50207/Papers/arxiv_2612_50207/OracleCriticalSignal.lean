/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleCriticalGaussian
public import Papers.arxiv_2612_50207.OracleCriticalComparison
public import Papers.arxiv_2612_50207.OracleCriticalOverlap
public import Papers.arxiv_2612_50207.OracleCriticalConsequences
public import Papers.arxiv_2612_50207.OracleMinimaxLimit
import Mathlib.Tactic

/-! # The equality case of the oracle theorem -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set SphericalDesign
open scoped Topology

/-- At every sample size the best utility at the weaker signal is bounded by
the best full-data utility at the stronger signal, including independent
randomization and either centering for the weaker fit. -/
theorem spherical_bayes_value_mono_signal (n p q : ℕ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hrs : r ≤ s) (hs₁ : s ≤ 1) (c : Bool) :
    sphericalRandomizedBayesValue n p q r c ≤ sphericalRandomizedBayesValue n p q s false := by
  rw [sphericalRandomizedBayesValue_eq_decisionValue, sphericalRandomizedBayesValue_eq_decisionValue]
  let T := fun w : SphericalSample n p q × SphericalSample n p q ↦
    fun i ↦ sphericalDegradeRow (r/s) (Real.sqrt (1-(r/s)^2)) (w.1 i) (w.2 i)
  have hT : Measurable T :=
    (spherical_degradation_sample_law n (sphericalReferenceParameters p q) hr hs hrs hs₁).measurable
  exact spherical_decision_value_le_of_simulation n p q r s c (sphericalNoiseLaw n p q) T hT
    (fun θ ↦ spherical_degradation_sample_law n θ hr hs hrs hs₁)

/-- At the detection threshold the best prior utility tends to zero. The
comparison only uses strict-regime limits at fixed stronger signals. -/
theorem spherical_critical_decision_value
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (ht : g*k = (ρ^2)^2) (c : Bool) :
    Tendsto (fun n ↦ sphericalDecisionValue n (p n) (q n) ρ c) atTop (𝓝 0) := by
  have hd := sq_pos_of_pos hρ
  have hd₁ : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).2 (by rwa [abs_of_pos hρ])
  let B := fun s : ℝ ↦ (s^2-ρ^2)/(s^2*(1-ρ^2))
  have hb : ContinuousAt B ρ := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact mul_ne_zero hd.ne' (sub_pos.mpr hd₁).ne'
  have hb0 : B ρ = 0 := by simp [B]
  have hb' : Tendsto B (𝓝[>] ρ) (𝓝 0) := hb0 ▸ hb.continuousWithinAt.tendsto
  apply tendsto_order.2
  constructor
  · intro a ha
    exact .of_forall fun n ↦ ha.trans_le (sphericalDecisionValue_bounds n (p n) (q n) ρ c).1
  · intro ε hε
    have right : ∀ᶠ s in 𝓝[>] ρ, ρ < s := self_mem_nhdsWithin
    have below : ∀ᶠ s in 𝓝[>] ρ, s < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ₁)
    have near : ∀ᶠ s in 𝓝[>] ρ, ρ < s ∧ s < 1 ∧ B s < ε := by
      filter_upwards [right, below, (tendsto_order.1 hb').2 ε hε] with s h₁ h₂ h₃
      exact ⟨h₁,h₂,h₃⟩
    obtain ⟨s,hrs,hs₁,hsmall⟩ := near.exists
    have hs := hρ.trans hrs
    have hs₂ : ρ^2 < s^2 := (sq_lt_sq₀ hρ.le hs.le).2 hrs
    have hthr : g*k < (s^2)^2 := ht ▸ (sq_lt_sq₀ hd.le (sq_nonneg s)).2 hs₂
    obtain ⟨X,hX,Y,hY,he,hlim⟩ := spherical_supercritical_oracle_bayes_minimax
      hFSW p q hs hs₁ hg hk hp hq hthr
    have hXY : X*Y < ε := (oracleOverlapProduct_le_critical hd hd₁ (sq_pos_of_pos hs)
      ((sq_lt_one_iff_abs_lt_one s).2 (by rwa [abs_of_pos hs])) ht hX hY he).trans_lt hsmall
    obtain ⟨hB,_⟩ := hlim false
    filter_upwards [(tendsto_order.1 hB).2 ε hXY] with n hn
    rw [← sphericalRandomizedBayesValue_eq_decisionValue]
    exact (spherical_bayes_value_mono_signal n (p n) (q n) hρ.le hs hrs.le hs₁.le c).trans_lt hn

/-- Theorem 4.1 at equality: both oracle fits attain Bayes utility zero and
minimax loss one in the limit. Their fresh-score squared correlation tends
to zero in mean square at every deterministic sequence of directions. -/
theorem spherical_critical_oracle_bayes_minimax_and_score
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (ht : g*k = (ρ^2)^2) (c : Bool) :
    SphericalOracleDecisionLimits p q ρ c 0 ∧
      ∀ θ : (n : ℕ) → SphericalParameters (p n) (q n),
        Tendsto (fun n ↦ ∫ d, (sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
          (sphericalAnalysisSample c d) (θ n))^2
            ∂sphericalSamplingKernel n (p n) (q n) ρ (θ n)) atTop (𝓝 0) :=
  oracle_limits_of_vanishing_decision_value p q hρ hρ₁ c
    (spherical_critical_decision_value hFSW p q hρ hρ₁ hg hk hp hq ht c)

end Papers.arxiv_2612_50207
