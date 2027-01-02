/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleGaussianSimplicity
public import Papers.arxiv_2612_50207.OracleScoreRotation
public import Papers.arxiv_2612_50207.FixedOrientationRisk
public import Papers.arxiv_2612_50207.OracleFreshScoreLimit
public import Papers.arxiv_2612_50207.SubcriticalOracleFreshScore
import Mathlib.Tactic

/-! # Population score correlation at fixed signal directions -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory Set SphericalDesign
open scoped Topology

local notation "K[" n "," p "," q "," ρ "]" => sphericalSamplingKernel n p q ρ
local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

attribute [local irreducible] sphericalOracleFreshScoreSquaredCorrelation

theorem measurable_analyzed_score (n p q : ℕ) (ρ : ℝ) (c : Bool) :
    Measurable (fun z : SphericalSample n p q × SphericalParameters p q ↦
      sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c z.1) z.2) := by
  let T (z : SphericalSample n p q × SphericalParameters p q) :=
    (sphericalAnalysisSample c z.1,z.2)
  have hT : Measurable T :=
    ((measurable_sphericalAnalysisSample n p q c).comp measurable_fst).prodMk measurable_snd
  change Measurable (Function.uncurry (sphericalOracleFreshScoreSquaredCorrelation n p q ρ) ∘ T)
  exact (measurable_sphericalOracleFreshScoreSquaredCorrelation n p q ρ).comp hT

theorem integral_test_set {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (f : D → ℝ) (hf : Measurable f) {E : Set ℝ} (hE : MeasurableSet E) :
    (∫ d, E.indicator (1 : ℝ → ℝ) (f d) ∂μ) = (μ.map f).real E := by
  have hm : Measurable (E.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hE
  rw [← integral_map hf.aemeasurable hm.aestronglyMeasurable]
  exact integral_indicator_one hE

/-- For n ≥ 2 the law of the oracle score under every fixed orientation equals its
law under the spherical prior. The original measurable ridge selection may break ties
in any manner, since the leading root is simple almost surely at positive penalties. -/
theorem spherical_fixed_oracle_fresh_score_law (n p q : ℕ) (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (c : Bool) (θ : SphericalParameters p q) :
    (K[n,p,q,ρ] θ).map (fun d ↦ sphericalOracleFreshScoreSquaredCorrelation n p q ρ
        (sphericalAnalysisSample c d) θ) =
      J[n,p,q,ρ].map (fun z ↦ sphericalOracleFreshScoreSquaredCorrelation n p q ρ
        (sphericalAnalysisSample c z.1) z.2) := by
  let Q := fun z : SphericalSample n p q × SphericalParameters p q ↦
    sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c z.1) z.2
  have hQ : Measurable Q := measurable_analyzed_score n p q ρ c
  have hθ : Measurable (fun d ↦ Q (d,θ)) := hQ.comp (measurable_id.prodMk measurable_const)
  have ha : |ρ| < 1 := by rwa [abs_of_nonneg hρ]
  ext E hE
  let F := fun z ↦ E.indicator (1 : ℝ → ℝ) (Q z)
  have hF : Measurable F := (measurable_const.indicator hE).comp hQ
  have hB z : ‖F z‖ ≤ 1 := by
    by_cases h : Q z ∈ E <;> simp [F, h]
  have h := spherical_fixed_risk_eq_joint n p q ρ ha F hF 1 hB (by
    intro a A B hA hB' hu hv
    rcases eq_or_lt_of_le hρ with hz | hp
    · subst ρ
      exact .of_forall fun d ↦ by simp only [F,Q,sphericalOracleFreshScoreSquaredCorrelation_eq,
        zero_pow (by decide : 2 ≠ 0),zero_mul]
    · have hpens (m : ℕ) : 0 < oracleRidgePenalty (((m+1:ℕ):ℝ)/n) ρ := by
        have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hlt : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).2 ha)
        unfold oracleRidgePenalty
        positivity
      filter_upwards [sphericalSamplingKernel_ae_ridge_gap_pos n p q ρ ha hn a c
        (hpens p) (hpens q)] with d hd
      have eqn := sphericalOracleFreshScoreSquaredCorrelation_rotate ρ A B hA hB' d c a
        (sphericalReferenceParameters p q) hu hv (hpens p) (hpens q) hd
      exact congrArg (E.indicator (1 : ℝ → ℝ)) eqn.symm) θ
  change (∫ d, E.indicator 1 (Q (d,θ)) ∂K[n,p,q,ρ] θ) =
    ∫ z, E.indicator 1 (Q z) ∂J[n,p,q,ρ] at h
  rw [integral_test_set _ _ hθ hE, integral_test_set _ _ hQ hE] at h
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal h

theorem fixed_score_mse_eq (n p q : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (c : Bool) (θ : SphericalParameters p q) (t : ℝ) :
    (∫ d, (sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c d) θ
        - t)^2 ∂K[n,p,q,ρ] θ) = ∫ z, (sphericalOracleFreshScoreSquaredCorrelation n p q ρ
          (sphericalAnalysisSample c z.1) z.2 - t)^2 ∂J[n,p,q,ρ] := by
  let Q := fun z : SphericalSample n p q × SphericalParameters p q ↦
    sphericalOracleFreshScoreSquaredCorrelation n p q ρ (sphericalAnalysisSample c z.1) z.2
  have hQ : Measurable Q := measurable_analyzed_score n p q ρ c
  have hθ : Measurable (fun d ↦ Q (d,θ)) := hQ.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun u : ℝ ↦ (u-t)^2) := by fun_prop
  change (∫ d, (Q (d,θ)-t)^2 ∂K[n,p,q,ρ] θ) = ∫ z, (Q z-t)^2 ∂J[n,p,q,ρ]
  rw [← integral_map hθ.aemeasurable hm.aestronglyMeasurable,
    ← integral_map hQ.aemeasurable hm.aestronglyMeasurable]
  exact congrArg (fun μ : Measure ℝ ↦ ∫ u, (u-t)^2 ∂μ)
    (spherical_fixed_oracle_fresh_score_law n p q hn hρ hρ₁ c θ)

/-- Above threshold the same interior overlap pair gives the mean-square limit for
every deterministic sequence of true directions and both centering conventions. -/
theorem spherical_fixed_supercritical_oracle_fresh_score_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (ht : g*k < (ρ^2)^2) :
    ∃ X ∈ Ioo (0 : ℝ) 1, ∃ Y ∈ Ioo (0 : ℝ) 1, oracleOverlapEquations g k (ρ^2) X Y ∧
      ∀ (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool),
        Tendsto (fun n ↦ ∫ d, (sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
          (sphericalAnalysisSample c d) (θ n) - ρ^2*X*Y)^2 ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0) := by
  obtain ⟨X,hX,Y,hY,he,h⟩ := spherical_prior_supercritical_oracle_fresh_score_mean_square
    hFSW p q hρ hρ₁ hg hk hp hq ht
  refine ⟨X,hX,Y,hY,he,fun θ c ↦ (h c).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (fixed_score_mse_eq n (p n) (q n) hn hρ.le hρ₁ c (θ n) _).symm

/-- Strictly below threshold the oracle fresh-score squared correlation converges in
mean square to zero for every deterministic orientation sequence and either centering. -/
theorem spherical_fixed_subcritical_oracle_fresh_score_mean_square
    (hFSW : FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ) {ρ g k : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (ht : (ρ^2)^2 < g*k)
    (θ : ∀ n, SphericalParameters (p n) (q n)) (c : Bool) :
    Tendsto (fun n ↦ ∫ d, (sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
      (sphericalAnalysisSample c d) (θ n))^2 ∂K[n,p n,q n,ρ] (θ n)) atTop (𝓝 0) := by
  apply (spherical_prior_subcritical_oracle_fresh_score_mean_square hFSW p q
    hρ hρ₁ hg hk hp hq ht c).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simpa only [sub_zero] using (fixed_score_mse_eq n (p n) (q n) hn hρ hρ₁ c (θ n) 0).symm

end Papers.arxiv_2612_50207
