/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleScoreIdentity
public import Papers.arxiv_2612_50207.GaussianSubcriticalBayesUtility
import Mathlib.Tactic

/-! # Mean-square convergence of the subcritical oracle score correlation -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

local notation "J[" n "," p "," q "," ρ "]" =>
  dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

/-- A measurable block can be completed on its zero set to a measurable unit direction.
Completion leaves every nonzero block's squared alignment unchanged. -/
private theorem exists_unit_completion {D : Type*} [MeasurableSpace D] {j : ℕ}
    (v : D → EuclideanSpace ℝ (Fin (j+1))) (hv : Measurable v) :
    ∃ a : D → Metric.sphere (0 : EuclideanSpace ℝ (Fin (j+1))) 1,
      Measurable a ∧ ∀ d u, ⟪normalize (v d),u⟫^2 ≤ ⟪(a d).val,u⟫^2 := by
  classical
  let e : EuclideanSpace ℝ (Fin (j+1)) := EuclideanSpace.single 0 1
  let b := fun d ↦ if v d = 0 then e else normalize (v d)
  have hb : Measurable b :=
    Measurable.ite (measurableSet_eq_fun hv measurable_const) measurable_const (hv.norm.inv.smul hv)
  have hu (d : D) : b d ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    by_cases h : v d = 0
    · simp [b,e,h]
    · simpa only [b,ite_eq_right h] using norm_normalize h
  refine ⟨fun d ↦ ⟨b d,hu d⟩,hb.subtype_mk,?_⟩
  intro d u
  by_cases h : v d = 0
  · simpa only [h,normalize_zero_eq_zero,inner_zero_left,zero_pow (by decide : 2 ≠ 0)] using
      sq_nonneg ⟪b d,u⟫
  · simp [b,h]

/-- For either centering convention and any signal of magnitude at most one, the second
moment of the fresh-score squared correlation is bounded by the optimal expected utility.
If a coefficient block vanishes, the original fitted squared correlation is zero. -/
theorem spherical_oracle_fresh_score_second_moment_le_decisionValue
    (n p q : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) (c : Bool) :
    (∫ z, (sphericalOracleFreshScoreSquaredCorrelation n p q ρ
        (sphericalAnalysisSample c z.1) z.2)^2 ∂J[n,p,q,ρ]) ≤ sphericalDecisionValue n p q ρ c := by
  let v := sphericalOracleDirection n p q ρ
  have hS : Continuous (fun d : SphericalSample n p q ↦ empiricalGram (fun i ↦ (d i).ofLp)) := by
    apply continuous_matrix
    intro a b
    change Continuous (fun d : SphericalSample n p q ↦ (n : ℝ)⁻¹ * ∑ k, d k a * d k b)
    fun_prop
  have hv : Measurable v := (measurable_selectedRidgeDirection _ _ _).comp hS.measurable
  have block {j : ℕ} (f : Fin j → Fin (p+1) ⊕ Fin (q+1)) :
      Measurable (fun d ↦ toLp 2 (v d ∘ f)) :=
    (MeasurableEquiv.toLp 2 (Fin j → ℝ)).measurable.comp
      (.of_eval fun i ↦ (measurable_pi_apply (f i)).comp hv)
  obtain ⟨a,ha,hx⟩ := exists_unit_completion _ (block Sum.inl)
  obtain ⟨b,hb,hy⟩ := exists_unit_completion _ (block Sum.inr)
  let rule := fun d ↦ (a d,b d)
  have hRule : Measurable rule := ha.prodMk hb
  let action := fun d ↦ rule (sphericalAnalysisSample c d)
  have hAct : Measurable action := hRule.comp (measurable_sphericalAnalysisSample n p q c)
  let F := fun z : SphericalSample n p q × SphericalParameters p q ↦
    ⟪(action z.1).1.val,z.2.1.val⟫^2 * ⟪(action z.1).2.val,z.2.2.val⟫^2
  have hm : Measurable F := by dsimp only [F]; fun_prop
  have sq_unit {j : ℕ} (u w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (j+1))) 1) :
      ⟪u.val,w.val⟫^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (by
    simpa only [mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp w.property,
      one_mul] using abs_real_inner_le_norm u.val w.val)
  have hi : Integrable F J[n,p,q,ρ] := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    refine .of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (show 0 ≤ F z from mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (mul_le_mul (sq_unit _ _) (sq_unit _ _) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine le_trans ?_ (sphericalRuleUtility_le_decisionValue n p q ρ c rule hRule)
  change _ ≤ ∫ z, F z ∂J[n,p,q,ρ]
  apply integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hi
  refine .of_forall fun ⟨d,θ⟩ ↦ ?_
  let z := sphericalAnalysisSample c d
  let O := sphericalOracleSquaredOverlaps n p q ρ z θ
  have hO := sphericalOracleSquaredOverlaps_mem_unit n p q ρ z θ
  have h₁ : ρ^2 * O.1 ≤ 1 := (mul_le_mul ((sq_le_one_iff_abs_le_one _).mpr hρ) hO.1.2
    hO.1.1 zero_le_one).trans_eq (one_mul _)
  have h₂ : ρ^2 * O.1 * O.2 ≤ 1 :=
    (mul_le_mul h₁ hO.2.2 hO.2.1 zero_le_one).trans_eq (one_mul _)
  have h₀ : 0 ≤ ρ^2 * O.1 * O.2 := mul_nonneg (mul_nonneg (sq_nonneg _) hO.1.1) hO.2.1
  change (sphericalOracleFreshScoreSquaredCorrelation n p q ρ z θ)^2 ≤ F (d,θ)
  rw [sphericalOracleFreshScoreSquaredCorrelation_eq]
  calc
    (ρ^2 * O.1 * O.2)^2 ≤ ρ^2 * O.1 * O.2 := by nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₂)]
    _ ≤ O.1 * O.2 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ((sq_le_one_iff_abs_le_one _).mpr hρ) hO.1.1).trans_eq
        (one_mul _)) hO.2.1
    _ ≤ F (d,θ) := mul_le_mul (hx z θ.1.val) (hy z θ.2.val) (sq_nonneg _) (sq_nonneg _)

/-- Under the spherical prior, the fresh-score squared correlation of the oracle fit tends
to zero in mean square strictly below the detection threshold, for both centerings. -/
theorem spherical_prior_subcritical_oracle_fresh_score_mean_square
    (hFSW : SphericalDesign.FanSunWangGOEPolynomialConvergence) (p q : ℕ → ℕ)
    {ρ g k : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 k)) (hsub : (ρ^2)^2 < g*k) (c : Bool) :
    Tendsto (fun n ↦ ∫ z, (sphericalOracleFreshScoreSquaredCorrelation n (p n) (q n) ρ
      (sphericalAnalysisSample c z.1) z.2)^2 ∂J[n,p n,q n,ρ]) atTop (𝓝 0) := by
  have h := (spherical_subcritical_optimal_expected_utility hFSW p q hρ hρ₁ hg hk hp hq hsub).2 c
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ spherical_oracle_fresh_score_second_moment_le_decisionValue n (p n) (q n)
      ((abs_of_nonneg hρ).trans_le hρ₁.le) c) h

end Papers.arxiv_2612_50207
