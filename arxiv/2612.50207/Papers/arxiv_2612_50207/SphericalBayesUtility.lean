/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SubcriticalPosteriorUtility
public import Papers.arxiv_2612_50207.SphericalAnalysisSample
import Mathlib.Tactic

/-! # Expected utility of rules using the raw or centered sample -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable (n p q : ℕ) (ρ : ℝ)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "J" => dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))

/-- Prior expected product of squared alignments of a rule observing the indicated rows. -/
noncomputable def sphericalRuleUtility (c : Bool) (a : D → Θ) : ℝ :=
  ∫ z, ⟪(a (sphericalAnalysisSample c z.1)).1.val, U z.2⟫ ^ 2 *
    ⟪(a (sphericalAnalysisSample c z.1)).2.val, V z.2⟫ ^ 2 ∂J

/-- Best prior expected utility over all measurable unit-direction rules with this observation. -/
noncomputable def sphericalDecisionValue (c : Bool) : ℝ :=
  ⨆ a : {a : D → Θ // Measurable a}, sphericalRuleUtility n p q ρ c a.val

/-- Disintegration bounds a rule's prior expected utility by the mean full-data posterior optimum. -/
theorem sphericalRuleUtility_le_posterior_value (c : Bool) (a : D → Θ) (ha : Measurable a) :
    sphericalRuleUtility n p q ρ c a ≤
      ∫ d, sphericalOptimalUtility n p q ρ d ∂sphericalDataLaw n p q ρ := by
  let b := fun d : D ↦ a (sphericalAnalysisSample c d)
  have hb : Measurable b := ha.comp (measurable_sphericalAnalysisSample n p q c)
  let f := fun z : D × Θ ↦ ⟪(b z.1).1.val, U z.2⟫ ^ 2 * ⟪(b z.1).2.val, V z.2⟫ ^ 2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u,v⟫ ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (by simpa only [hu,hv,one_mul] using abs_real_inner_le_norm u v)
  have hi : Integrable f J := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    refine .of_forall fun z ↦ ?_
    have hx := proj (mem_sphere_zero_iff_norm.mp (b z.1).1.property)
      (mem_sphere_zero_iff_norm.mp z.2.1.property)
    have hy := proj (mem_sphere_zero_iff_norm.mp (b z.1).2.property)
      (mem_sphere_zero_iff_norm.mp z.2.2.property)
    have hpos : 0 ≤ f z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hpos]
    simpa only [f, one_mul] using mul_le_mul hx hy (sq_nonneg _) zero_le_one
  have hv : Integrable (sphericalOptimalUtility n p q ρ) (sphericalDataLaw n p q ρ) := by
    apply (integrable_const (1 : ℝ)).mono'
      (measurable_sphericalOptimalUtility n p q ρ).aestronglyMeasurable
    exact .of_forall fun d ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sphericalOptimalUtility_mem_Icc n p q ρ d).1]
        using (sphericalOptimalUtility_mem_Icc n p q ρ d).2
  change (∫ z, f z ∂J) ≤ _
  rw [← Measure.integral_condKernel hi]
  apply integral_mono_ae hi.integral_condKernel hv
  exact .of_forall fun d ↦ posteriorUtility_le_optimal ((J).condKernel d) U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    _ _ (mem_sphere_zero_iff_norm.mp (b d).1.property) (mem_sphere_zero_iff_norm.mp (b d).2.property)

/-- Observing a function of the rows can only lower the best attainable expected utility.
Here that function is either the identity or subtraction of the sample mean. -/
theorem sphericalDecisionValue_bounds (c : Bool) :
    0 ≤ sphericalDecisionValue n p q ρ c ∧ sphericalDecisionValue n p q ρ c ≤
      ∫ d, sphericalOptimalUtility n p q ρ d ∂sphericalDataLaw n p q ρ := by
  classical
  let A := {a : D → Θ // Measurable a}
  let a₀ : A := ⟨fun _ ↦ Classical.arbitrary Θ, measurable_const⟩
  let : Nonempty A := ⟨a₀⟩
  have hub (a : A) := sphericalRuleUtility_le_posterior_value n p q ρ c a.val a.property
  have hb : BddAbove (Set.range (fun a : A ↦ sphericalRuleUtility n p q ρ c a.val)) :=
    ⟨_, by rintro _ ⟨a,rfl⟩; exact hub a⟩
  exact ⟨(integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (le_ciSup hb a₀), ciSup_le hub⟩

/-- Every measurable rule is dominated by the supremum for the same observation. -/
theorem sphericalRuleUtility_le_decisionValue (c : Bool) (a : D → Θ) (ha : Measurable a) :
    sphericalRuleUtility n p q ρ c a ≤ sphericalDecisionValue n p q ρ c := by
  refine le_ciSup (f := fun a : {a : D → Θ // Measurable a} ↦ sphericalRuleUtility n p q ρ c a.val)
    ⟨∫ d, sphericalOptimalUtility n p q ρ d ∂sphericalDataLaw n p q ρ, ?_⟩ ⟨a,ha⟩
  rintro _ ⟨u,rfl⟩
  exact sphericalRuleUtility_le_posterior_value n p q ρ c u.val u.property

end Papers.arxiv_2612_50207
