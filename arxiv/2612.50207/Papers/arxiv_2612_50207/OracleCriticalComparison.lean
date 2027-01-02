/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleDecisionBounds
public import Papers.arxiv_2612_50207.SphericalBayesUtility
import Mathlib.Tactic

/-! # Comparison of decision values by simulating the weaker observations -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory Set

variable (n p q : ℕ)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "K[" r "]" => sphericalSamplingKernel n p q r

/-- A common simulation valid at every orientation transfers every deterministic
weak-signal rule to a randomized full-data rule at the stronger signal. Thus
the strong full-data value also dominates the weak centered-data value. -/
theorem spherical_decision_value_le_of_simulation (r s : ℝ) (c : Bool)
    (ν : Measure D) [IsProbabilityMeasure ν] (T : D × D → D) (hT : Measurable T)
    (hkernel : ∀ θ : Θ, MeasurePreserving T (ν.prod (K[s] θ)) (K[r] θ)) :
    sphericalDecisionValue n p q r c ≤ sphericalDecisionValue n p q s false := by
  let : Nonempty {a : D → Θ // Measurable a} :=
    ⟨⟨fun _ ↦ Classical.arbitrary Θ, measurable_const⟩⟩
  change (⨆ a : {a : D → Θ // Measurable a}, sphericalRuleUtility n p q r c a.val) ≤ _
  apply ciSup_le
  intro a
  let A := fun d : D ↦ a.val (sphericalAnalysisSample c d)
  have hA : Measurable A := a.property.comp (measurable_sphericalAnalysisSample n p q c)
  let R : SphericalRandomizedRule n p q :=
    { Seed := D, seedLaw := ν, action := A ∘ T, measurable_action := hA.comp hT }
  let R₀ := SphericalRandomizedRule.ofDeterministic a.val a.property
  have fixed (θ : Θ) : sphericalFixedRandomizedUtility n p q s false R θ =
      sphericalFixedRuleUtility n p q r c a.val θ := by
    let f := fun d ↦ sphericalAlignmentUtility (A d) θ
    have hf : Measurable f := measurable_alignment hA measurable_const
    have hi : Integrable (f ∘ T) (ν.prod (K[s] θ)) := by
      apply Integrable.of_bound (hf.comp hT).aestronglyMeasurable 1
      refine .of_forall fun z ↦ ?_
      exact (Real.norm_of_nonneg (alignment_bounds (A (T z)) θ).1).trans_le
        (alignment_bounds _ _).2
    unfold sphericalFixedRandomizedUtility
    simp only [sphericalAnalysisSample_false]
    change (∫ d, ∫ z, (f ∘ T) (z,d) ∂ν ∂K[s] θ) = ∫ d, f d ∂K[r] θ
    calc
      _ = ∫ w, (f ∘ T) w ∂ν.prod (K[s] θ) := (integral_prod_symm _ hi).symm
      _ = _ := by
        rw [← (hkernel θ).map_eq]
        exact (integral_map hT.aemeasurable hf.aestronglyMeasurable).symm
  calc
    _ = sphericalRandomizedRuleUtility n p q r c R₀.seedLaw R₀.action :=
      (pure_bayes n p q r c a.val a.property).symm
    _ = sphericalRandomizedRuleUtility n p q s false R.seedLaw R.action := by
      rw [sphericalRandomizedRuleUtility_eq_average, sphericalRandomizedRuleUtility_eq_average]
      exact integral_congr_ae (.of_forall fun θ ↦
        (pure_fixed n p q r c a.val a.property θ).trans (fixed θ).symm)
    _ ≤ _ := (sphericalRandomizedRuleUtility_bounds n p q s false _ _ R.measurable_action).2

end Papers.arxiv_2612_50207
