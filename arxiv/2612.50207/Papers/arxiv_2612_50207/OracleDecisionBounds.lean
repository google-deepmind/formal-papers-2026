/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RandomizedSphericalUtility
public import Papers.arxiv_2612_50207.SphericalBayesUtility
import Mathlib.Tactic

/-! # Bayes utility and minimax loss with independent randomization -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

/-- The utility of a pair of unit directions at a given population orientation. -/
noncomputable def sphericalAlignmentUtility {p q : ℕ}
    (a θ : SphericalParameters p q) : ℝ :=
  ⟪a.1.val, θ.1.val⟫ ^ 2 * ⟪a.2.val, θ.2.val⟫ ^ 2

theorem measurable_alignment {T : Type*} [MeasurableSpace T] {p q : ℕ}
    {b θ : T → SphericalParameters p q} (hb : Measurable b) (hθ : Measurable θ) :
    Measurable (fun t ↦ sphericalAlignmentUtility (b t) (θ t)) := by
  unfold sphericalAlignmentUtility
  fun_prop

theorem alignment_bounds {p q : ℕ} (a θ : SphericalParameters p q) :
    sphericalAlignmentUtility a θ ∈ Icc (0 : ℝ) 1 := by
  have bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u,v⟫^2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (by
      simpa only [hu,hv,one_mul] using abs_real_inner_le_norm u v)
  have hx := bound (mem_sphere_zero_iff_norm.mp a.1.property)
    (mem_sphere_zero_iff_norm.mp θ.1.property)
  have hy := bound (mem_sphere_zero_iff_norm.mp a.2.property)
    (mem_sphere_zero_iff_norm.mp θ.2.property)
  exact ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),
    (mul_le_mul hx hy (sq_nonneg _) zero_le_one).trans_eq (one_mul _)⟩

/-- A randomized rule consists of a seed probability space and a measurable function of
the seed and the observations. The product sampling law supplies independence. -/
structure SphericalRandomizedRule (n p q : ℕ) where
  /-- Auxiliary random seed space. -/
  Seed : Type
  /-- Measurable structure of the seed space. -/
  [seedMeasurableSpace : MeasurableSpace Seed]
  /-- Seed distribution. -/
  seedLaw : Measure Seed
  /-- The seed distribution is a probability measure. -/
  [seedProbability : IsProbabilityMeasure seedLaw]
  /-- Pair of directions selected from the seed and the data. -/
  action : Seed × SphericalSample n p q → SphericalParameters p q
  measurable_action : Measurable action

attribute [instance] SphericalRandomizedRule.seedMeasurableSpace
  SphericalRandomizedRule.seedProbability

/-- A deterministic rule ignores a seed drawn from a one-point probability space. -/
noncomputable def SphericalRandomizedRule.ofDeterministic {n p q : ℕ}
    (a : SphericalSample n p q → SphericalParameters p q) (ha : Measurable a) :
    SphericalRandomizedRule n p q where
  Seed := Unit
  seedLaw := Measure.dirac ()
  action z := a z.2
  measurable_action := ha.comp measurable_snd

variable (n p q : ℕ) (ρ : ℝ) (c : Bool)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "J" => dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)
local notation "K" => sphericalSamplingKernel n p q ρ
local notation "π₀" => sphericalDirectionPrior p q
local notation "Rule" => SphericalRandomizedRule n p q

instance : Nonempty Rule :=
  ⟨SphericalRandomizedRule.ofDeterministic (fun _ ↦ Classical.arbitrary Θ) measurable_const⟩

/-- Expected utility of a deterministic rule at a fixed orientation. -/
noncomputable def sphericalFixedRuleUtility (a : D → Θ) (θ : Θ) : ℝ :=
  ∫ d, sphericalAlignmentUtility (a (sphericalAnalysisSample c d)) θ ∂K θ

/-- At a given orientation, average over both the observations and the independent seed. -/
noncomputable def sphericalFixedRandomizedUtility (R : Rule) (θ : Θ) : ℝ :=
  ∫ d, ∫ t, sphericalAlignmentUtility (R.action (t,sphericalAnalysisSample c d)) θ
    ∂R.seedLaw ∂K θ

/-- Largest prior expected utility of any randomized rule. -/
noncomputable def sphericalRandomizedBayesValue : ℝ :=
  ⨆ R : Rule, sphericalRandomizedRuleUtility n p q ρ c R.seedLaw R.action

/-- Supremum of expected loss over the two population directions. -/
noncomputable def sphericalWorstLoss (R : Rule) : ℝ :=
  ⨆ θ : Θ, 1 - sphericalFixedRandomizedUtility n p q ρ c R θ

/-- Infimum of worst expected losses over all randomized rules. -/
noncomputable def sphericalMinimaxValue : ℝ :=
  ⨅ R : Rule, sphericalWorstLoss n p q ρ c R

theorem integral_unit_bounds {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (f : T → ℝ) (h : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    (∫ t, f t ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun t ↦ (h t).1), ?_⟩
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
    (.of_forall fun t ↦ (Real.norm_of_nonneg (h t).1).trans_le (h t).2)
  simpa only [Real.norm_of_nonneg (integral_nonneg fun t ↦ (h t).1), probReal_univ,
    one_mul] using hb

theorem randomized_fixed_bounds (R : Rule) (θ : Θ) :
    sphericalFixedRandomizedUtility n p q ρ c R θ ∈ Icc (0:ℝ) 1 :=
  integral_unit_bounds _ _ (fun _ ↦ integral_unit_bounds _ _ (fun _ ↦ alignment_bounds _ _))

/-- Integrating the loss itself over the seed and sample gives one minus the
fixed-orientation expected utility used in the minimax definition. -/
theorem sphericalFixedRandomizedLoss_eq (R : Rule) (θ : Θ) :
    (∫ d, ∫ t, 1 - sphericalAlignmentUtility (R.action (t,sphericalAnalysisSample c d)) θ
      ∂R.seedLaw ∂K θ) = 1 - sphericalFixedRandomizedUtility n p q ρ c R θ := by
  let f := fun x : R.Seed × D ↦ sphericalAlignmentUtility
    (R.action (x.1,sphericalAnalysisSample c x.2)) θ
  have hf : Measurable f := measurable_alignment (R.measurable_action.comp
    (measurable_fst.prodMk ((measurable_sphericalAnalysisSample n p q c).comp measurable_snd)))
    measurable_const
  have hb (x : R.Seed × D) : f x ∈ Icc (0:ℝ) 1 := alignment_bounds _ _
  have hi (d : D) : Integrable (fun t ↦ f (t,d)) R.seedLaw :=
    Integrable.of_bound (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (.of_forall fun t ↦ (Real.norm_of_nonneg (hb (t,d)).1).trans_le (hb (t,d)).2)
  let G := fun d ↦ ∫ t, f (t,d) ∂R.seedLaw
  have hG (d : D) : G d ∈ Icc (0:ℝ) 1 := integral_unit_bounds _ _ (fun t ↦ hb (t,d))
  have hGi : Integrable G (K θ) := Integrable.of_bound
    hf.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable 1
    (.of_forall fun d ↦ (Real.norm_of_nonneg (hG d).1).trans_le (hG d).2)
  calc
    _ = ∫ d, 1 - G d ∂K θ := by
      apply integral_congr_ae
      exact .of_forall fun d ↦ by
        change (∫ t, 1 - f (t,d) ∂R.seedLaw) = 1 - ∫ t, f (t,d) ∂R.seedLaw
        rw [integral_sub (integrable_const _) (hi d)]
        simp
    _ = _ := by
      rw [integral_sub (integrable_const _) hGi]
      simp [G,sphericalFixedRandomizedUtility,f]

theorem pure_fixed (a : D → Θ) (ha : Measurable a) (θ : Θ) :
    sphericalFixedRandomizedUtility n p q ρ c (SphericalRandomizedRule.ofDeterministic a ha) θ =
    sphericalFixedRuleUtility n p q ρ c a θ := by
  unfold sphericalFixedRandomizedUtility sphericalFixedRuleUtility
  apply integral_congr_ae
  exact .of_forall fun d ↦ by
    change (∫ _ : Unit, sphericalAlignmentUtility (a (sphericalAnalysisSample c d)) θ
      ∂Measure.dirac ()) = _
    simp

theorem pure_bayes (a : D → Θ) (ha : Measurable a) :
    let R := SphericalRandomizedRule.ofDeterministic a ha
    sphericalRandomizedRuleUtility n p q ρ c R.seedLaw R.action = sphericalRuleUtility n p q ρ c a := by
  let f (z : D × Θ) := sphericalAlignmentUtility (a (sphericalAnalysisSample c z.1)) z.2
  have hb : Measurable (fun z : D × Θ ↦ a (sphericalAnalysisSample c z.1)) :=
    ha.comp ((measurable_sphericalAnalysisSample n p q c).comp measurable_fst)
  have hf : Measurable f := measurable_alignment hb measurable_snd
  change (∫ z : Unit × (D × Θ), f z.2 ∂(Measure.dirac ()).prod J) = ∫ z, f z ∂J
  exact (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [measurePreserving_snd (μ := Measure.dirac ()) (ν := J) |>.map_eq])

/-- Adding independent randomization preserves the Bayes supremum at every sample size. -/
theorem sphericalRandomizedBayesValue_eq_decisionValue :
    sphericalRandomizedBayesValue n p q ρ c = sphericalDecisionValue n p q ρ c := by
  let v := fun R : Rule ↦ sphericalRandomizedRuleUtility n p q ρ c R.seedLaw R.action
  have h (R : Rule) : v R ≤ sphericalDecisionValue n p q ρ c :=
    (sphericalRandomizedRuleUtility_bounds _ _ _ _ _ _ _ R.measurable_action).2
  have hb : BddAbove (range v) := ⟨_,by rintro _ ⟨R,rfl⟩; exact h R⟩
  refine le_antisymm (ciSup_le h) ?_
  let : Nonempty {a : D → Θ // Measurable a} :=
    ⟨⟨fun _ ↦ Classical.arbitrary Θ,measurable_const⟩⟩
  unfold sphericalDecisionValue
  apply ciSup_le
  intro a
  exact (pure_bayes n p q ρ c a.val a.property).symm.le.trans
    (le_ciSup hb (SphericalRandomizedRule.ofDeterministic a.val a.property))

/-- The average of the fixed-orientation utilities is the product-law utility of the rule. -/
theorem sphericalRandomizedRuleUtility_eq_average (R : Rule) :
    sphericalRandomizedRuleUtility n p q ρ c R.seedLaw R.action =
    ∫ θ, sphericalFixedRandomizedUtility n p q ρ c R θ ∂π₀ := by
  let f := fun x : R.Seed × (D × Θ) ↦
    sphericalAlignmentUtility (R.action (x.1,sphericalAnalysisSample c x.2.1)) x.2.2
  have hb : Measurable (fun x : R.Seed × (D × Θ) ↦
      R.action (x.1,sphericalAnalysisSample c x.2.1)) :=
    R.measurable_action.comp (measurable_fst.prodMk
      ((measurable_sphericalAnalysisSample n p q c).comp (measurable_fst.comp measurable_snd)))
  have hf : Measurable f := measurable_alignment hb (measurable_snd.comp measurable_snd)
  have bounds (x : R.Seed × (D × Θ)) : f x ∈ Icc (0:ℝ) 1 := alignment_bounds _ _
  have hi : Integrable f (R.seedLaw.prod J) := Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x ↦ (Real.norm_of_nonneg (bounds x).1).trans_le (bounds x).2)
  let F := fun z : D × Θ ↦ ∫ t, f (t,z) ∂R.seedLaw
  have hF : Measurable F := hf.stronglyMeasurable.integral_prod_left'.measurable
  have hI : Integrable (F ∘ Prod.swap) (π₀ ⊗ₘ K) := by
    apply Integrable.of_bound (hF.comp measurable_swap).aestronglyMeasurable 1
    refine .of_forall fun z ↦ ?_
    have h := integral_unit_bounds R.seedLaw (fun t ↦ f (t,z.swap)) (fun _ ↦ alignment_bounds _ _)
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  calc
    _ = ∫ z, F z ∂J := integral_prod_symm _ hi
    _ = ∫ z, (F ∘ Prod.swap) z ∂(π₀ ⊗ₘ K) :=
      integral_map measurable_swap.aemeasurable hF.aestronglyMeasurable
    _ = _ := Measure.integral_compProd hI

theorem worst_lower (R : Rule) :
    1 - sphericalDecisionValue n p q ρ c ≤ sphericalWorstLoss n p q ρ c R := by
  let u := sphericalFixedRandomizedUtility n p q ρ c R
  let w := sphericalWorstLoss n p q ρ c R
  have hb : BddAbove (range (fun θ : Θ ↦ 1-u θ)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨θ,rfl⟩
    linarith [(randomized_fixed_bounds n p q ρ c R θ).1]
  have h (θ : Θ) : 1 - u θ ≤ w := le_ciSup hb θ
  have hmean := sphericalRandomizedRuleUtility_eq_average n p q ρ c R
  have hav := (sphericalRandomizedRuleUtility_bounds n p q ρ c R.seedLaw R.action R.measurable_action).2
  rw [hmean] at hav
  have hbase : 1-w ≤ ∫ θ, u θ ∂π₀ := by
    have hmeas : Measurable u := by
      let f := fun x : R.Seed × (Θ × D) ↦
        sphericalAlignmentUtility (R.action (x.1,sphericalAnalysisSample c x.2.2)) x.2.1
      have hb' : Measurable (fun x : R.Seed × (Θ × D) ↦
          R.action (x.1,sphericalAnalysisSample c x.2.2)) :=
        R.measurable_action.comp (measurable_fst.prodMk
          ((measurable_sphericalAnalysisSample n p q c).comp (measurable_snd.comp measurable_snd)))
      have hf : Measurable f := measurable_alignment hb' (measurable_fst.comp measurable_snd)
      exact ((hf.stronglyMeasurable.integral_prod_left').integral_kernel_prod_right'
        (κ := K)).measurable
    have hi : Integrable u π₀ := Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun θ ↦
      (Real.norm_of_nonneg (randomized_fixed_bounds n p q ρ c R θ).1).trans_le
        (randomized_fixed_bounds n p q ρ c R θ).2)
    simpa using integral_mono (μ := π₀) (f := fun _ ↦ 1-w) (integrable_const _) hi
      (fun θ ↦ by linarith [h θ])
  change (∫ θ, u θ ∂π₀) ≤ _ at hav
  change _ ≤ w
  linarith

/-- A deterministic rule with constant fixed-orientation utility has the same Bayes
utility and its worst expected loss is one minus that utility. -/
theorem sphericalRuleUtility_worstLoss_of_fixed (a : D → Θ) (ha : Measurable a) {u : ℝ}
    (hu : ∀ θ, sphericalFixedRuleUtility n p q ρ c a θ = u) :
    sphericalRuleUtility n p q ρ c a = u ∧
    sphericalWorstLoss n p q ρ c (SphericalRandomizedRule.ofDeterministic a ha) = 1-u := by
  let R := SphericalRandomizedRule.ofDeterministic a ha
  have h θ : sphericalFixedRandomizedUtility n p q ρ c R θ = u :=
    (pure_fixed n p q ρ c a ha θ).trans (hu θ)
  constructor
  · rw [← pure_bayes n p q ρ c a ha, sphericalRandomizedRuleUtility_eq_average]
    change (∫ θ, sphericalFixedRandomizedUtility n p q ρ c R θ ∂π₀) = u
    simp_rw [h]
    simp
  · unfold sphericalWorstLoss
    change (⨆ θ, 1 - sphericalFixedRandomizedUtility n p q ρ c R θ) = 1-u
    simp_rw [h]
    exact ciSup_const

/-- A constant-risk rule bounds the minimax value from above; the prior bounds it
from below, with both comparisons allowing arbitrary randomized competitors. -/
theorem sphericalMinimaxValue_sandwich (a : D → Θ) (ha : Measurable a) {u : ℝ}
    (hu : ∀ θ, sphericalFixedRuleUtility n p q ρ c a θ = u) :
    1 - sphericalDecisionValue n p q ρ c ≤ sphericalMinimaxValue n p q ρ c ∧
    sphericalMinimaxValue n p q ρ c ≤ 1 - u := by
  have hb : BddBelow (range (sphericalWorstLoss n p q ρ c)) :=
    ⟨_,by rintro _ ⟨R,rfl⟩; exact worst_lower n p q ρ c R⟩
  exact ⟨le_ciInf (worst_lower n p q ρ c), (ciInf_le hb
    (SphericalRandomizedRule.ofDeterministic a ha)).trans_eq
    (sphericalRuleUtility_worstLoss_of_fixed n p q ρ c a ha hu).2⟩

end Papers.arxiv_2612_50207
