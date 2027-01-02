/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorOracleRegret
import Mathlib.Tactic

/-! # Measurability and boundedness of the conditional oracle regret -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp NormedSpace MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable (n p q : ℕ) (ρ : ℝ)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "E" => EuclideanSpace ℝ (Fin (p+1))
local notation "G" => EuclideanSpace ℝ (Fin (q+1))
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "Post" => Measure.condKernel (dataParameterLaw (sphericalDirectionPrior p q)
  (sphericalSamplingKernel n p q ρ))
local notation "Acts" => ({a : E // ‖a‖ = 1} × {b : G // ‖b‖ = 1})

/-- The leading ridge direction at the oracle penalties, with the fixed measurable
choice of direction also used at repeated roots. -/
noncomputable def sphericalOracleDirection (d : D) :=
  let S := empiricalGram (fun i ↦ (d i).ofLp)
  let dim : 2 ≤ Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by simp; omega
  selectedRidgeDirection (oracleRidgePenalty (((p+1 : ℕ) : ℝ) / n) ρ)
    (oracleRidgePenalty (((q+1 : ℕ) : ℝ) / n) ρ) ((0 : Fin 2).castLE dim) S

/-- Conditional utility lost by the leading oracle ridge fit relative to the best pair
of unit directions under the Gaussian posterior given the observations. -/
noncomputable def sphericalOracleRegret (d : D) : ℝ :=
  let v := sphericalOracleDirection n p q ρ d
  posteriorOptimalUtility (Post d) U V -
    posteriorUtility (Post d) U V (normalize (toLp 2 (v ∘ Sum.inl)))
      (normalize (toLp 2 (v ∘ Sum.inr)))

private theorem measurable_sphericalOracleDirection :
    Measurable (sphericalOracleDirection n p q ρ) := by
  have entry (k : Fin n) (i : Fin (p+1) ⊕ Fin (q+1)) :
      Measurable (fun d : D ↦ (d k).ofLp i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply k))
  have hS : Measurable (fun d : D ↦ empiricalGram (fun i ↦ (d i).ofLp)) := by
    apply Measurable.of_eval_matrix
    intro a b
    change Measurable (fun d : D ↦ (n : ℝ)⁻¹ * ∑ k, (d k).ofLp a * (d k).ofLp b)
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun k _ ↦ (entry k a).mul (entry k b))
  unfold sphericalOracleDirection
  exact (measurable_selectedRidgeDirection _ _ _).comp hS

private theorem posteriorUtility_nonneg (μ : Measure Θ) (a : E) (b : G) :
    0 ≤ posteriorUtility μ U V a b :=
  integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The product of squared alignments is at most one for any unit action. -/
theorem sphericalUtility_le_one (μ : Measure Θ) [IsProbabilityMeasure μ]
    (z : Acts) : posteriorUtility μ U V z.1.val z.2.val ≤ 1 := by
  have hb : ∀ᵐ θ ∂μ, ‖⟪z.1.val, U θ⟫ ^ 2 * ⟪z.2.val, V θ⟫ ^ 2‖ ≤ 1 := by
    refine .of_forall fun θ ↦ ?_
    have hx : |⟪z.1.val, U θ⟫| ≤ 1 := by
      simpa only [z.1.property, mem_sphere_zero_iff_norm.mp θ.1.property, one_mul] using
        abs_real_inner_le_norm z.1.val (U θ)
    have hy : |⟪z.2.val, V θ⟫| ≤ 1 := by
      simpa only [z.2.property, mem_sphere_zero_iff_norm.mp θ.2.property, one_mul] using
        abs_real_inner_le_norm z.2.val (V θ)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact ((mul_le_mul ((sq_le_one_iff_abs_le_one _).mpr hx)
      ((sq_le_one_iff_abs_le_one _).mpr hy) (sq_nonneg _) zero_le_one)).trans_eq (one_mul 1)
  exact (le_abs_self _).trans (by
    simpa only [posteriorUtility, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const hb)

/-- Both view dimensions are positive, so the action space contains a unit pair. -/
theorem sphericalActions_nonempty : Nonempty Acts :=
  ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩

private theorem sphericalOptimal_regret_mem_Icc (μ : Measure Θ) [IsProbabilityMeasure μ]
    (x : E) (y : G) :
    posteriorOptimalUtility μ U V - posteriorUtility μ U V (normalize x) (normalize y) ∈
      Set.Icc 0 1 := by
  let := sphericalActions_nonempty p q
  let a : Acts := Classical.arbitrary Acts
  have hopt (z : Acts) := posteriorUtility_le_optimal μ U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    z.1.val z.2.val z.1.property z.2.property
  have h₀ := (posteriorUtility_nonneg p q μ a.1.val a.2.val).trans (hopt a)
  have h₁ : posteriorOptimalUtility μ U V ≤ 1 :=
    ciSup_le (sphericalUtility_le_one p q μ)
  refine ⟨sub_nonneg.mpr ?_, sub_le_iff_le_add.mpr (h₁.trans (le_add_of_nonneg_right
    (posteriorUtility_nonneg p q μ _ _)))⟩
  by_cases hx : x = 0
  · simpa [hx, posteriorUtility] using h₀
  by_cases hy : y = 0
  · simpa [hy, posteriorUtility] using h₀
  exact hopt (⟨normalize x, norm_normalize hx⟩, ⟨normalize y, norm_normalize hy⟩)

/-- The conditional regret lies between zero and one for every sample, including samples
for which a selected coefficient block vanishes. -/
theorem sphericalOracleRegret_mem_Icc (d : D) :
    sphericalOracleRegret n p q ρ d ∈ Set.Icc 0 1 :=
  sphericalOptimal_regret_mem_Icc p q _ _ _

private theorem measurable_kernelUtility (a : D → E) (b : D → G)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun d ↦ posteriorUtility (Post d) U V (a d) (b d)) := by
  let f (d : D) (θ : Θ) : ℝ := ⟪a d, U θ⟫ ^ 2 * ⟪b d, V θ⟫ ^ 2
  have hf : Measurable (Function.uncurry f) := by
    dsimp [Function.uncurry, f]
    fun_prop
  exact (hf.stronglyMeasurable.integral_kernel_prod_right (κ := Post)).measurable

private theorem continuous_sphericalUtility (μ : Measure Θ) [IsProbabilityMeasure μ] :
    Continuous (fun z : Acts ↦ posteriorUtility μ U V z.1.val z.2.val) := by
  apply Metric.continuous_iff.mpr
  intro z ε hε
  refine ⟨ε / 5, by positivity, fun w hw ↦ ?_⟩
  have h := posteriorUtility_abs_sub_le μ U V
    (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
    (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
    w.1.val z.1.val w.2.val z.2.val w.1.property z.1.property w.2.property z.2.property
  have hx : ‖w.1.val - z.1.val‖ ≤ dist w z := by
    change dist w.1 z.1 ≤ max (dist w.1 z.1) (dist w.2 z.2)
    exact le_max_left _ _
  have hy : ‖w.2.val - z.2.val‖ ≤ dist w z := by
    change dist w.2 z.2 ≤ max (dist w.1 z.1) (dist w.2 z.2)
    exact le_max_right _ _
  rw [Real.dist_eq]
  linarith only [h, hx, hy, hw, hε]

/-- The supremum over pairs of unit directions is measurable in the observed sample. -/
theorem measurable_sphericalOptimalUtility :
    Measurable (fun d ↦ posteriorOptimalUtility (Post d) U V) := by
  let := sphericalActions_nonempty p q
  let seq := TopologicalSpace.denseSeq Acts
  let F (d : D) (z : Acts) := posteriorUtility (Post d) U V z.1.val z.2.val
  have bdd (d : D) (f : ℕ → Acts) : BddAbove (Set.range (fun i ↦ F d (f i))) :=
    ⟨1, by rintro _ ⟨i,rfl⟩; exact sphericalUtility_le_one p q _ _⟩
  have heq (d : D) : posteriorOptimalUtility (Post d) U V = ⨆ i, F d (seq i) := by
    apply le_antisymm
    · apply ciSup_le
      intro z
      exact (TopologicalSpace.denseRange_denseSeq Acts).induction_on z
        (isClosed_le (continuous_sphericalUtility p q _) continuous_const)
        (le_ciSup (bdd d seq))
    · apply ciSup_le
      intro i
      exact posteriorUtility_le_optimal _ U V
        (measurable_subtypeVal.comp measurable_fst) (measurable_subtypeVal.comp measurable_snd)
        (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.1.property)
        (.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mp θ.2.property)
        _ _ (seq i).1.property (seq i).2.property
  simp_rw [heq]
  exact Measurable.iSup (fun i ↦ measurable_kernelUtility n p q ρ _ _ measurable_const measurable_const)

/-- Conditional oracle regret is a measurable function of the observations. -/
theorem measurable_sphericalOracleRegret : Measurable (sphericalOracleRegret n p q ρ) := by
  have hv := measurable_sphericalOracleDirection n p q ρ
  have block {j : ℕ} (f : Fin j → Fin (p+1) ⊕ Fin (q+1)) :
      Measurable (fun d : D ↦ normalize (toLp 2 (sphericalOracleDirection n p q ρ d ∘ f))) := by
    have h : Measurable (fun d : D ↦ toLp 2 (sphericalOracleDirection n p q ρ d ∘ f)) :=
      (MeasurableEquiv.toLp 2 (Fin j → ℝ)).measurable.comp
        (.of_eval fun i ↦ (measurable_pi_apply (f i)).comp hv)
    exact h.norm.inv.smul h
  exact (measurable_sphericalOptimalUtility n p q ρ).sub
    (measurable_kernelUtility n p q ρ _ _ (block Sum.inl) (block Sum.inr))

end Papers.arxiv_2612_50207
