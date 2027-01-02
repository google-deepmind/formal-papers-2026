/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalBayesUtility
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Independent randomization in the spherical Bayes experiment -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

variable (n p q : ℕ) (ρ : ℝ)
local notation "D" => SphericalSample n p q
local notation "Θ" => SphericalParameters p q
local notation "J" => dataParameterLaw (sphericalDirectionPrior p q) (sphericalSamplingKernel n p q ρ)

variable {T : Type*} [MeasurableSpace T]

/-- Expected utility with an independent random seed. The product law makes the seed
independent of both the observed sample and the unknown directions. -/
noncomputable def sphericalRandomizedRuleUtility (c : Bool) (ν : Measure T) (a : T × D → Θ) : ℝ :=
  ∫ x : T × (D × Θ),
    ⟪(a (x.1, sphericalAnalysisSample c x.2.1)).1.val, x.2.2.1.val⟫^2 *
    ⟪(a (x.1, sphericalAnalysisSample c x.2.1)).2.val, x.2.2.2.val⟫^2 ∂ν.prod J

/-- Integrating over independent randomization cannot improve on the optimal value of
measurable deterministic rules with the same observation. -/
theorem sphericalRandomizedRuleUtility_bounds (c : Bool) (ν : Measure T) [IsProbabilityMeasure ν]
    (a : T × D → Θ) (ha : Measurable a) :
    0 ≤ sphericalRandomizedRuleUtility n p q ρ c ν a ∧
      sphericalRandomizedRuleUtility n p q ρ c ν a ≤ sphericalDecisionValue n p q ρ c := by
  let b := fun x : T × (D × Θ) ↦ a (x.1, sphericalAnalysisSample c x.2.1)
  have hb : Measurable b := ha.comp (measurable_fst.prodMk
    ((measurable_sphericalAnalysisSample n p q c).comp (measurable_fst.comp measurable_snd)))
  let f := fun x : T × (D × Θ) ↦ ⟪(b x).1.val,x.2.2.1.val⟫^2 * ⟪(b x).2.val,x.2.2.2.val⟫^2
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have sqBound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u,v⟫^2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (by
      simpa only [hu, hv, one_mul] using abs_real_inner_le_norm u v)
  have hi : Integrable f (ν.prod J) := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    refine .of_forall fun x ↦ ?_
    have hx := sqBound (mem_sphere_zero_iff_norm.mp (b x).1.property)
      (mem_sphere_zero_iff_norm.mp x.2.2.1.property)
    have hy := sqBound (mem_sphere_zero_iff_norm.mp (b x).2.property)
      (mem_sphere_zero_iff_norm.mp x.2.2.2.property)
    have hpos : 0 ≤ f x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hpos]
    simpa only [f, one_mul] using mul_le_mul hx hy (sq_nonneg _) zero_le_one
  refine ⟨integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), ?_⟩
  change (∫ x, f x ∂ν.prod J) ≤ _
  rw [integral_prod f hi]
  calc
    _ ≤ ∫ _ : T, sphericalDecisionValue n p q ρ c ∂ν := by
      apply integral_mono hi.integral_prod_left (integrable_const _)
      intro t
      exact sphericalRuleUtility_le_decisionValue n p q ρ c (fun d ↦ a (t,d))
        (ha.comp (measurable_const.prodMk measurable_id))
    _ = _ := by simp

/-- Vanishing optimal utility of the full experiment controls every sequence of randomized
rules. The seed distribution and the choice of centering may vary with sample size. -/
theorem spherical_randomized_utility_tendsto_zero_of_optimal {T : ℕ → Type*}
    [∀ n, MeasurableSpace (T n)] (p q : ℕ → ℕ) (ρ : ℝ) (c : ℕ → Bool)
    (ν : ∀ n, Measure (T n)) [∀ n, IsProbabilityMeasure (ν n)]
    (a : ∀ n, T n × SphericalSample n (p n) (q n) → SphericalParameters (p n) (q n))
    (ha : ∀ n, Measurable (a n))
    (hopt : Tendsto (fun n ↦ ∫ d, sphericalOptimalUtility n (p n) (q n) ρ d
      ∂sphericalDataLaw n (p n) (q n) ρ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ sphericalRandomizedRuleUtility n (p n) (q n) ρ (c n) (ν n) (a n))
      atTop (𝓝 0) := by
  have h n := sphericalRandomizedRuleUtility_bounds n (p n) (q n) ρ (c n) (ν n) (a n) (ha n)
  exact squeeze_zero (fun n ↦ (h n).1)
    (fun n ↦ (h n).2.trans (sphericalDecisionValue_bounds n (p n) (q n) ρ (c n)).2) hopt

end Papers.arxiv_2612_50207
