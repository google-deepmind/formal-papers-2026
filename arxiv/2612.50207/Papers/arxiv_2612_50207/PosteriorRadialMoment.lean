/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSecondMoment
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Posterior expectation of the radial term in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) (U : Ω → EuclideanSpace ℝ ι) (V : Ω → EuclideanSpace ℝ κ)
    (hx hy : Ω → ℝ)

/-- The entries of the conditional expectation of `(D_h w) wᵀ`, with the two blocks
of the posterior direction multiplied by `hx` and `hy`, respectively. -/
noncomputable def posteriorRadialMoment : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fun i j ↦ ∫ ω, Sum.elim (fun k ↦ hx ω * U ω k) (fun k ↦ hy ω * V ω k) i *
    Sum.elim (U ω).ofLp (V ω).ofLp j ∂μ

variable [DecidableEq ι] [DecidableEq κ]

private theorem outer_opNorm_le {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ) :
    ‖vecMulVec a b‖ ≤ ‖toLp 2 a‖ * ‖toLp 2 b‖ := by
  classical
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have he : vecMulVec a b *ᵥ z.ofLp = (b ⬝ᵥ z.ofLp) • a := by
    rw [vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  change ‖toLp 2 (vecMulVec a b *ᵥ z.ofLp)‖ ≤ _
  rw [he]
  change ‖(b ⬝ᵥ z.ofLp) • toLp 2 a‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  have hip : |b ⬝ᵥ z.ofLp| ≤ ‖z‖ * ‖toLp 2 b‖ := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      abs_real_inner_le_norm z (toLp 2 b)
  exact (mul_le_mul_of_nonneg_right hip (norm_nonneg _)).trans_eq (by ring)

private theorem outer_radial_sq (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x y : ℝ) :
    ‖vecMulVec (Sum.elim (fun k ↦ x * u k) (fun k ↦ y * v k))
      (Sum.elim u.ofLp v.ofLp)‖ ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  let a : ι ⊕ κ → ℝ := Sum.elim (fun k ↦ x * u k) (fun k ↦ y * v k)
  let b := Sum.elim u.ofLp v.ofLp
  have ha : ‖toLp 2 a‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    change (∑ i, (x * u i) ^ 2) + (∑ j, (y * v j) ^ 2) = _
    simp only [mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hu, hv, one_pow,
      mul_one]
  have hb : ‖toLp 2 b‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    change (∑ i, u i ^ 2) + (∑ j, v j ^ 2) = 2
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, hu, hv]
    norm_num
  calc
    _ ≤ (‖toLp 2 a‖ * ‖toLp 2 b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (outer_opNorm_le a b) 2
    _ = _ := by rw [mul_pow, ha, hb, mul_comm]

/-- The weighted posterior second moment in the exact identity has Euclidean operator norm
at most the square root of twice the posterior mean of the sum of squared radial derivatives. -/
theorem posteriorRadialMoment_norm_le [IsProbabilityMeasure μ]
    (hU : Measurable U) (hV : Measurable V)
    (hu : ∀ᵐ ω ∂μ, ‖U ω‖ = 1) (hv : ∀ᵐ ω ∂μ, ‖V ω‖ = 1)
    (hhx : Measurable hx) (hhy : Measurable hy)
    (h2 : Integrable (fun ω ↦ hx ω ^ 2 + hy ω ^ 2) μ) :
    ‖posteriorRadialMoment μ U V hx hy‖ ≤ Real.sqrt (2 * ∫ ω, hx ω ^ 2 + hy ω ^ 2 ∂μ) := by
  classical
  let A (ω : Ω) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    vecMulVec (Sum.elim (fun k ↦ hx ω * U ω k) (fun k ↦ hy ω * V ω k))
      (Sum.elim (U ω).ofLp (V ω).ofLp)
  have hA : Measurable A := by
    apply Measurable.of_eval_matrix
    rintro (i|i) (j|j)
    all_goals dsimp [A, vecMulVec]; fun_prop
  have hb : ∀ᵐ ω ∂μ, ‖A ω‖ ^ 2 ≤ 2 * (hx ω ^ 2 + hy ω ^ 2) := by
    filter_upwards [hu, hv] with ω h₁ h₂
    exact outer_radial_sq _ _ h₁ h₂ _ _
  have hL : MemLp (fun ω ↦ ‖A ω‖) 2 μ := by
    apply (memLp_two_iff_integrable_sq hA.norm.aestronglyMeasurable).2
    apply (h2.const_mul 2).mono' (hA.norm.pow_const 2).aestronglyMeasurable
    simpa only [Real.norm_eq_abs, abs_sq] using hb
  have hi : Integrable A μ :=
    (hL.integrable (by norm_num)).mono' hA.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)
  have he : posteriorRadialMoment μ U V hx hy = ∫ ω, A ω ∂μ := by
    ext i j
    exact ((entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integral_comp_comm hi)
  have hvar := variance_nonneg (fun ω ↦ ‖A ω‖) μ
  rw [variance_eq_sub hL] at hvar
  have hsq := integral_mono_ae hL.integrable_sq (h2.const_mul 2) hb
  rw [integral_const_mul] at hsq
  rw [he]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (∫ ω, ‖A ω‖ ∂μ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm A) 2
    _ ≤ ∫ ω, ‖A ω‖ ^ 2 ∂μ := sub_nonneg.mp hvar
    _ ≤ _ := hsq

end Papers.arxiv_2612_50207
