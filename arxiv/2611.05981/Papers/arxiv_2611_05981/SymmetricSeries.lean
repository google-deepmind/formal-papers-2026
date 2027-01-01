module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SoftFieldPosterior
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convolution exponential for arbitrary finite jump measures
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

variable {μ ν : Measure ℝ} {f : ℝ → ℝ}

/-- The sum of an ordered list of `n` jumps, with unnormalized weights. -/
@[expose] def power (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => μ ∗ power μ n

instance finite_power [IsFiniteMeasure μ] (n : ℕ) : IsFiniteMeasure (power μ n) := by
  induction n with
  | zero => rw [power]; infer_instance
  | succ n ih => rw [power]; infer_instance

/-- The factorial weighting of an ordered list of jumps. -/
@[expose] def coeff (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (n.factorial : ℝ≥0∞)⁻¹ • power μ n

instance finite_coeff [IsFiniteMeasure μ] (n : ℕ) : IsFiniteMeasure (coeff μ n) := by
  have hn : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  constructor
  rw [coeff, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hn))
    (measure_lt_top _ _)

/-- The unnormalized law of the sum of a Poisson cloud with intensity `μ`. -/
@[expose] def series (μ : Measure ℝ) := Measure.sum (coeff μ)

/-- The mass of a finite measure. -/
@[expose] def mass (μ : Measure ℝ) := ∫ _x, (1 : ℝ) ∂μ

theorem mass_nonneg (μ : Measure ℝ) : 0 ≤ mass μ := integral_nonneg fun _ ↦ zero_le_one

theorem finite {μ : Measure ℝ} (h : Integrable (fun _ ↦ (1 : ℝ)) μ) :
    IsFiniteMeasure μ := (integrable_const_iff.mp h).resolve_left one_ne_zero

theorem integral_coeff (μ : Measure ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂coeff μ n) = (∫ x, f x ∂power μ n) / n.factorial := by
  simp only [coeff, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul]

/-- A nonnegative multiplicative observable, such as either exponential moment. -/
structure Character (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  zero : f 0 = 1
  plus : ∀ x y, f (x + y) = f x * f y

theorem Character.one : Character (fun _ ↦ 1) :=
  ⟨measurable_const, fun _ ↦ zero_le_one, rfl, fun _ _ ↦ (one_mul _).symm⟩

theorem Character.pos : Character exp :=
  ⟨continuous_exp.measurable, fun _ ↦ (exp_pos _).le, exp_zero, exp_add⟩

theorem Character.neg : Character (fun x ↦ exp (-x)) :=
  ⟨(continuous_exp.comp continuous_neg).measurable, fun _ ↦ (exp_pos _).le,
    by simp, fun x y ↦ by rw [neg_add, exp_add]⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Character.conv (hf : Character f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable f (μ ∗ ν) ∧ (∫ x, f x ∂μ ∗ ν) = (∫ x, f x ∂μ) * ∫ x, f x ∂ν := by
  have hi : Integrable f (μ ∗ ν) := by
    rw [integrable_conv_iff hf.meas.aestronglyMeasurable]
    simp only [Real.norm_of_nonneg (hf.nonneg _)]
    simp only [hf.plus, integral_const_mul]
    exact ⟨Eventually.of_forall fun x ↦ hν.const_mul _, hμ.mul_const _⟩
  refine ⟨hi, ?_⟩
  rw [integral_conv hi]
  simp only [hf.plus, integral_const_mul, integral_mul_const]

theorem Character.powers (hf : Character f) (hμ : Integrable f μ) (n : ℕ) :
    Integrable f (power μ n) ∧ (∫ x, f x ∂power μ n) = (∫ x, f x ∂μ) ^ n := by
  induction n with
  | zero =>
    rw [power, integral_dirac, hf.zero, pow_zero]
    exact ⟨integrable_dirac (by simp), rfl⟩
  | succ n ih =>
    rw [power, pow_succ', ← ih.2]
    exact hf.conv hμ ih.1

theorem Character.exponential (hf : Character f) (hμ : Integrable f μ) :
    Integrable f (series μ) ∧ (∫ x, f x ∂series μ) = exp (∫ x, f x ∂μ) := by
  have he := NormedSpace.expSeries_div_hasSum_exp (∫ x, f x ∂μ)
  have hi : Integrable f (series μ) := by
    refine integrable_sum_measure (fun n ↦ ?_) ?_
    · have hn : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      exact (hf.powers hμ n).1.smul_measure (ENNReal.inv_ne_top.mpr hn)
    simp only [Real.norm_of_nonneg (hf.nonneg _), integral_coeff, (hf.powers hμ _).2]
    exact he.summable
  refine ⟨hi, ?_⟩
  rw [series, integral_sum_measure hi, Real.exp_eq_exp_ℝ, ← he.tsum_eq]
  simp only [integral_coeff, (hf.powers hμ _).2]

instance finite_series : IsFiniteMeasure (series μ) :=
  finite (Character.one.exponential (integrable_const _)).1

theorem mass_series (μ : Measure ℝ) [IsFiniteMeasure μ] : mass (series μ) = exp (mass μ) :=
  (Character.one.exponential (integrable_const _)).2

end

end

end Papers.arxiv_2611_05981.Symmetric
