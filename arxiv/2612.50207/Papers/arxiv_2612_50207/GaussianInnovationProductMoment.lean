/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Second moment of the Gaussian innovation sum in Appendix A.1 -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory ProbabilityTheory

private theorem normal_product_moments :
    let γ := gaussianReal 0 1
    let f := fun z : ℝ × ℝ ↦ z.1 * z.2
    MemLp f 2 (γ.prod γ) ∧ (∫ z, f z ∂γ.prod γ) = 0 ∧ (∫ z, f z ^ 2 ∂γ.prod γ) = 1 := by
  intro γ f
  have hL := IsGaussian.memLp_two_id (μ := γ)
  have hsq : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
    simpa [γ, variance_id_gaussianReal, integral_id_gaussianReal] using (variance_eq_sub hL).symm
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) γ := hL.integrable_sq
  refine ⟨(memLp_two_iff_integrable_sq (by dsimp [f]; fun_prop)).2 ?_, ?_, ?_⟩
  · simpa only [f, mul_pow] using hint.mul_prod hint
  · simpa [f, γ, integral_id_gaussianReal] using
      (integral_prod_mul (μ := γ) (ν := γ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x))
  · calc
      _ = (∫ x : ℝ, x ^ 2 ∂γ) * (∫ x : ℝ, x ^ 2 ∂γ) := by
        simpa only [f, mul_pow] using
          (integral_prod_mul (μ := γ) (ν := γ) (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ x ^ 2))
      _ = 1 := by rw [hsq, one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (X Z : Fin n → Ω → ℝ)
    (hrow : iIndepFun (fun i ω ↦ (X i ω, Z i ω)) μ)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (X i ω, Z i ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) μ)

include hrow hlaw in
/-- The sum of independent standard normal products has second moment equal to the row count. -/
theorem gaussian_innovation_product_sum_sq :
    Integrable (fun ω ↦ (∑ i, X i ω * Z i ω) ^ 2) μ ∧
      (∫ ω, (∑ i, X i ω * Z i ω) ^ 2 ∂μ) = n := by
  let f := fun z : ℝ × ℝ ↦ z.1 * z.2
  let T := fun i ω ↦ X i ω * Z i ω
  have hm : Measurable f := by dsimp [f]; fun_prop
  obtain ⟨hL, hmean, hsecond⟩ := normal_product_moments
  have hT (i) : MemLp (T i) 2 μ := (hlaw i).memLp_comp hL
  have hT₁ (i) : (∫ ω, T i ω ∂μ) = 0 := ((hlaw i).integral_comp hm.aestronglyMeasurable).trans hmean
  have hT₂ (i) : (∫ ω, T i ω ^ 2 ∂μ) = 1 :=
    ((hlaw i).integral_comp (hm.pow_const 2).aestronglyMeasurable).trans hsecond
  have hvar (i) : Var[T i; μ] = 1 := by
    rw [variance_eq_sub (hT i)]
    simpa only [Pi.pow_apply, hT₁, zero_pow (by decide : 2 ≠ 0), sub_zero] using hT₂ i
  have hind : iIndepFun T μ := hrow.comp (fun _ ↦ f) (fun _ ↦ hm)
  have hsum : MemLp (∑ i, T i) 2 μ := memLp_finsetSum' _ fun i _ ↦ hT i
  have hz : (∫ ω, (∑ i, T i) ω ∂μ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ (hT i).integrable (by norm_num)]
    simp [hT₁]
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hT i)
    (fun i _ j _ hij ↦ hind.indepFun hij)
  rw [variance_eq_sub hsum, hz] at hv
  simpa only [T, Pi.pow_apply, Finset.sum_apply, hvar, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, zero_pow (by decide : 2 ≠ 0), sub_zero] using
    And.intro hsum.integrable_sq hv

include hrow hlaw in
/-- With the divisor and innovation coefficient of the radial derivative, the second
moment is exactly ρ² / (n (1−ρ²)). -/
theorem gaussian_scaled_innovation_product_sum_sq {ρ : ℝ} (hn : 0 < n) (hρ : |ρ| < 1) :
    let a := ρ / ((n : ℝ) * Real.sqrt (1 - ρ ^ 2))
    Integrable (fun ω ↦ (a * ∑ i, X i ω * Z i ω) ^ 2) μ ∧
      (∫ ω, (a * ∑ i, X i ω * Z i ω) ^ 2 ∂μ) = ρ ^ 2 / (n * (1 - ρ ^ 2)) := by
  intro a
  obtain ⟨hL, hs⟩ := gaussian_innovation_product_sum_sq μ X Z hrow hlaw
  simp only [mul_pow]
  refine ⟨hL.const_mul _, ?_⟩
  rw [integral_const_mul, hs]
  have hpos : 0 < 1 - ρ ^ 2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  dsimp only [a]
  rw [div_pow, mul_pow, Real.sq_sqrt hpos.le]
  field_simp

end Papers.arxiv_2612_50207
