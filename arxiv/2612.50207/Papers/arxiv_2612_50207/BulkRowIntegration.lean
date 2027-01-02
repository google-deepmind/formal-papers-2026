/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating over one omitted Gaussian bulk row -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open MeasureTheory ProbabilityTheory WithLp

variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] {r : ℕ}
  {P : Measure Ω}

/-- Under the joint product law of the scalar bulk entries, physically deleting row
`i` leaves a Gaussian array independent of the omitted standard Gaussian vector. -/
theorem gaussianBulkRows_deleteRow_hasLaw
    (Z : Ω → Matrix (Fin (r + 1)) K ℝ)
    (hZ : HasLaw (fun ω (a : Fin (r + 1) × K) ↦ Z ω a.1 a.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (i : Fin (r + 1)) :
    HasLaw (fun ω ↦ ((Z ω).submatrix i.succAbove id, toLp 2 (Z ω i)))
      ((Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : K ↦ gaussianReal 0 1).prod
        (stdGaussian (EuclideanSpace ℝ K))) P := by
  let γ := gaussianReal 0 1
  let ν := Measure.pi fun _ : K ↦ γ
  let μ := Measure.pi fun _ : Fin r ↦ ν
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin (r+1)) K ℝ)
      (Measure.pi fun _ : Fin (r+1) × K ↦ γ) (Measure.pi fun _ : Fin (r+1) ↦ ν) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun _ : Fin (r+1) ↦ fun _ : K ↦ γ)
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) ↦ ν) i).fun_comp_hasLaw
    (hc.fun_comp_hasLaw hZ)
  have hl : MeasurePreserving (toLp 2 : (K → ℝ) → _) ν (stdGaussian (EuclideanSpace ℝ K)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hm := (hl.prod (MeasurePreserving.id μ)).fun_comp_hasLaw hs
  exact (Measure.measurePreserving_swap (μ := stdGaussian (EuclideanSpace ℝ K))
    (ν := μ)).fun_comp_hasLaw hm

/-- A uniform mean bound after holding the retained rows fixed also bounds the
unconditional mean of a nonnegative statistic of the retained sample and omitted row. -/
theorem gaussianBulkRows_deleteRow_integral_le
    (Z : Ω → Matrix (Fin (r + 1)) K ℝ)
    (hZ : HasLaw (fun ω (a : Fin (r + 1) × K) ↦ Z ω a.1 a.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (i : Fin (r + 1))
    (f : Matrix (Fin r) K ℝ → EuclideanSpace ℝ K → ℝ)
    (hf : Measurable (fun a : Matrix (Fin r) K ℝ × EuclideanSpace ℝ K ↦ f a.1 a.2))
    (hn : ∀ D z, 0 ≤ f D z)
    (hi : ∀ D, Integrable (f D) (stdGaussian _))
    {C : ℝ} (hC : ∀ D, (∫ z, f D z ∂stdGaussian _) ≤ C) :
    Integrable (fun ω ↦ f ((Z ω).submatrix i.succAbove id) (toLp 2 (Z ω i))) P ∧
    (∫ ω, f ((Z ω).submatrix i.succAbove id) (toLp 2 (Z ω i)) ∂P) ≤ C := by
  let μ : Measure (Matrix (Fin r) K ℝ) :=
    Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : K ↦ gaussianReal 0 1
  let γ := stdGaussian (EuclideanSpace ℝ K)
  have hμ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin r ↦ Measure.pi fun _ : K ↦ gaussianReal 0 1)
    infer_instance
  let F := fun a : Matrix (Fin r) K ℝ × EuclideanSpace ℝ K ↦ f a.1 a.2
  have hF : AEStronglyMeasurable F (μ.prod γ) := hf.aestronglyMeasurable
  have hn' (D : Matrix (Fin r) K ℝ) : 0 ≤ ∫ z, f D z ∂γ := integral_nonneg (hn D)
  have hI : Integrable F (μ.prod γ) := by
    apply (integrable_prod_iff hF).2
    refine ⟨.of_forall hi, ?_⟩
    change Integrable (fun D ↦ ∫ z, ‖f D z‖ ∂γ) μ
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _ _)]
    apply (integrable_const C).mono' hF.integral_prod_right'
    exact .of_forall fun D ↦ (Real.norm_of_nonneg (hn' D)).le.trans (hC D)
  have hp := gaussianBulkRows_deleteRow_hasLaw Z hZ i
  refine ⟨hp.integrable_comp hI, (hp.integral_comp hF).trans_le ?_⟩
  change (∫ a, F a ∂μ.prod γ) ≤ C
  rw [integral_prod F hI]
  exact (integral_mono hI.integral_prod_left (integrable_const C) hC).trans_eq
    (by simp)

end Papers.arxiv_2612_50207.SphericalDesign
