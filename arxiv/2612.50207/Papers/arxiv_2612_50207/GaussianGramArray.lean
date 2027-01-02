/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FanJohnstoneInput
public import Papers.arxiv_2612_50207.GaussianCenteringContrast
public import Papers.arxiv_2612_50207.GaussianProjectionMoments
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-! # Gaussian arrays for the one-view Gram limits in Proposition C.2 -/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory ProbabilityTheory WithLp

/-- A single infinite array of independent standard normal variables. -/
noncomputable abbrev gaussianGramArrayLaw : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

/-- The infinite array has independent standard normal coordinates. -/
theorem gaussianGramArray_coordinates :
    iIndepFun (fun i (z : ℕ × ℕ → ℝ) ↦ z i) gaussianGramArrayLaw ∧
    ∀ i, MeasurePreserving (fun z : ℕ × ℕ → ℝ ↦ z i) gaussianGramArrayLaw (gaussianReal 0 1) :=
  ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id),
    measurePreserving_eval_infinitePi (fun _ ↦ gaussianReal 0 1)⟩

/-- The first, second, and fourth moments of an array coordinate are 0, 1, and 3.
The fourth moment is finite, as required by the Marchenko–Pastur and edge theorems. -/
theorem gaussianGramArray_coordinate_moments (i : ℕ × ℕ) :
    Integrable (fun z ↦ z i) gaussianGramArrayLaw ∧
    (∫ z, z i ∂gaussianGramArrayLaw) = 0 ∧
    (∫ z, (z i)^2 ∂gaussianGramArrayLaw) = 1 ∧
    Integrable (fun z ↦ (z i)^4) gaussianGramArrayLaw ∧
    (∫ z, (z i)^4 ∂gaussianGramArrayLaw) = 3 := by
  let γ := gaussianReal 0 1
  have hi := gaussianGramArray_coordinates.2 i
  have h₁ : Integrable id γ := IsGaussian.integrable_id
  have h₄ : Integrable (fun x : ℝ ↦ x^4) γ :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ ↦ x) (by simp [γ]) 4
  have h₂ : (∫ x : ℝ, x^2 ∂γ) = 1 := by
    simpa [γ, variance_id_gaussianReal, integral_id_gaussianReal] using
      (variance_eq_sub (IsGaussian.memLp_two_id (μ := γ))).symm
  have he (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ z, f (z i) ∂gaussianGramArrayLaw) = ∫ x, f x ∂γ := by
    change _ = ∫ x, f x ∂gaussianReal 0 1
    rw [← hi.map_eq]
    exact (integral_map hi.measurable.aemeasurable hf.aestronglyMeasurable).symm
  refine ⟨hi.integrable_comp_of_integrable h₁, ?_, ?_, hi.integrable_comp_of_integrable h₄, ?_⟩
  · exact (he id measurable_id).trans integral_id_gaussianReal
  · exact (he (fun x ↦ x^2) (by fun_prop)).trans h₂
  · rw [he (fun x ↦ x^4) (by fun_prop)]
    norm_num [γ, gaussianReal_fourth_moment]

private theorem gaussianGramArray_matrix_of_injective {r q : ℕ} (e : Fin r × Fin q → ℕ × ℕ)
    (he : Function.Injective e) :
    MeasurePreserving (fun (z : ℕ × ℕ → ℝ) (i : Fin r) (j : Fin q) ↦ z (e (i,j)))
      gaussianGramArrayLaw (gaussianDesignLaw r q) := by
  let γ := gaussianReal 0 1
  have hrestrict : MeasurePreserving (fun (z : ℕ × ℕ → ℝ) i ↦ z (e i)) gaussianGramArrayLaw
      (Measure.infinitePi (fun _ : Fin r × Fin q ↦ γ)) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj he⟩
  have hcurry : MeasurePreserving (MeasurableEquiv.curry (Fin r) (Fin q) ℝ)
      (Measure.infinitePi (fun _ : Fin r × Fin q ↦ γ))
      (Measure.infinitePi (fun _ : Fin r ↦ Measure.infinitePi fun _ : Fin q ↦ γ)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable,
      Measure.infinitePi_map_curry (fun _ : Fin r ↦ fun _ : Fin q ↦ γ)⟩
  have hcomp := hcurry.comp hrestrict
  simp only [Measure.infinitePi_eq_pi] at hcomp
  exact hcomp

/-- Each upper left rectangle has the canonical Gaussian matrix law. -/
theorem gaussianGramArray_slice_measurePreserving (r q : ℕ) :
    MeasurePreserving (fun (z : ℕ × ℕ → ℝ) (i : Fin r) (j : Fin q) ↦ z (i.val, j.val))
      gaussianGramArrayLaw (gaussianDesignLaw r q) := by
  apply gaussianGramArray_matrix_of_injective (fun a ↦ (a.1.val, a.2.val))
  exact fun a b h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

/-- A transposed upper left rectangle has the canonical law with swapped dimensions. -/
theorem gaussianGramArray_transpose_slice_measurePreserving (r q : ℕ) :
    MeasurePreserving (fun (z : ℕ × ℕ → ℝ) (i : Fin r) (j : Fin q) ↦ z (j.val, i.val))
      gaussianGramArrayLaw (gaussianDesignLaw r q) := by
  apply gaussianGramArray_matrix_of_injective (fun a ↦ (a.2.val, a.1.val))
  exact fun a b h ↦ Prod.ext (Fin.ext (congrArg Prod.snd h)) (Fin.ext (congrArg Prod.fst h))

/-- Independent Gaussian entries remain independent standard Gaussian entries in the
matrix of orthonormal sample contrasts. -/
theorem IsCenteringContrast.measurePreserving_gaussianDesignLaw {m q : ℕ}
    {O : Matrix (Fin (m+1)) (Fin m) ℝ} (hO : IsCenteringContrast O) :
    MeasurePreserving (fun D : Matrix (Fin (m+1)) (Fin q) ℝ ↦ Oᵀ * D)
      (gaussianDesignLaw (m+1) q) (gaussianDesignLaw m q) := by
  let E := EuclideanSpace ℝ (Fin q)
  let ν := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1
  have henc : MeasurePreserving (toLp 2 : (Fin q → ℝ) → E) ν (multivariateGaussian 0 1) :=
    ⟨by fun_prop, by rw [multivariateGaussian_zero_one]; exact map_pi_eq_stdGaussian⟩
  have hdec : MeasurePreserving (ofLp : E → Fin q → ℝ) (multivariateGaussian 0 1) ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [← henc.map_eq, Measure.map_map (by fun_prop) henc.measurable]
    exact Measure.map_id
  exact (measurePreserving_pi _ _ (fun _ : Fin m ↦ hdec)).comp
    ((hO.measurePreserving_gaussianRows (0 : E) 1 PosSemidef.one).comp
      (measurePreserving_pi _ _ (fun _ : Fin (m+1) ↦ henc)))

end Papers.arxiv_2612_50207
