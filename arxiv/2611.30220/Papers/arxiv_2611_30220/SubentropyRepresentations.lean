/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.DiagonalGaussianEntropy
public import Papers.arxiv_2611_30220.CircularQuadratic
public import Papers.arxiv_2611_30220.GaussianLogMoment
public import Papers.arxiv_2611_30220.SubentropySpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Gaussian and determinant representations of subentropy

Adapted for arXiv:2611.30220v1 from the author's companion and the Apache-2.0 subentropy
proofs of the Omega Institute, revision `d3e1e931e66ad4a3f54c95ef96cf723edcd7e792`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder

/-- A positive semidefinite trace-one matrix has integrable Gaussian quadratic-form
entropy, and its subentropy equals that expectation minus a fixed coordinate baseline. -/
theorem matrix_subentropy_gaussian_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (htr : A.trace = 1) (i₀ : ι) :
    Integrable (fun z ↦ Real.negMulLog (gaussianQuadratic A z))
      (stdGaussian (EuclideanSpace ℂ ι)) ∧
    matrixSubentropy A =
      (∫ z, Real.negMulLog (gaussianQuadratic A z)
        ∂stdGaussian (EuclideanSpace ℂ ι)) -
      (∫ z : (ι × Fin 2) → ℝ,
        Real.negMulLog (((z (i₀,0))^2 + (z (i₀,1))^2)/2)
        ∂Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)) := by
  classical
  let p := hA.isHermitian.eigenvalues
  have hp := spectral_prob hA htr
  have hd := diagonal_subentropy_gaussian_entropy p hp.1 hp.2 i₀
  let γ := Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)
  let T := fun z : (ι × Fin 2) → ℝ ↦
    hA.isHermitian.eigenvectorBasis.repr.symm (complexGaussianCoordinates z)
  have hTm : Measurable T :=
    hA.isHermitian.eigenvectorBasis.repr.symm.continuous.measurable.comp measurable_coordinates
  have hmap : γ.map T = stdGaussian (EuclideanSpace ℂ ι) := by
    change (Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)).map
      (hA.isHermitian.eigenvectorBasis.repr.symm ∘ complexGaussianCoordinates) = _
    rw [← Measure.map_map
      hA.isHermitian.eigenvectorBasis.repr.symm.continuous.measurable measurable_coordinates,
      complex_coordinate_transport.1, (spectral_transport hA.isHermitian).2]
  have heq (z : (ι × Fin 2) → ℝ) :
      gaussianQuadratic A (T z) =
        ∑ i, p i * (((z (i,0))^2 + (z (i,1))^2)/2) := by
    rw [(spectral_transport hA.isHermitian).1]
    simp_rw [complex_coordinate_transport.2]
    simp only [Finset.sum_div, mul_div_assoc, p]
  have hfm : AEStronglyMeasurable
      (fun z ↦ Real.negMulLog (gaussianQuadratic A z)) (γ.map T) :=
    (Real.continuous_negMulLog.measurable.comp (measurable_quadratic A)).aestronglyMeasurable
  have hi : Integrable (fun z ↦ Real.negMulLog (gaussianQuadratic A z)) (γ.map T) := by
    apply (integrable_map_measure hfm hTm.aemeasurable).2
    simpa only [Function.comp_def, heq] using hd.1
  have hint : (∫ z, Real.negMulLog (gaussianQuadratic A z)
      ∂stdGaussian (EuclideanSpace ℂ ι)) =
      ∫ z : (ι × Fin 2) → ℝ,
        Real.negMulLog (∑ i, p i * (((z (i,0))^2 + (z (i,1))^2)/2)) ∂γ := by
    rw [← hmap, integral_map hTm.aemeasurable hfm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ congrArg Real.negMulLog (heq z))
  refine ⟨hmap ▸ hi, ?_⟩
  rw [hint, ← hd.2]
  exact subentropy_of_spectrum hA.isHermitian

variable {D : Type*} [Fintype D]

theorem circular_coordinate_integral (i : D) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ g, f (Complex.normSq (g i)) ∂circularGaussian D) = ∫ t in Ioi (0 : ℝ), exp (-t) * f t := by
  let g := complexGaussianCoordinates (ι := D)
  have hm : Measurable g := measurable_coordinates
  have hn : Measurable (normalizeGaussian (D := D)) := by unfold normalizeGaussian; fun_prop
  have he (z : (D × Fin 2) → ℝ) :
      Complex.normSq (normalizeGaussian (g z) i) = ((z (i,0))^2 + (z (i,1))^2) / 2 := by
    change Complex.normSq (((((√2)⁻¹ : ℝ) : ℂ)) * (g z i)) = _
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, inv_pow, sq_sqrt (by norm_num),
      complex_coordinate_transport.2 z i]
    ring
  have htest : Measurable (fun z : V D ↦ f (Complex.normSq (z i))) :=
    hf.comp (Complex.continuous_normSq.measurable.comp (by fun_prop))
  rw [circularGaussian, integral_map hn.aemeasurable htest.aestronglyMeasurable,
    ← complex_coordinate_transport.1]
  have ht : Measurable (fun z : V D ↦ f (Complex.normSq (normalizeGaussian z i))) :=
    htest.comp hn
  rw [integral_map hm.aemeasurable ht.aestronglyMeasurable]
  change (∫ z : (D × Fin 2) → ℝ, f (Complex.normSq (normalizeGaussian (g z) i))
    ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) = _
  simp_rw [he]
  exact gaussian_coordinate_integral i f hf

theorem circular_coordinate_mean (i : D) :
    (∫ g, Complex.normSq (g i) ∂circularGaussian D) = 1 := by
  refine (circular_coordinate_integral i id measurable_id).trans ?_
  have h := (Gamma_eq_integral (s := 2) (by norm_num)).symm
  norm_num at h
  exact h

variable [DecidableEq D]

theorem gaussian_representation (A : Matrix D D ℂ) (hA : A.PosSemidef) (ht : A.trace = 1) :
    Integrable (fun g ↦ quadraticForm A g * log (quadraticForm A g)) (circularGaussian D) ∧
      matrixSubentropy A = 1 - eulerMascheroniConstant -
        ∫ g, quadraticForm A g * log (quadraticForm A g) ∂circularGaussian D := by
  have : Nonempty D := by
    by_contra! he
    have : IsEmpty D := he
    simp [Matrix.trace] at ht
  let i : D := Classical.choice ‹Nonempty D›
  obtain ⟨hi, he⟩ := matrix_subentropy_gaussian_entropy A hA ht i
  have hn : Measurable (normalizeGaussian (D := D)) := by unfold normalizeGaussian; fun_prop
  have hq : Measurable (quadraticForm A) := by unfold quadraticForm; fun_prop
  have hf : Measurable (fun t : ℝ ↦ t * log t) := measurable_id.mul measurable_log
  constructor
  · apply (integrable_map_measure ((hf.comp hq).aestronglyMeasurable) hn.aemeasurable).mpr
    have hneg : Integrable (fun z ↦ -Real.negMulLog (gaussianQuadratic A z))
        (stdGaussian (V D)) := hi.neg
    simpa only [Function.comp_def, quadraticForm_normalize, Real.negMulLog_eq_neg, neg_neg]
      using hneg
  · simp only [Real.negMulLog_eq_neg, integral_neg] at he
    rw [gaussian_coordinate_log_moment i] at he
    rw [integral_quadratic_circular A (fun t ↦ t * log t) hf]
    linarith

/-- Lemma 3. Both integrals are absolutely integrable, including for singular states. -/
theorem lemma_three (A : Matrix D D ℂ) (hA : A.PosSemidef) (htr : A.trace = 1) :
    Integrable (fun g ↦ quadraticForm A g * log (quadraticForm A g)) (circularGaussian D) ∧
    matrixSubentropy A = 1 - eulerMascheroniConstant -
      (∫ g, quadraticForm A g * log (quadraticForm A g) ∂circularGaussian D) ∧
    IntegrableOn (determinantIntegrand A) (Ioi 0) ∧
    matrixSubentropy A = ∫ t in Ioi (0 : ℝ), determinantIntegrand A t := by
  obtain ⟨hi, he⟩ := gaussian_representation A hA htr
  exact ⟨hi, he, reciprocal_determinant_integral A hA htr⟩

end Papers.arxiv_2611_30220.Representations
