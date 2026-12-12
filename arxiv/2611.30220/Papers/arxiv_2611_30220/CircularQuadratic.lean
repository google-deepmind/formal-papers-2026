/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases

/-!
# Circular Gaussian coordinates and unitary transport

Adapted for arXiv:2611.30220v1 from the author's companion and the Apache-2.0 subentropy
proofs of the Omega Institute, revision `d3e1e931e66ad4a3f54c95ef96cf723edcd7e792`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Representations

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexConjugate ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix quadratic form with the complex-Gaussian normalization. -/
@[expose] def gaussianQuadratic (A : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) : ℝ :=
  (inner ℂ z (Matrix.toEuclideanLin A z)).re / 2

/-- Pair real and imaginary independent coordinates into the canonical complex Euclidean space. -/
@[expose] def complexGaussianCoordinates (z : (ι × Fin 2) → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i ↦ (⟨z (i, 0), z (i, 1)⟩ : ℂ))

private def complexRealBasis : OrthonormalBasis (ι × Fin 2) ℝ (EuclideanSpace ℂ ι) :=
  (Pi.orthonormalBasis (fun _ : ι ↦ Complex.orthonormalBasisOneI)).reindex
    (Equiv.sigmaEquivProd ι (Fin 2))

omit [DecidableEq ι] in
private theorem complexCoordinates_repr (z : (ι × Fin 2) → ℝ) :
    complexRealBasis.repr (complexGaussianCoordinates z) = WithLp.toLp 2 z := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases j <;>
    simp [complexRealBasis, OrthonormalBasis.repr_reindex,
      Pi.orthonormalBasis_repr, complexGaussianCoordinates]

omit [DecidableEq ι] in
theorem complex_coordinate_transport :
    (Measure.pi (fun _ : ι × Fin 2 ↦ gaussianReal 0 1)).map complexGaussianCoordinates =
      stdGaussian (EuclideanSpace ℂ ι) ∧
    ∀ (z : (ι × Fin 2) → ℝ) (i : ι),
      Complex.normSq (complexGaussianCoordinates z i) = z (i, 0)^2 + z (i, 1)^2 := by
  constructor
  · have hfun : (complexGaussianCoordinates : ((ι × Fin 2) → ℝ) → EuclideanSpace ℂ ι) =
        complexRealBasis.repr.symm ∘ WithLp.toLp 2 := by
      funext z
      apply complexRealBasis.repr.injective
      rw [complexCoordinates_repr]
      simp
    rw [hfun, ← Measure.map_map, map_pi_eq_stdGaussian, stdGaussian_map]
    all_goals fun_prop
  · intro z i
    simp [complexGaussianCoordinates, Complex.normSq_apply, pow_two]

private def realIsometry (e : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
  { e.toLinearEquiv.restrictScalars ℝ with norm_map' := e.norm_map }

private theorem eigenvector_action {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : ℂ) • hA.eigenvectorBasis i := by
  apply PiLp.ext
  intro j
  have h := congrFun (hA.mulVec_eigenvectorBasis i) j
  simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_eq_complex_ofReal, smul_eq_mul] using h

private theorem spectral_action {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (w : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin A (hA.eigenvectorBasis.repr.symm w) =
      hA.eigenvectorBasis.repr.symm
        (WithLp.toLp 2 (fun i ↦ (hA.eigenvalues i : ℂ) * w i)) := by
  simp only [← OrthonormalBasis.sum_repr_symm, map_sum, map_smul, eigenvector_action]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_smul]
  congr 1
  exact mul_comm _ _

/-- Spectral change of coordinates diagonalizes the quadratic form and preserves the
standard real Gaussian. The identity includes repeated and zero eigenvalues. -/
theorem spectral_transport {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (∀ w : EuclideanSpace ℂ ι,
      gaussianQuadratic A (hA.eigenvectorBasis.repr.symm w) =
        (∑ i, hA.eigenvalues i * Complex.normSq (w i)) / 2) ∧
    (stdGaussian (EuclideanSpace ℂ ι)).map hA.eigenvectorBasis.repr.symm =
      stdGaussian (EuclideanSpace ℂ ι) := by
  constructor
  · intro w
    unfold gaussianQuadratic
    rw [spectral_action hA]
    rw [hA.eigenvectorBasis.repr.symm.inner_map_map]
    simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, Complex.mul_conj, Complex.mul_re]
    simp
  · exact stdGaussian_map (realIsometry hA.eigenvectorBasis.repr.symm)

theorem measurable_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Measurable (gaussianQuadratic A) := by
  have hlin := (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  exact ((Complex.continuous_re.comp (continuous_id.inner hlin)).div_const 2).measurable

theorem measurable_coordinates {ι : Type*} [Finite ι] :
    Measurable (complexGaussianCoordinates : ((ι × Fin 2) → ℝ) → EuclideanSpace ℂ ι) := by
  classical
  let _ := Fintype.ofFinite ι
  unfold complexGaussianCoordinates
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The complex Euclidean space with coordinates indexed by `D`. -/
abbrev V (D : Type*) := EuclideanSpace ℂ D

/-- Scale the real standard Gaussian on complex coordinates by `1 / √2`. -/
@[expose] def normalizeGaussian (z : V D) : V D := ((√2)⁻¹ : ℝ) • z

/-- The standard circular complex Gaussian law, with mean squared coordinate magnitude one. -/
@[expose] def circularGaussian (D : Type*) [Fintype D] : Measure (V D) :=
  (stdGaussian (V D)).map normalizeGaussian

/-- The real part of the quadratic form `g* A g`. -/
@[expose] def quadraticForm (A : Matrix D D ℂ) (g : V D) : ℝ :=
  (inner ℂ g (Matrix.toEuclideanLin A g)).re

theorem quadraticForm_normalize (A : Matrix D D ℂ) (z : V D) :
    quadraticForm A (normalizeGaussian z) = gaussianQuadratic A z := by
  let c : ℝ := (√2)⁻¹
  change (inner ℂ ((c : ℂ) • z) (Matrix.toEuclideanLin A ((c : ℂ) • z))).re =
    (inner ℂ z (Matrix.toEuclideanLin A z)).re / 2
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc : c * c = (2 : ℝ)⁻¹ := by
    change (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹
    rw [← mul_inv, ← sq, sq_sqrt (by norm_num)]
  rw [← mul_assoc, hc]
  ring

theorem integral_quadratic_circular (A : Matrix D D ℂ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z, f (quadraticForm A z) ∂circularGaussian D) =
      ∫ z, f (gaussianQuadratic A z) ∂stdGaussian (V D) := by
  have hn : Measurable (normalizeGaussian (D := D)) := by unfold normalizeGaussian; fun_prop
  have hq : Measurable (quadraticForm A) := by unfold quadraticForm; fun_prop
  have hfq : Measurable (fun z ↦ f (quadraticForm A z)) := hf.comp hq
  rw [circularGaussian, integral_map hn.aemeasurable hfq.aestronglyMeasurable]
  simp only [quadraticForm_normalize]

end Papers.arxiv_2611_30220.Representations
