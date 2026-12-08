/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.GaussianPinchingDomination
public import Papers.arxiv_2611_30220.SubentropyRepresentations
import all Papers.arxiv_2611_30220.GaussianSignSpectral

/-! Normalization and logarithmic integrability of the Gaussian densities of a
state and its pinching. All conclusions allow singular density matrices. -/
public section
noncomputable section
open Matrix MeasureTheory Real
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.GaussianPinching
open Papers.arxiv_2611_30220.Representations
open Papers.arxiv_2611_30220.ConditionalContinuity
open Papers.arxiv_2611_30220.Pinching

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]

theorem measurable_quadratic (A : Matrix D D ℂ) : Measurable (quadraticForm A) := by
  unfold quadraticForm
  fun_prop

/-- The Gaussian quadratic form of a state has total mass one. -/
theorem integral_quadratic_one (A : Matrix D D ℂ) (hA : A.PosSemidef) (ht : A.trace = 1) :
    (∫ g, quadraticForm A g ∂circularGaussian D) = 1 := by
  classical
  let h := hA.isHermitian
  let e := h.eigenvectorBasis.repr.symm
  have hi (i : D) : Integrable (fun z : V D ↦ Complex.normSq (z i)) (circularGaussian D) := by
    by_contra hn
    have ho := circular_coordinate_mean i
    rw [integral_undef hn] at ho
    exact zero_ne_one ho
  have he := circPreserving e
  rw [← he.integral_comp e.toHomeomorph.measurableEmbedding (quadraticForm A)]
  change (∫ z, quadraticForm A (h.eigenvectorBasis.repr.symm z) ∂circularGaussian D) = _
  simp_rw [base_quad h, diagonalEnergy]
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul (h.eigenvalues i))]
  simp only [integral_const_mul, circular_coordinate_mean, mul_one]
  exact (spectral_prob hA ht).2

theorem quadratic_integrable (A : Matrix D D ℂ) (hA : A.PosSemidef) (ht : A.trace = 1) :
    Integrable (quadraticForm A) (circularGaussian D) := by
  by_contra hn
  have h := integral_quadratic_one A hA ht
  rw [integral_undef hn] at h
  exact zero_ne_one h

/-- If a nonnegative density is dominated by a multiple of another, its
cross entropy is absolutely integrable whenever the latter's own entropy is. -/
theorem dominated_log_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} {c : ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha0 : ∀ z, 0 ≤ a z) (hb0 : ∀ z, 0 ≤ b z) (h : ∀ z, a z ≤ c * b z)
    (hi : Integrable (fun z ↦ b z * log (b z)) μ) :
    Integrable (fun z ↦ a z * log (b z)) μ := by
  apply (hi.abs.const_mul c).mono' ((ha.mul (measurable_log.comp hb)).aestronglyMeasurable)
  refine .of_forall fun z ↦ ?_
  change ‖a z * log (b z)‖ ≤ c * |b z * log (b z)|
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 z), abs_of_nonneg (hb0 z)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h z) (abs_nonneg (log (b z)))

theorem cross_log_integrable (R : Resolution X D) (A : Matrix D D ℂ)
    (hA : A.PosSemidef) (ht : A.trace = 1) :
    Integrable (fun g ↦ quadraticForm A g * log (quadraticForm (pinch R A) g))
      (circularGaussian D) :=
  dominated_log_integrable (measurable_quadratic _) (measurable_quadratic _)
    (quadratic_nonneg hA) (quadratic_nonneg (pinch_posSemidef R A hA))
    (quadratic_le_card_pinch R A hA)
    (gaussian_representation _ (pinch_posSemidef R A hA) ((pinch_trace R A).trans ht)).1

theorem quadratic_log_ratio_eq (R : Resolution X D) (A : Matrix D D ℂ)
    (hA : A.PosSemidef) (g : V D) :
    quadraticForm A g * log (quadraticForm A g / quadraticForm (pinch R A) g) =
      quadraticForm A g * log (quadraticForm A g) -
        quadraticForm A g * log (quadraticForm (pinch R A) g) := by
  by_cases ha : quadraticForm A g = 0
  · simp [ha]
  have hb : quadraticForm (pinch R A) g ≠ 0 := by
    intro hz
    have h := quadratic_le_card_pinch R A hA g
    rw [hz, mul_zero] at h
    exact ha (le_antisymm h (quadratic_nonneg hA g))
  rw [Real.log_div ha hb, mul_sub]

theorem log_ratio_integrable (R : Resolution X D) (A : Matrix D D ℂ)
    (hA : A.PosSemidef) (ht : A.trace = 1) :
    Integrable (fun g ↦ quadraticForm A g * log (quadraticForm A g / quadraticForm (pinch R A) g))
      (circularGaussian D) := by
  simp_rw [quadratic_log_ratio_eq R A hA]
  exact (gaussian_representation A hA ht).1.sub (cross_log_integrable R A hA ht)

end Papers.arxiv_2611_30220.GaussianPinching
