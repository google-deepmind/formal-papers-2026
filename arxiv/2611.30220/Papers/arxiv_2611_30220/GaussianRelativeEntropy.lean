/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.GaussianKLMeasure
public import Papers.arxiv_2611_30220.GaussianPinchingCross
public import Papers.arxiv_2611_30220.GaussianPinchingDensities
public import Papers.arxiv_2611_30220.PinchingLogBounds
public import Papers.arxiv_2611_30220.SubentropyRepresentations

/-! Section 3.1. The increase in subentropy under pinching is the relative
entropy of two probability measures obtained by tilting the circular Gaussian. -/
public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexOrder
namespace Papers.arxiv_2611_30220.GaussianPinching
open Papers.arxiv_2611_30220.Representations Papers.arxiv_2611_30220.Pinching

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]

/-- Probability measure with density g ↦ g*Ag when A is a density matrix. -/
@[expose] def tiltedGaussian (A : Matrix D D ℂ) : Measure (V D) :=
  densityMeasure (circularGaussian D) (quadraticForm A)

theorem tiltedGaussian_isProbability (A : Matrix D D ℂ) (hA : A.PosSemidef)
    (ht : A.trace = 1) : IsProbabilityMeasure (tiltedGaussian A) :=
  densityMeasure_isProbability (quadratic_nonneg hA) (integral_quadratic_one A hA ht)

/-- Equation (pinching-relative-entropy) for every finite orthogonal resolution.
The integral equality records the signed real value before conversion to ℝ≥0∞. -/
theorem pinching_relative_entropy (R : Resolution X D) (A : Matrix D D ℂ)
    (hA : A.PosSemidef) (ht : A.trace = 1) :
    let a := quadraticForm A
    let b := quadraticForm (pinch R A)
    let Γ := circularGaussian D
    InformationTheory.klDiv (tiltedGaussian A) (tiltedGaussian (pinch R A)) =
        ENNReal.ofReal (pinchingGain R A) ∧
      (∫ g, a g * Real.log (a g / b g) ∂Γ) = pinchingGain R A := by
  dsimp only
  let B := pinch R A
  have hB : B.PosSemidef := pinch_posSemidef R A hA
  have htr : B.trace = 1 := (pinch_trace R A).trans ht
  have hsupp (g : V D) (hz : quadraticForm B g = 0) : quadraticForm A g = 0 := by
    have h := quadratic_le_card_pinch R A hA g
    change quadraticForm A g ≤ _ * quadraticForm B g at h
    rw [hz, mul_zero] at h
    exact le_antisymm h (quadratic_nonneg hA g)
  obtain ⟨hia, hqa⟩ := gaussian_representation A hA ht
  obtain ⟨hib, hqb⟩ := gaussian_representation B hB htr
  have hcross := cross_log_integrable R A hA ht
  have he : (∫ g, quadraticForm A g * Real.log (quadraticForm A g / quadraticForm B g)
      ∂circularGaussian D) = pinchingGain R A := by
    unfold B
    simp_rw [quadratic_log_ratio_eq R A hA]
    rw [integral_sub hia hcross, integral_quadratic_mul_log_pinch R A hcross hib]
    change _ = matrixSubentropy B -
      matrixSubentropy A
    rw [hqa, hqb]
    ring
  refine ⟨?_, he⟩
  change InformationTheory.klDiv (densityMeasure _ _) (densityMeasure _ _) = _
  rw [← he]
  exact klDiv_densityMeasure_eq_integral (measurable_quadratic A) (measurable_quadratic B)
    (quadratic_nonneg hA) (quadratic_nonneg hB) (integral_quadratic_one A hA ht)
    (integral_quadratic_one B hB htr) hsupp (log_ratio_integrable R A hA ht)

end Papers.arxiv_2611_30220.GaussianPinching
