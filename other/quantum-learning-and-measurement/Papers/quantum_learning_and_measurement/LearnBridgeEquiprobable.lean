/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgePush
public import Mathlib.MeasureTheory.Measure.Count

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform probability on finite alphabets
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- `uniform` is given by `((Fintype.card I : ℝ≥0∞)⁻¹) • Measure.count`. -/
def uniform (I : Type*) [Fintype I] [MeasurableSpace I] : Measure I :=
  ((Fintype.card I : ℝ≥0∞)⁻¹) • Measure.count

instance [MeasurableSpace I] : IsProbabilityMeasure (uniform I) where
  measure_univ := by
    have h : (Fintype.card I : ℝ≥0∞) ≠ 0 := by positivity
    simp [uniform, ENat.card_eq_coe_fintype_card, h, ENNReal.inv_mul_cancel]

/-- `flat` in uniform probability on finite alphabets. -/
def flat (I : Type*) [Fintype I] [Nonempty I] : Law I where
  p _ := (Fintype.card I : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
    simp [h]

theorem law_uniform [MeasurableSpace I] [MeasurableSingletonClass I] :
    lawOf (uniform I) = flat I := by
  unfold flat lawOf
  congr
  funext x
  simp [uniform, Measure.real]

theorem flat_avg (f : I → ℝ) :
    (flat I).avg f = (Fintype.card I : ℝ)⁻¹ * ∑ i, f i := by
  rw [Finset.mul_sum]
  rfl

theorem flat_prod (f : I × J → ℝ) :
    (flat (I × J)).avg f = (flat I).avg (fun i => (flat J).avg (fun j => f (i,j))) := by
  simp_rw [flat_avg]
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [mul_inv, mul_assoc]

theorem flat_perm (e : Equiv.Perm I) (f : I → ℝ) :
    (flat I).avg (fun i => f (e i)) = (flat I).avg f := by
  rw [flat_avg, flat_avg, Equiv.sum_comp e f]


end QuantumLearning.ProductTest.Sharp
end

end Papers.quantum_learning_and_measurement
