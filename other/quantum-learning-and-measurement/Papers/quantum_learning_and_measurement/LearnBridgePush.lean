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

public import Papers.quantum_learning_and_measurement.LearnBridgeDiscretization
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Transporting integrals to the finite-label product
-/

open MeasureTheory Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace QuantumLearning.ProductTest

variable {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- `lawOf` in transporting integrals to the finite-label product. -/
def lawOf {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] : Law Z where
  p z := ν.real {z}
  pos _ := measureReal_nonneg
  total := by
    simp

theorem law_product {Y : Fin n → Type*} [∀ i, Fintype (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSingletonClass (Y i)] (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (ν i)] (F : (∀ i, Y i) → ℝ) :
    ∫ x, F x ∂Measure.pi ν = (cube (fun i => lawOf (ν i))).avg F := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Law.avg, cube, lawOf, Measure.real, Measure.pi_singleton,
    ENNReal.toReal_prod, smul_eq_mul]

theorem measurable_encode (L : Labels X) : Measurable (encode L) :=
  Measurable.of_eval (fun i => (L i).measurable.comp (measurable_pi_apply i))

theorem measurable_from_encode (L : Labels X) (F : Cols L → ℝ) :
    Measurable (fun x => F (encode L x)) :=
  (measurable_of_countable F).comp (measurable_encode L)

/-- `encodedLaw` has type `Law (Fin (L i).m)` in transporting integrals to the finite-label
product. -/
def encodedLaw (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Labels X) (i : Fin n) : Law (Fin (L i).m) :=
  have : IsProbabilityMeasure ((μ i).map (L i).code) :=
    (Measure.isProbabilityMeasure_map_iff (L i).measurable.aemeasurable).mpr inferInstance
  lawOf ((μ i).map (L i).code)

theorem push (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (L : Labels X) (F : Cols L → ℝ) :
    ∫ x, F (encode L x) ∂Measure.pi μ = (cube (encodedLaw μ L)).avg F := by
  have : ∀ i, IsProbabilityMeasure ((μ i).map (L i).code) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (L i).measurable.aemeasurable).mpr inferInstance
  rw [← integral_map (measurable_encode L).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable]
  have hh := Measure.pi_map_pi (μ := μ) (f := fun i => (L i).code)
    (fun i => (L i).measurable.aemeasurable)
  unfold encode
  rw [hh, law_product]
  rfl


end QuantumLearning.ProductTest
end

end Papers.quantum_learning_and_measurement
