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

public import Papers.quantum_learning_and_measurement.StopBridgeObservationPayoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}



open QuantumLearning.Reset.Reuse

namespace Observations
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {r₀ : ℕ} {M : Mat (Slots n D)} {E : Ω → Mat (Slots n D)}
  {V U : Mat D} {J : Mat (Slots n D)}

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Fintype Y] in
theorem finite_integral [Finite Y] (H : Y → Mat (Slots n D)) : Integrable H Measure.count := by
  let _ := Fintype.ofFinite Y
  exact integrable_count_iff.mpr (hasSum_fintype _).summable

/-- `lift` in the companion construction. -/
def lift (ht : JointTester H) : Record Y D n where
  effect := Measure.count.withDensityᵥ H
  positive s hs := by
    rw [withDensityᵥ_apply (finite_integral H) hs]
    exact Matrix.nonneg_iff_posSemidef.mp (integral_nonneg_of_ae
      (Eventually.of_forall fun y => (ht.positive y).nonneg))
  normalized C hc := by
    rw [withDensityᵥ_apply (finite_integral H) MeasurableSet.univ,
      setIntegral_univ,integral_count]
    exact ht.normalized C hc

theorem singleton_effect (ht : JointTester H) (y : Y) :
    (lift ht).effect {y} = H y := by
  rw [lift,withDensityᵥ_apply (finite_integral H) (measurableSet_singleton _),
    ← integral_indicator (measurableSet_singleton _),integral_count]
  rw [Finset.sum_eq_single y]
  · simp
  · exact fun x _ hx => Set.indicator_of_notMem hx _
  simp

theorem singleton_law (ht : JointTester H) (y : Y)
    {J : Mat (D × D)} (hj : Channel J) :
    ((lift ht).assigned J).real {y} = rp (H y) (copies n J) := by
  rw [measureReal_def,Record.assigned,(lift ht).query_apply (fun _ => hj)
    (measurableSet_singleton y),singleton_effect]
  exact ENNReal.toReal_ofReal (rp_nonneg (ht.positive y) (tensor_psd _ fun _ => hj.1))

theorem gate_law (ht : JointTester H) (y : Y) (hu : Uᴴ * U = 1) :
    ((lift ht).distribution U).real {y} = law H U y := by
  rw [← (lift ht).unitary]
  exact singleton_law ht y (unitary_channel U hu)

end Observations
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
