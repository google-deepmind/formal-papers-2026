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

public import Papers.quantum_learning_and_measurement.GateTetraReaderPanel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive process tests on a finite alphabet
-/

noncomputable section
namespace QuantumLearning.ProcessReading

open _root_.Papers.quantum_learning_and_measurement.Phase Matrix Set Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L]
    {V : Submodule ℝ (Mat D)}

/-- Positive effects with normalization only after the guesses are summed. -/
def test (V : Submodule ℝ (Mat D)) (F : L → Mat D) : Prop :=
  (∀ i, (F i).PosSemidef) ∧ tester V (∑ i, F i)

/-- A label carries its prior weight inside its matrix. -/
def score (A F : L → Mat D) := ∑ i, rp (A i) (F i)

/-- `values` is given by `{u | ∃ F, test V F ∧ u = score A F}`. -/
def values (V : Submodule ℝ (Mat D)) (A : L → Mat D) : Set ℝ :=
  {u | ∃ F, test V F ∧ u = score A F}

/-- A homogeneous form of the constraint on the total effect. -/
def slab (L : Type) [Fintype L] (V : Submodule ℝ (Mat D)) :
    Submodule ℝ (Mat (D × L)) where
  carrier := {T | ∀ P, proc V P →
    (∑ i, rp P (T.blockDiag i)) = ∑ i, rp 1 (T.blockDiag i)}
  zero_mem' := by simp
  add_mem' := by
    intro S T hs ht P hp
    simp only [blockDiag_add, Pi.add_apply, rp_add, sum_add_distrib, hs P hp, ht P hp]
  smul_mem' := by
    intro c T ht P hp
    simp only [blockDiag_smul, Pi.smul_apply, rp_smul, ← mul_sum, ht P hp]

end QuantumLearning.ProcessReading
end

end Papers.quantum_learning_and_measurement
