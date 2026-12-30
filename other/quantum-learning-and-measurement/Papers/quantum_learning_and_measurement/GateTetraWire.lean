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

public import Papers.quantum_learning_and_measurement.GateTetraLadder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Amplitudes of a laboratory wire at the input and output of a call
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

/-- `pull` is given by `(1 : Mat (ListSpace n)).submatrix f id`. -/
def pull (f : ListSpace n → ListSpace n) : Mat (ListSpace n) :=
  (1 : Mat (ListSpace n)).submatrix f id

lemma pull_both (f g : ListSpace n → ListSpace n) (A : Mat (ListSpace n)) :
    pull f * A * (pull g)ᴴ = A.submatrix f g := by
  classical
  ext u v
  simp [pull,Matrix.mul_apply,Matrix.one_apply]

lemma through_port {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) (s : Stage (n := n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (a b : D) :
    (∑ r : D, pull (attach i k r a) * logbook Z X (Function.update s i (afterCall k)) *
      (pull (attach i k r b))ᴴ) = if a = b then logbook Z X s else 0 := by
  ext u v
  simp only [pull_both,Matrix.sum_apply,submatrix_apply]
  rw [next_call h _ _ _ hi]
  by_cases hab : a=b <;> simp [Matrix.one_apply,hab]

/-- `lane` is given by `W.submatrix (Prod.mk a) id`. -/
def lane (a : D) (W : Matrix (D × L) (ListSpace n) ℂ) : Matrix L (ListSpace n) ℂ :=
  W.submatrix (Prod.mk a) id

/-- `connect` is given by `Matrix.of fun r j => (∑ a, lane a W * pull (attach i k r.1 a)) r.2 j`.
-/
def connect (i : Fin n) (k : Bool) (W : Matrix (D × L) (ListSpace n) ℂ) :
    Matrix (D × L) (ListSpace n) ℂ :=
  Matrix.of fun r j => (∑ a, lane a W * pull (attach i k r.1 a)) r.2 j

omit [Fintype L] in
lemma lane_connect (i : Fin n) (k : Bool) (W : Matrix (D × L) (ListSpace n) ℂ) (r : D) :
    lane r (connect i k W) = ∑ a, lane a W * pull (attach i k r a) := by
  ext u v
  rfl

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
