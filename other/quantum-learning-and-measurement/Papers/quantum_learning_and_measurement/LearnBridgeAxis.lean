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

public import Papers.quantum_learning_and_measurement.LearnBridgePauli

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fixed rotations taking any selected Pauli to the Z axis
-/

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Spin

open Series Probe Volterra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b l r t x : ℝ} {j : Fin 3} {g : Fin 4}

/-- `halfRoot` is given by `((Real.sqrt 2)⁻¹ : ℝ)`. -/
def halfRoot : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem halfRoot_real : star halfRoot = halfRoot := Complex.conj_ofReal _

theorem halfRoot_sq : halfRoot * halfRoot = (2:ℂ)⁻¹ := by
  rw [halfRoot, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  simp

/-- `rotate` is given by `if j = 2 then 1 else halfRoot • (pauli j + pauli 2)`. -/
def rotate (j : Fin 3) : Op (Q E) :=
  if j = 2 then 1 else halfRoot • (pauli j + pauli 2)

theorem rotate_square (j : Fin 3) : rotate j * rotate j = (1:Op (Q E)) := by
  unfold rotate
  split
  · exact one_mul _
  next h =>
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, halfRoot_sq,
      add_mul, mul_add, mul_add, pauli_square, pauli_square, anticommute h]
    rw [show (1:Op (Q E)) + -(pauli 2 * pauli j) + (pauli 2 * pauli j + 1) = 1 + 1 by abel]
    exact half_double _

theorem rotate_intertwine (j : Fin 3) :
    pauli j * rotate j = rotate j * (Z : Op (Q E)) := by
  unfold rotate
  split
  next h => rw [h, one_mul, mul_one]; rfl
  change _ = (_: Op (Q E)) * pauli 2
  rw [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, pauli_square, pauli_square, add_comm]

theorem rotate_pauli (j : Fin 3) :
    rotate j * pauli j * rotate j = (Z : Op (Q E)) := by
  rw [mul_assoc, rotate_intertwine, ← mul_assoc, rotate_square, one_mul]

theorem rotate_lift (j : Fin 3) (D : Op E) : rotate j * lift D = lift D * rotate j := by
  unfold rotate
  split
  · rw [one_mul, mul_one]
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, pauli_lift, pauli_lift]

variable [CompleteSpace E]

theorem star_rotate (j : Fin 3) : star (rotate j : Op (Q E)) = rotate j := by
  unfold rotate
  split
  · exact star_one _
  rw [star_smul, halfRoot_real, star_add, star_pauli, star_pauli]

theorem norm_rotate (j : Fin 3) : ‖(rotate j : Op (Q E))‖ ≤ 1 := by
  apply iso_le
  rw [← ContinuousLinearMap.star_eq_adjoint, star_rotate, rotate_square]


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
