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

public import Papers.quantum_learning_and_measurement.EchoTwoCircuit
public import Papers.quantum_learning_and_measurement.EchoObstructSeparate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurement of the two-group output on the plus state

Its off-diagonal observable is exactly 1 - 2 sin⁴(u) - 2i sin²(u) cos²(u).
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory

theorem echoTwo_formula (u : ℝ) :
    echoStateObs (echoTwoMatrix u) = echoC (Real.sin u ^ 2) := by
  have h := Real.cos_sq_add_sin_sq u
  have hq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  apply Complex.ext <;>
    simp [echoStateObs, echoPlusOut, echoPlus, echoTwoMatrix, echoC, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  · linear_combination (Real.sin u ^ 2 * Real.cos u ^ 2)*hq +
      (Real.cos u ^ 2 + Real.sin u ^ 2 + 1)*h
  · linear_combination -(2 * Real.sin u ^ 2)*h

theorem echoTwo_observable (m : ℕ) (t : ℝ) :
    echoStateObs (echoTwo m (echoZ t)) = echoC (Real.sin (((m/2 : ℕ) : ℝ)*t) ^ 2) := by
  rw [echoTwo_eq, echoTwo_formula]

/-- `echoTwoPadded` has type `Mat (Fin 2)` in measurement of the two-group output on the plus
state. -/
def echoTwoPadded (m : ℕ) (V X : Mat (Fin 2)) : Mat (Fin 2) :=
  let U := (V ^ (m%2)) ⊗ₖ echoTwo m V
  QuantumLearning.CombFactor.traceOut (U * (echoPlus ⊗ₖ X) * Uᴴ)

theorem echoTwoPadded_eq (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) (X : Mat (Fin 2)) :
    echoTwoPadded m V X = echoTwo m V * X * (echoTwo m V)ᴴ := by
  have hpow : (V ^ (m%2))ᴴ * V ^ (m%2) = 1 :=
    mem_unitaryGroup_iff'.mp (pow_mem (mem_unitaryGroup_iff'.mpr hv) (m%2))
  have ht := echoPlusOut_trace hpow
  dsimp only [echoTwoPadded]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  ext i j : 1
  simp only [QuantumLearning.CombFactor.traceOut, Matrix.of_apply, Matrix.kroneckerMap_apply,
    ← Finset.sum_mul]
  change (echoPlusOut (V ^ (m%2))).trace * _ = _
  rw [ht, one_mul]

theorem echoTwoPadded_state (m : ℕ) {V : Mat (Fin 2)} (hv : Vᴴ * V = 1) :
    echoTwoPadded m V echoPlus = echoPlusOut (echoTwo m V) :=
  echoTwoPadded_eq m hv _

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
