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

public import Papers.quantum_learning_and_measurement.OrderGreen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Taking coordinatewise absolute values preserves a nonnegative image
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {n : Type} [Fintype n] {H : Matrix n n ℝ}

theorem abs_drop (z : ∀ i j, i ≠ j → H i j ≤ 0) (v : n → ℝ) :
    |v| ⬝ᵥ H *ᵥ |v| ≤ v ⬝ᵥ H *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.abs_apply]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases ij : i = j
  · subst j
    rw [mul_left_comm, mul_left_comm (v i), ← sq, ← sq, sq_abs]
  rw [mul_left_comm, mul_left_comm (v i), ← abs_mul]
  exact mul_le_mul_of_nonpos_left (le_abs_self _) (z i j ij)

theorem abs_source (p : H.PosSemidef) (z : ∀ i j, i ≠ j → H i j ≤ 0)
    {v : n → ℝ} (h : 0 ≤ H *ᵥ v) : H *ᵥ |v| = H *ᵥ v := by
  let w := |v| - v
  have e : w ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, p.isHermitian.isSymm.eq, dotProduct_comm]
  have hw : 0 ≤ w ⬝ᵥ H *ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (le_abs_self _)) (h i)
  have hw' := p.dotProduct_mulVec_nonneg w
  rw [star_trivial] at hw'
  have l := abs_drop z v
  rw [show |v| = w + v by simp [w], mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add] at l
  have g : H *ᵥ w = 0 := p.dotProduct_mulVec_zero_iff.mp (by
    rw [star_trivial]
    linarith only [hw,hw',e,l])
  exact sub_eq_zero.mp ((mulVec_sub H |v| v).symm.trans g)

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
