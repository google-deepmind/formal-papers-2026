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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseCurve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The Pauli Y logarithmic derivative with entangled pure input
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Pure
variable {R : Type} [Fintype R] (x : Q × R → ℂ)


omit [Fintype R] in
theorem slope_hermitian (v : ℝ) : (slope x v).IsHermitian := by
  rw [slope,derivative_blocks,Matrix.IsHermitian,conjTranspose_smul,
    Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,
    conjTranspose_sub,block_star,block_star,neg_smul,← smul_neg,neg_sub]

theorem product_diagonal (i j : Q) (h : i ≠ j) :
    block x i j * (block x 0 0 + block x 1 1) +
      (block x 0 0 + block x 1 1) * block x i j =
        ((population x 0 : ℂ) + population x 1) • block x i j := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) |
    simp [Matrix.mul_add,Matrix.add_mul,block_mul,add_smul,add_comm]

theorem slope_cross :
    (block x 1 0 - block x 0 1) * (block x 0 1 + block x 1 0) +
    (block x 0 1 + block x 1 0) * (block x 1 0 - block x 0 1) = 0 := by
  simp [Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,block_mul]
  abel

theorem slope_product (v : ℝ) (ht : (vecMulVec x (star x)).trace = 1) :
    slope x v * curve x v 0 + curve x v 0 * slope x v = slope x v := by
  have hp : (population x 0 : ℂ) + population x 1 = 1 := by
    rw [← Complex.ofReal_add,← populations,ht,Complex.one_re,Complex.ofReal_one]
  rw [slope,derivative_blocks,zero,nominal_blocks,Matrix.smul_mul,Matrix.mul_smul,← smul_add]
  congr 1
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,add_add_add_comm,
    ← smul_add,slope_cross,smul_zero,add_zero,Matrix.sub_mul,Matrix.mul_sub,
    sub_add_sub_comm,product_diagonal _ _ _ (by decide),product_diagonal _ _ _ (by decide),
    hp,one_smul,one_smul]

theorem slope_square (v : ℝ) :
    slope x v * slope x v =
      (v:ℂ)^2 • ((population x 0:ℂ) • block x 1 1 +
        (population x 1:ℂ) • block x 0 0) := by
  rw [slope,derivative_blocks,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← sq,mul_pow,Complex.I_sq,neg_one_mul,neg_smul,← smul_neg]
  simp [Matrix.sub_mul,Matrix.mul_sub,block_mul]

theorem slope_energy (v : ℝ) :
    2 * rp (slope x v) (slope x v) = 4 * v^2 * population x 0 * population x 1 := by
  rw [rp,slope_square,trace_smul,trace_add,trace_smul,trace_smul,
    block_trace,block_trace,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_pow,Complex.ofReal_re]
  ring

end Pure
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
