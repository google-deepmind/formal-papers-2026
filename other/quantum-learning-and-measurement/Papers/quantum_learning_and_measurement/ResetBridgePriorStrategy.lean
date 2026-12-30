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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorOperational

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}

theorem scale_trace {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (X : Mat D) :
    traceNorm X = Fintype.card D * traceNorm (normalized X) := by
  have he : normalized X = ((Fintype.card D : ℝ)⁻¹) • X := by
    rw [normalized,invCard,← Complex.coe_smul]
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [he,traceNorm_smul _ (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

/-- `tester` in the companion construction. -/
def tester (pre : Earlier T) (B A : Type)
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype A] [DecidableEq A] [Nonempty A] :
    Criterion (B × T × A) where
  gap X Y := pre.dist X Y / 2
  symm X Y := by rw [pre.dist_symm]
  triangle X Y Z := by linarith only [pre.dist_triangle X Y Z]
  cont X := (pre.dist_continuous X).div_const 2
  choi X Y hh := by
    rw [scale_trace]
    refine (mul_le_mul_of_nonneg_left (strategy_lower pre hh)
      (Nat.cast_nonneg (Fintype.card (B × T × A)))).trans_eq ?_
    rw [Earlier.dist]
    ring

theorem tester_le (pre : Earlier T) (X Y : Mat (B × T × A)) :
    (tester pre B A).gap X Y ≤ ‖X-Y‖/2 :=
  div_le_div_of_nonneg_right (pre.dist_le_op X Y) (by norm_num)

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
