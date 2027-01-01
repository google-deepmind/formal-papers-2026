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

public import Papers.quantum_learning_and_measurement.CertFiniteImprovement

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent Bell tests, all accuracies, and the zero error endpoint
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem repeat_bound {f a : ℝ} (hf : 0 ≤ f) (ha : a ≤ 1 - f) (n : ℕ) :
    f^n ≤ Real.exp (-(n*a)) := by
  rw [← mul_neg,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hf ((le_sub_comm.mp ha).trans (Real.one_sub_le_exp_neg a)) _

theorem all_trials [Nonempty D] {C : Mat (D × D)} (hc : Channel C)
    {ε : ℝ} (hε : 0 < ε) (hp : ε ≤ echoHalfDiamond C (choiOp 1)) (n : ℕ) :
    accepts C ^ n ≤ Real.exp (-(n*(ε^2 / Fintype.card D))) :=
  repeat_bound (acceptance_nonneg hc) (bell_promise hc hε hp) n

theorem exact_trials (hd : Fintype.card D = 2) (ha : Aᴴ * A = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ε ≤ echoHalfDiamond (choiOp A) (choiOp 1)) (n : ℕ) :
    accepts (choiOp A)^n ≤ (1-ε^2)^n := by
  apply pow_le_pow_left₀ (acceptance_nonneg (unitary_channel _ ha))
  rw [exact_promise ha hd]
  exact sub_le_sub_left (pow_le_pow_left₀ hε hp 2) _

theorem zero_error (hd : Fintype.card D = 2) (ha : Aᴴ * A = 1)
    (hp : 1 ≤ echoHalfDiamond (choiOp A) (choiOp 1)) :
    accepts (choiOp A) = 0 := by
  have he := exact_trials hd ha zero_le_one hp 1
  rw [pow_one,one_pow,sub_self,pow_one] at he
  exact le_antisymm he (acceptance_nonneg (unitary_channel _ ha))

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
