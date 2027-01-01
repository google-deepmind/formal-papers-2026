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

public import Papers.quantum_learning_and_measurement.CertFinitePure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bell tests in unscaled Choi coordinates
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

open QuantumLearning.CombFactor (foldTrace traceOut)
/-- `bell` is given by `(Fintype.card D : ℂ)⁻¹ • choiOp A`. -/
def bell (A : Mat D) := (Fintype.card D : ℂ)⁻¹ • choiOp A

omit [DecidableEq D] in
theorem ket_pair (A X : Mat D) :
    star (choiKet A) ⬝ᵥ choiKet X = (Aᴴ*X).trace := by
  classical
  rw [← trace_transpose,← fold_kets,foldTrace,trace_vecMulVec,dotProduct_comm]

omit [DecidableEq D] in
theorem bell_psd (A : Mat D) : (bell A).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by positivity)

omit [DecidableEq D] in
theorem bell_product (A X : Mat D) :
    bell A * bell X = ((Aᴴ*X).trace / (Fintype.card D : ℂ)) •
      ((Fintype.card D : ℂ)⁻¹ • vecMulVec (choiKet A) (star (choiKet X))) := by
  classical
  rw [bell,bell,Matrix.smul_mul,Matrix.mul_smul,choiOp,choiOp,vecMulVec_mul_vecMulVec,
    vecMulVec_smul,ket_pair,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

variable [Nonempty D]

theorem bell_trace (ha : Aᴴ * A = 1) : (bell A).trace = 1 := by
  rw [bell,trace_smul,choiOp,trace_vecMulVec,dotProduct_comm,ket_pair,ha,trace_one,
    smul_eq_mul,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]

theorem bell_idem (ha : Aᴴ * A = 1) : bell A * bell A = bell A := by
  rw [bell_product,ha,trace_one,div_self (by exact_mod_cast Fintype.card_ne_zero),one_smul]
  rfl

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
