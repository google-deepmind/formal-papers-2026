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

public import Papers.quantum_learning_and_measurement.CertFiniteBell

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two Bell output projections and their common transition probability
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

/-- `transition` is given by `‖(Aᴴ * X).trace / (Fintype.card D : ℂ)‖^2`. -/
def transition (A X : Mat D) := ‖(Aᴴ * X).trace / (Fintype.card D : ℂ)‖^2

omit [DecidableEq D] in
theorem transfer_conj (A X : Mat D) :
    (Xᴴ * A).trace / (Fintype.card D : ℂ) =
     conj ((Aᴴ * X).trace / (Fintype.card D : ℂ)) := by
  rw [map_div₀,map_natCast,← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose]

omit [DecidableEq D] in
theorem transfer_symm (A X : Mat D) : transition X A = transition A X := by
  rw [transition,transition,transfer_conj,Complex.norm_conj]

omit [DecidableEq D] in
theorem bell_overlap (A X : Mat D) : (bell A * bell X).trace = ↑(transition A X) := by
  classical
  rw [bell_product,trace_smul,trace_smul,trace_vecMulVec,dotProduct_comm,ket_pair,
    smul_eq_mul,smul_eq_mul,inv_mul_eq_div,transfer_conj A X,transition,Complex.ofReal_pow,
    Complex.mul_conj']

omit [DecidableEq D] in
theorem bell_sandwich (A X : Mat D) :
    bell A * bell X * bell A = (transition A X : ℂ) • bell A := by
  classical
  rw [bell_product,Matrix.smul_mul,Matrix.smul_mul,bell,Matrix.mul_smul,choiOp,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,ket_pair]
  simp only [smul_smul,transition,Complex.ofReal_pow,← Complex.mul_conj']
  rw [← transfer_conj]
  congr 1
  ring

theorem receive_bell (C : Mat (D × D)) :
    echoAmplified C (bell 1) = (Fintype.card D : ℂ)⁻¹ • C := by
  ext i j
  simp [echoAmplified, bell, choiOp, choiKet, Matrix.vecMulVec_apply, Matrix.one_apply, mul_comm]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
