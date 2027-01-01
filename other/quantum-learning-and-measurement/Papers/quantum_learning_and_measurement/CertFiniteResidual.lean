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

public import Papers.quantum_learning_and_measurement.CertFiniteExact
public import Papers.quantum_learning_and_measurement.ResetBridgeDiamondEcho
public import Papers.quantum_learning_and_measurement.EchoDistance
public import Papers.quantum_learning_and_measurement.CertTrace
public import Papers.quantum_learning_and_measurement.UnitAmpChoi

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rejection of a pure state is unchanged by subtracting any scalar from a Kraus operator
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

omit [DecidableEq D] in
theorem project_outer (x : D → ℂ) (ht : (vecMulVec x (star x)).trace = 1) :
    vecMulVec x (star x) * vecMulVec x (star x) = vecMulVec x (star x) := by
  rw [trace_vecMulVec,dotProduct_comm] at ht
  rw [vecMulVec_mul_vecMulVec,ht,one_smul]

theorem remove_scalar (A : Mat D) (hX : X * X = X) (c : ℂ) :
    rp (1-X) ((A-c • 1) * X * (A-c • 1)ᴴ) = rp (1-X) (A * X * Aᴴ) := by
  have h : (1-X)*((A-c • 1)*X) = (1-X)*(A*X) := by
    rw [Matrix.sub_mul A,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.sub_mul 1 X X,Matrix.one_mul,hX,sub_self,smul_zero,sub_zero]
  have he : ((1-X)*(A*X)).trace = 0 := by
    rw [trace_mul_cycle',← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hX, sub_self,
      Matrix.zero_mul,trace_zero]
  change (((1-X) * ((A-c • 1)*X*(A-c • 1)ᴴ)).trace).re = _
  rw [← Matrix.mul_assoc,h,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,he,smul_zero,
    sub_zero,Matrix.mul_assoc]
  rfl

theorem project_at_most (hp : X.PosSemidef) (hy : Y.PosSemidef) :
    rp (1-X) Y ≤ Y.trace.re := by
  have h := rp_nonneg hp hy
  unfold rp at *
  rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
  exact sub_le_self _ h

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
