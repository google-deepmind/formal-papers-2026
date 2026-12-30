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

public import Papers.quantum_learning_and_measurement.StopBridgeContractions
public import Papers.quantum_learning_and_measurement.EchoDrift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

/-- `recover` is given by `column x * channelResetRow () P i`. -/
def recover (x : Ket B) (P : Mat A) (i : A) :=
  column x * channelResetRow () P i

/-- `restored` in the companion construction. -/
def restored (C : Matrix B A ℂ) (x : Ket B) (P : Mat A) : Option A → Matrix B A ℂ
  | none => C
  | some i => recover x P i

variable {x : Ket B} {C : Matrix B A ℂ} {P : Mat A}

omit [DecidableEq A] [DecidableEq B] in
lemma recover_gram (hx : ‖x‖ = 1) (P : Mat A) :
    ∑ i, (recover x P i)ᴴ * recover x P i = Pᴴ * P := by
  simp only [recover,Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (column x)ᴴ, column_isometry hx, Matrix.one_mul]
  exact channelResetRow_gram () P

omit [DecidableEq B] in
theorem restored_complete (hx : ‖x‖ = 1) (hp : Cᴴ * C + Pᴴ * P = 1) :
    ∑ i, (restored C x P i)ᴴ * restored C x P i = 1 := by
  simp only [Fintype.sum_option,restored,recover_gram hx,hp]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem recover_map (x : Ket B) (P : Mat A) (X : Mat A) :
    channelMap (recover x P) X = (P * X * Pᴴ).trace • outerKet x := by
  ext i j
  simp only [channelMap,recover,column,channelResetRow,Matrix.trace,Matrix.diag_apply,
    Matrix.sum_apply,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,ite_true,
    Fintype.sum_unique,outerKet,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,
    smul_eq_mul,star_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq B] in
theorem restored_map (hp : Cᴴ * C + Pᴴ * P = 1) (x : Ket B) (X : Mat A) :
    channelMap (restored C x P) X =
      C * X * Cᴴ + ((1 - Cᴴ * C) * X).trace • outerKet x := by
  rw [channelMap,Fintype.sum_option]
  change C * X * Cᴴ + channelMap (recover x P) X = _
  rw [recover_map,Matrix.trace_mul_cycle,show 1 - Cᴴ * C = Pᴴ * P by
    rw [← hp]; abel]

omit [DecidableEq B] in
theorem restored_pure (hp : Cᴴ * C + Pᴴ * P = 1) (x : Ket B) {y : Ket A} (hy : ‖y‖ = 1) :
    channelMap (restored C x P) (outerKet y) = resetState (act C y) x := by
  have he : C * outerKet y * Cᴴ = outerKet (act C y) := by
    rw [outerKet,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
    rfl
  rw [restored_map hp,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,
    ← Matrix.trace_mul_cycle C (outerKet y),he,outer_normal,outer_normal,hy,resetState]
  ext i j
  simp [Complex.real_smul]

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
