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

public import Papers.quantum_learning_and_measurement.EchoChannelDefect
public import Papers.quantum_learning_and_measurement.EchoReset

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A fixed reset channel and its action beside a reference

The first Kraus operator is C. For each row of the complementary
factor D, take a second kind of Kraus operator with that single
nonzero row at a fixed output label. These branches prepare the same
output while acting on the reference only through the input correlations.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.UnitaryMemory

variable {k a h r ι : Type} [Fintype k] [DecidableEq k] [Fintype a] [DecidableEq a]
  [Fintype h] [Fintype ι]

/-- `channelMap` is given by `∑ i, R i * X * (R i)ᴴ`. -/
def channelMap (R : ι → Matrix h k ℂ) (X : Mat k) : Mat h := ∑ i, R i * X * (R i)ᴴ

lemma channelMap_trace {R : ι → Matrix h k ℂ} (hr : ∑ i, (R i)ᴴ * R i = 1) (X : Mat k) :
    (channelMap R X).trace = X.trace := by
  rw [channelMap, Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_cycle (R _) X]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hr, Matrix.one_mul]

omit [Fintype h] [DecidableEq k] in
lemma channelMap_positive (R : ι → Matrix h k ℂ) {X : Mat k} (hx : X.PosSemidef) :
    (channelMap R X).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => hx.mul_mul_conjTranspose_same (R i)

omit [Fintype h] [DecidableEq k] in
lemma channelMap_pure (R : ι → Matrix h k ℂ) (x : Ket k) :
    channelMap R (outerKet x) = ∑ i, outerKet (act (R i) x) := by
  simp only [channelMap, outerKet, act, WithLp.ofLp_toLp, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec]

omit [Fintype a] in
lemma channel_compose_complete {R : ι → Matrix h k ℂ} {A : Matrix k a ℂ}
    (hr : ∑ i, (R i)ᴴ * R i = 1) (ha : Aᴴ * A = 1) :
    ∑ i, (R i * A)ᴴ * (R i * A) = 1 := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (R _)ᴴ]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, hr, Matrix.one_mul, ha]

variable [Fintype r] [DecidableEq r]

omit [Fintype a] [DecidableEq a] in
lemma channelTail_gram (M : Matrix h a ℂ) :
    (channelTail (r := r) M)ᴴ * channelTail (r := r) M = channelTail (r := r) (Mᴴ * M) := by
  rw [channelTail, channelTail, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype a] [DecidableEq a] [Fintype h] [Fintype r] in
lemma channelTail_sum (R : ι → Matrix h a ℂ) :
    ∑ i, channelTail (r := r) (R i) = channelTail (r := r) (∑ i, R i) := by
  ext i j
  simp [channelTail, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype a] in
lemma channelTail_complete {R : ι → Matrix h a ℂ} (hr : ∑ i, (R i)ᴴ * R i = 1) :
    ∑ i, (channelTail (r := r) (R i))ᴴ * channelTail (r := r) (R i) = 1 := by
  simp only [channelTail_gram, channelTail_sum, hr]
  exact Matrix.one_kronecker_one

variable [DecidableEq h]

/-- `channelResetRow` is given by `Matrix.of fun y i => if y = o then D j i else 0`. -/
def channelResetRow (o : h) (D : Mat k) (j : k) : Matrix h k ℂ :=
  Matrix.of fun y i => if y = o then D j i else 0

/-- `channelDecoder` in A fixed reset channel and its action beside a reference. -/
def channelDecoder (o : h) (C : Matrix h k ℂ) (D : Mat k) : Option k → Matrix h k ℂ
  | none => C
  | some i => channelResetRow o D i

omit [DecidableEq k] in
lemma channelResetRow_gram (o : h) (D : Mat k) :
    ∑ i, (channelResetRow o D i)ᴴ * channelResetRow o D i = Dᴴ * D := by
  ext i j
  simp [channelResetRow, Matrix.sum_apply, Matrix.mul_apply]

theorem channelDecoder_complete {C : Matrix h k ℂ} {D : Mat k}
    (o : h) (hd : Cᴴ * C + Dᴴ * D = 1) :
    ∑ i, (channelDecoder o C D i)ᴴ * channelDecoder o C D i = 1 := by
  rw [Fintype.sum_option]
  exact (congrArg (Cᴴ * C + ·) (channelResetRow_gram o D)).trans hd


end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
