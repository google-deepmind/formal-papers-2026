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

public import Papers.quantum_learning_and_measurement.StopBridgeRectangular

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

/-- `applyWith` is given by `Matrix.of fun i j => ∑ p, ∑ q, C (i.1,p) (j.1,q) * X (p,i.2)
(q,j.2)`. -/
def applyWith (C : Mat (B × A)) (X : Mat (A × R)) : Mat (B × R) :=
  Matrix.of fun i j => ∑ p, ∑ q, C (i.1,p) (j.1,q) * X (p,i.2) (q,j.2)

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
lemma apply_vector (Y : Matrix B A ℂ) (X : Mat (A × R)) :
    applyWith (vectorChoi Y) X = channelTarget Y X := by
  ext i j
  simp only [channelTarget,channelTail,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Matrix.one_apply,applyWith,
    Matrix.of_apply,vectorChoi,Matrix.vecMulVec_apply,Pi.star_apply]
  simp only [RCLike.star_def, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
      ↓reduceIte, star_ite, star_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

omit [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq κ] in
theorem apply_operator (K : κ → Matrix B A ℂ) (X : Mat (A × R)) :
    applyWith (operator K) X = channelAmplify K X := by
  change _ = ∑ i, channelTarget (K i) X
  simp_rw [← apply_vector]
  ext i j
  simp only [operator,applyWith,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]
  simp_rw [show ∀ p, (∑ q, ∑ t, vectorChoi (K t) (i.1,p) (j.1,q) * X (p,i.2) (q,j.2)) =
      ∑ t, ∑ q, vectorChoi (K t) (i.1,p) (j.1,q) * X (p,i.2) (q,j.2) from
      fun _ => Finset.sum_comm]
  exact Finset.sum_comm

omit [DecidableEq A] [Fintype A] in
lemma omit_after (Y : Matrix (B × κ) A ℂ) (j : κ) :
    channelOmit j * Y = split Y j := by
  ext i k
  simp [channelOmit,split,Matrix.mul_apply,Matrix.one_apply]

omit [DecidableEq A] in
lemma apply_reduced (Y : Matrix (B × κ) A ℂ) (X : Mat (A × R)) :
    applyWith (reduced Y) X = channelDiscard (channelTarget Y X) := by
  have h : split Y = fun j => channelOmit j * Y := by funext j; rw [omit_after]
  rw [reduced,h,apply_operator]
  simp only [channelDiscard,channelAmplify,channelMap,channelTarget,channelTail]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ((channelOmit j * Y) ⊗ₖ (1 : Mat R)) =
      (channelOmit j ⊗ₖ (1 : Mat R)) * (Y ⊗ₖ (1 : Mat R)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [he,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] in
lemma apply_sub (C : Mat (B × A)) (X Y : Mat (A × R)) :
    applyWith C (X - Y) = applyWith C X - applyWith C Y := by
  ext i j
  simp [applyWith,mul_sub,Finset.sum_sub_distrib]

theorem Valid.contract {C : Mat (B × A)} (hc : Valid C) (X : Mat (A × R)) :
    traceNorm (applyWith C X) ≤ traceNorm X := by
  obtain ⟨κ,_,K,hK,rfl⟩ := hc
  rw [apply_operator]
  exact channelAmplify_contract hK X

lemma norm_nonneg' (X : Mat A) : 0 ≤ traceNorm X :=
  (Complex.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)).trace_nonneg).1

lemma norm_zero : traceNorm (0 : Mat A) = 0 := by
  simp [traceNorm]

lemma triangle (X Y Z : Mat A) :
    traceNorm (X - Z) ≤ traceNorm (X - Y) + traceNorm (Y - Z) := by
  have he : traceNorm (Z-Y) = traceNorm (Y-Z) := by
    rw [← neg_sub Y Z]
    simp only [traceNorm,CFC.abs_neg]
  rw [← he,show X - Z = X - Y - (Z - Y) by abel]
  exact channelTraceNorm_sub _ _

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
