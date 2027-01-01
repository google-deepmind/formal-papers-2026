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

public import Papers.quantum_learning_and_measurement.ResetBridgeDiamondChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pure input reproduces every one-slot tester compression
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open Phase Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset.Testing

namespace Diamond

open QuantumLearning.Block.Lower

universe u v w

open QuantumLearning.Block.Last (channel channel_tp)
open scoped Kronecker

variable {A B : Type} [Fintype A] [Fintype B]
  {R : Type u} {e : Type v} [Fintype e] {f : Type w} [Fintype f]
  {P X Q : Mat (B × A)} {U Z W : Mat (A × R)}

open QuantumLearning.CombFactor hiding traceNorm

open _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory (choiKet choiOp fold_kets)
variable [DecidableEq B] [DecidableEq A]


/-- `pull` is given by `Real.sqrt (Fintype.card B : ℝ)⁻¹ • carry B L`. -/
def pull (B : Type) [Fintype B] [DecidableEq B] (L : Mat A) : Mat (B × A) :=
  Real.sqrt (Fintype.card B : ℝ)⁻¹ • carry B L

omit [DecidableEq A] in
lemma square_scale (L : Mat A) :
    (pull B L)ᴴ * pull B L = carry B ((Fintype.card B : ℂ)⁻¹ • (Lᴴ * L)) := by
  rw [pull,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,Real.sq_sqrt (by positivity),carry_adjoint,carry_mul,
    carry_smul,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.coe_smul]

omit [DecidableEq A] in
lemma pull_sandwich (L : Mat A) (X : Mat (B × A)) :
    pull B L * X * (pull B L)ᴴ =
      (Fintype.card B : ℂ)⁻¹ • (carry B L * X * (carry B L)ᴴ) := by
  rw [pull,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,Real.sq_sqrt (by positivity),
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.coe_smul]

omit [DecidableEq A] in
lemma pure_output (L : Mat A) (X : Mat (B × A)) :
    channel X (choiOp Lᵀ) = pull B L * X * (pull B L)ᴴ := by
  rw [pull_sandwich]
  ext i j
  simp only [channel, choiOp, vecMulVec, choiKet, transpose_apply, Pi.star_apply,
    RCLike.star_def, of_apply, carry, Matrix.smul_apply, Matrix.mul_apply,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, conjTranspose_apply, star_ite, star_zero, mul_ite, Finset.sum_mul, mul_zero,
    smul_eq_mul, mul_eq_mul_left_iff, inv_eq_zero, Nat.cast_eq_zero]
  left
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [DecidableEq A] in
lemma pure_trace (L : Mat A) : (choiOp Lᵀ).trace = (Lᴴ * L).trace := by
  simp only [choiOp,choiKet,trace,diag_apply,vecMulVec,Pi.star_apply,transpose_apply,
    Fintype.sum_prod_type,Matrix.mul_apply,conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Nonempty B]

theorem purification {F : Mat (B × A)} (hf : tester (space B A) F) :
    ∃ L : Mat A, (choiOp Lᵀ).trace = 1 ∧ (pull B L)ᴴ * pull B L = F := by
  let L := CFC.sqrt (traceOut F)
  have he : Lᴴ * L = traceOut F := by
    rw [show L = CFC.sqrt (traceOut F) from rfl,root,
      CFC.sqrt_mul_sqrt_self _ (foldPSD hf.1).nonneg]
  exact ⟨L,by rw [pure_trace,he,foldTrace,hf.trace],
    by rw [square_scale,he,← normalization hf]⟩

variable [Nonempty A]

theorem pure_attains (hx : X.IsHermitian) :
    ∃ x : A × A → ℂ, (vecMulVec x (star x)).trace = 1 ∧
      traceNorm (channel X (vecMulVec x (star x))) = support (space B A) X := by
  obtain ⟨F,hf,he⟩ := (tester_maximum (proper B A) hx).1
  obtain ⟨L,ht,hl⟩ := purification hf
  refine ⟨choiKet Lᵀ,ht,?_⟩
  change traceNorm (channel X (choiOp Lᵀ)) = _
  rw [pure_output,output_invariant _ hx,hl,he]

end Diamond
end QuantumLearning.Reset.Testing

end

end Papers.quantum_learning_and_measurement
