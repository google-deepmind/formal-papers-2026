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

public import Papers.quantum_learning_and_measurement.CertFinitePass

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The complete coherence column, including contributions of arbitrary inputs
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

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)
variable {V : Matrix D J ℂ} {K : κ → Mat D} {r : Ket D}

variable {ρ : Mat (Lab J)} {o : Aux D → Lab J}

/-- `signal` is given by `ρ.toBlocks₂₁`. -/
def signal (ρ : Mat (Lab J)) : Col J := ρ.toBlocks₂₁

omit [DecidableEq D] [Fintype J] [DecidableEq J] in
theorem encoded (r : Ket D) (V : Matrix D J ℂ) (A : Mat D) :
    (encode r V)ᴴ * (flagged A * encode r V) =
      fromBlocks ((input r)ᴴ * (A * input r)) 0 0 (Vᴴ * (A * V)) := by
  simp only [encode,flagged,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]

omit [DecidableEq J] in
theorem block_column (A : Mat Unit) (B : Mat J) (ρ : Mat (Lab J)) (i : J) :
    (fromBlocks A 0 0 B * ρ * (fromBlocks A 0 0 B)ᴴ) (.inr i) (.inl ()) =
      conj (A () ()) * (B * signal ρ) i () := by
  conv_lhs => rw [← fromBlocks_toBlocks ρ]
  simp only [fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,fromBlocks_apply₂₁,signal]
  rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,Complex.star_def,mul_comm]

theorem column_law (K : κ → Mat D) (r : Ket D) (V : Matrix D J ℂ) (o : Aux D → Lab J)
    (ρ : Mat (Lab J)) :
    signal (oneCall K r V o ρ) = (Vᴴ * certAmplitude K 1 r * V) * signal ρ := by
  ext i j : 1
  cases j
  change oneCall K r V o ρ (.inr i) (.inl ()) = _
  rw [oneCall_off,certAmplitude,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul,Matrix.sum_apply]
  simp only [encoded,block_column,input_element,certOverlap,
    show act 1 r = r by simp [act],Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_assoc]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
