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

public import Papers.quantum_learning_and_measurement.CertFiniteCoherence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Cross operators stay off diagonal through the flags, calls and discard space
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

/-- `wing` is given by `fromBlocks 0 0 Z 0`. -/
def wing (Z : Matrix D J ℂ) : Mat (J ⊕ D) := fromBlocks 0 0 Z 0

omit [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J] in
theorem wing_sum (f : κ → Matrix D J ℂ) :
    ∑ i, wing (f i) = wing (∑ i, f i) := by
  ext (a|a) (b|b) : 1 <;> simp [wing,Matrix.sum_apply]

omit [DecidableEq D] [DecidableEq J] in
theorem wing_map {P Q : Type} (M : Matrix P J ℂ) (N : Matrix Q D ℂ) (Z : Matrix D J ℂ) :
    fromBlocks M 0 0 N * wing Z * (fromBlocks M 0 0 N)ᴴ = wing (N * Z * Mᴴ) := by
  simp only [wing,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero]

omit [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J] in
theorem wing_diag (Z : Matrix D J ℂ) (i : J ⊕ D) : wing Z i i = 0 := by
  cases i <;> rfl

omit [Fintype J] [DecidableEq D] in
theorem zero_on_reset (o : J) (M : Mat D) (i : D) (h : (M * X * Mᴴ) i i = 0) :
    channelResetRow o M i * X * (channelResetRow o M i)ᴴ = 0 := by
  ext a b : 1
  by_cases ha : a = o
  · by_cases hb : b = o
    · simp only [Matrix.mul_apply] at h
      simpa [channelResetRow,Matrix.mul_apply,ha,hb] using h
    · simp [Matrix.mul_apply,channelResetRow,hb]
  · simp [Matrix.mul_apply,channelResetRow,ha]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
