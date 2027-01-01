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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset
open scoped Kronecker

/-!
# A swap contraction for learning interactive quantum processes

R can be the complex numbers. The types I, H and C index the virtual
register, a specimen, and a sign register respectively. The isometric
embedding J and the weight L in the manuscript give X = L J,
W = J† L and U = L⁻¹ J. Only W U = 1 is needed in this identity.

The two summation indices on a swap are the indices of its two matrix units.
The virtual trace of P K₁ K₂ is written as a finite sum of block products.
-/

namespace QuantumLearning.Exchange

variable {R I H C : Type*} [CommSemiring R]
  [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype C] [DecidableEq C]

private lemma expand_row (P : Matrix I I R) (a b : I) :
    Matrix.single a b 1 * P = ∑ c, P b c • Matrix.single a c 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  by_cases h : a = i
  · simp [h, mul_ite]
  · simp [h]

omit [DecidableEq I] in
private lemma kron_sum {A B E F : Type*} (M : I → Matrix A B R) (N : Matrix E F R) :
    (∑ a, M a) ⊗ₖ N = ∑ a, M a ⊗ₖ N := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [DecidableEq I] in
private lemma sum_kron {A B E F : Type*} (M : Matrix A B R) (N : I → Matrix E F R) :
    M ⊗ₖ (∑ a, N a) = ∑ a, M ⊗ₖ N a := by
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

variable (X U : Matrix H (C × I) R) (W : Matrix (C × I) H R)
  (Z : Matrix C C R) (P : Matrix I I R)

/-- Transport a signed matrix unit to the specimen. -/
def entry (a b : I) : Matrix H H R :=
  X * (Z ⊗ₖ Matrix.single a b 1) * W

/-- Transport the virtual matrix P with identity on the sign register. -/
def transfer : Matrix H H R :=
  U * ((1 : Matrix C C R) ⊗ₖ P) * W

omit [DecidableEq H] in
theorem right_action (h : W * U = 1) (a b : I) :
    entry X W Z a b * transfer U W P =
      ∑ c, P b c • entry X W Z a c := by
  unfold entry transfer
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ W U, h, Matrix.mul_one, Matrix.mul_assoc X,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, expand_row, sum_kron]
  simp only [Matrix.kronecker_smul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.sum_mul, Matrix.smul_mul]

/-- Sum tensor products of transported units with opposite index order. -/
def exchange : Matrix (H × H) (H × H) R :=
  ∑ a, ∑ b, (entry X W Z a b) ⊗ₖ (entry X W Z b a)

/-- Act by the reversed unit on the first specimen only. -/
def firstBlock (a b : I) : Matrix (H × H) (H × H) R :=
  entry X W Z b a ⊗ₖ (1 : Matrix H H R)

/-- Act by the reversed unit on the second specimen only. -/
def secondBlock (a b : I) : Matrix (H × H) (H × H) R :=
  (1 : Matrix H H R) ⊗ₖ entry X W Z b a

/-- Virtual partial trace of P K₁ K₂. The projection P may in fact be arbitrary. -/
def contract : Matrix (H × H) (H × H) R :=
  ∑ a, ∑ b, ∑ c, P b c • (firstBlock X W Z c a * secondBlock X W Z a b)

theorem exchange_identity (h : W * U = 1) :
    contract X W Z P =
    exchange X W Z * ((transfer U W P) ⊗ₖ (1 : Matrix H H R)) := by
  unfold contract firstBlock secondBlock exchange
  simp only [Matrix.sum_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, right_action X U W Z P h, kron_sum, Matrix.smul_kronecker]

/-- The outer matrix indices refer to the virtual register, so the trace
    on the left is the partial trace. The blocks still act on two specimens. -/
theorem partial_trace_identity (h : W * U = 1) :
    Matrix.trace
      (Matrix.of (fun b c => P b c • (1 : Matrix (H × H) (H × H) R)) *
        (Matrix.of (firstBlock X W Z) * Matrix.of (secondBlock X W Z))) =
      exchange X W Z * (transfer U W P ⊗ₖ (1 : Matrix H H R)) := by
  rw [← exchange_identity X U W Z P h]
  simp only [contract, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.of_apply, Finset.mul_sum, smul_mul_assoc, one_mul]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end QuantumLearning.Exchange

end Papers.quantum_learning_and_measurement
