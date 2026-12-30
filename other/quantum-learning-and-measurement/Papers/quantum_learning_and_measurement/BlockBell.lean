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

public import Papers.quantum_learning_and_measurement.BlockChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalized Choi experiment and private flags

A normalized Bell input yields X/D for the last-output channel. The same
entry calculation realizes every effect M as a private branch by measuring
its transpose on a purifying register.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Last

variable {A B P R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

/-- `invCard` is given by `(Fintype.card A : ℂ)⁻¹`. -/
def invCard (A : Type*) [Fintype A] : ℂ := (Fintype.card A : ℂ)⁻¹

theorem invCard_prod (A B : Type*) [Fintype A] [Fintype B] :
    invCard (A × B) = invCard A * invCard B := by
  rw [invCard, invCard, invCard, Fintype.card_prod, Nat.cast_mul, mul_inv]

theorem invCard_nonneg (A : Type*) [Fintype A] : 0 ≤ invCard A := by
  rw [invCard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
  simp [inv_nonneg]

/-- `equalVec` is given by `if i.1 = i.2 then 1 else 0`. -/
def equalVec (A : Type*) [DecidableEq A] (i : A × A) : ℂ := if i.1 = i.2 then 1 else 0

/-- `bell` is given by `invCard A • vecMulVec (equalVec A) (star (equalVec A))`. -/
def bell (A : Type*) [Fintype A] [DecidableEq A] : Mat (A × A) :=
  invCard A • vecMulVec (equalVec A) (star (equalVec A))

/-- `normalized` is given by `invCard A • X`. -/
def normalized (X : Mat A) : Mat A := invCard A • X

theorem bell_entry (a b c d : A) :
    bell A (a, b) (c, d) = if a = b then (if c = d then invCard A else 0) else 0 := by
  simp [bell, Matrix.smul_apply, vecMulVec_apply, equalVec, mul_ite]
  split_ifs <;> rfl

theorem bell_positive (A : Type*) [Fintype A] [DecidableEq A] : 0 ≤ bell A :=
  ((Matrix.posSemidef_vecMulVec_self_star (equalVec A)).smul (invCard_nonneg A)).nonneg

theorem bell_trace (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] :
    Matrix.trace (bell A) = 1 := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply, bell_entry]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte,
    sum_const, card_univ, nsmul_eq_mul, invCard]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

omit [DecidableEq B] in
theorem bell_output (X : Mat (B × P)) : channel X (bell P) = normalized X := by
  ext i j
  simp only [channel, of_apply, bell_entry, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, sum_ite_irrel, sum_const_zero, normalized, Matrix.smul_apply, smul_eq_mul,
    invCard, Fintype.card_prod, Nat.cast_mul, mul_inv]
  ring

/-- Partial contraction on the second half of a bipartite state. -/
def conditionOn (ρ : Mat (P × R)) (F : Mat R) : Mat P :=
  Matrix.of fun a b => ∑ r, ∑ s, ρ (a, r) (b, s) * F s r

theorem private_branch (M : Mat P) : conditionOn (bell P) Mᵀ = normalized M := by
  ext a b
  simp only [conditionOn, of_apply, bell_entry, transpose_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte, sum_ite_irrel, sum_const_zero,
    normalized, Matrix.smul_apply, smul_eq_mul]

/-- The effect really can be part of a binary measurement. -/
theorem private_flag (M : Mat P) (hm : 0 ≤ M) (hm' : M ≤ 1) :
    0 ≤ Mᵀ ∧ 0 ≤ 1 - Mᵀ ∧ conditionOn (bell P) Mᵀ = normalized M ∧
      conditionOn (bell P) (1 - Mᵀ) = normalized (1 - M) := by
  have he : (1 - M)ᵀ = 1 - Mᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
  rw [← he]
  exact ⟨(Matrix.nonneg_iff_posSemidef.mp hm).transpose.nonneg,
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hm')).transpose.nonneg,
    private_branch _, private_branch _⟩

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
