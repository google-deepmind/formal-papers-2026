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

public import Papers.quantum_learning_and_measurement.StopBridgeSymmetricTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix QuantumLearning.CombFactor Finset Module
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Operations
open Phase.UnitaryMemory

variable {n a b e h k s d r : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
  [Fintype h] [DecidableEq h] [Fintype k] [DecidableEq k] [Fintype s] [DecidableEq s]
  [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
  {m p : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Option (Fin p) → Mat n}
namespace Queries

variable {H : Fin p → Mat n} {Θ Ψ : Operation n n} {X R : Mat n}

/-- `inverseTask` is given by `-LinearMap.id`. -/
def inverseTask (n : Type) : Operation n n := -LinearMap.id
/-- `conjugateTask` is given by `-transposeMap n`. -/
def conjugateTask (n : Type) : Operation n n := -transposeMap n

omit [Fintype n] [DecidableEq n] in
theorem inverse_preserves : Preserves (inverseTask n) := fun _ h => h.neg
omit [Fintype n] [DecidableEq n] in
theorem transpose_preserves : Preserves (transposeMap n) := fun _ h => h.transpose
omit [Fintype n] [DecidableEq n] in
theorem conjugate_preserves : Preserves (conjugateTask n) := fun _ h => h.transpose.neg

omit [Fintype n] in
theorem inverse_one : inverseTask n 1 = (-1 : ℂ) • (1 : Mat n) := by
  simp [inverseTask]

omit [Fintype n] in
theorem transpose_one : transposeMap n 1 = (1 : ℂ) • (1 : Mat n) := by
  simp [transpose_apply]

omit [Fintype n] in
theorem conjugate_one : conjugateTask n 1 = (-1 : ℂ) • (1 : Mat n) := by
  simp [conjugateTask,transpose_apply]

variable [Nonempty n]

theorem Full.inverse_lower (hf : Full H)
    (ht : Transforms m H (inverseTask n ∘ H)) : Fintype.card n ^ 2 - 1 ≤ m := by
  obtain ⟨_,R,_,_,_,hr,hp⟩ := hf.extension inverse_preserves inverse_one ht
  change (-bell n + Rᵀ ⊗ₖ (1 : Mat n)).PosSemidef at hp
  have h := test_positive maximally_entangled hp
  rw [Matrix.mul_add,Matrix.mul_neg,bell_square,trace_add,trace_neg,trace_smul,smul_eq_mul,
    bell_trace,bell_marginal,hr,sub_neg_eq_add] at h
  have hs := (Complex.nonneg_iff.mp h).1
  simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.one_re,mul_zero,sub_zero] at hs
  have h' : (Fintype.card n : ℝ) ^ 2 ≤ (m : ℝ) + 1 := by linarith
  exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast h')

theorem Full.transpose_lower (hf : Full H) (hs : 2 ≤ Fintype.card n)
    (ht : Transforms m H (transposeMap n ∘ H)) : Fintype.card n + 1 ≤ m := by
  obtain ⟨_,R,_,_,_,hr,hp⟩ := hf.extension transpose_preserves transpose_one ht
  change (flipOp n + Rᵀ ⊗ₖ (1 : Mat n)).PosSemidef at hp
  have h := test_positive antisymmetric hp
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,flip_square,trace_sub,trace_add,
    trace_add,flip_trace,flip_marginal,trace_kronecker,trace_transpose,trace_one,trace_one,
    Fintype.card_prod,hr,Nat.cast_mul] at h
  have hx := (Complex.nonneg_iff.mp h).1
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.one_re,mul_zero,sub_zero] at hx
  have hs' : 2 ≤ (Fintype.card n : ℝ) := by exact_mod_cast hs
  have h' : (Fintype.card n : ℝ) + 1 ≤ (m : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card n : ℝ) - 1 by linarith)
    linarith
  exact_mod_cast h'

theorem Full.conjugate_lower (hf : Full H)
    (ht : Transforms m H (conjugateTask n ∘ H)) : Fintype.card n - 1 ≤ m := by
  obtain ⟨_,R,_,_,_,hr,hp⟩ := hf.extension conjugate_preserves conjugate_one ht
  change (-flipOp n + Rᵀ ⊗ₖ (1 : Mat n)).PosSemidef at hp
  have h := test_positive symmetric hp
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_neg,flip_square,
    trace_add,trace_add,trace_add,trace_neg,trace_neg,flip_trace,flip_marginal,trace_kronecker,
    trace_transpose,trace_one,trace_one,Fintype.card_prod,hr,sub_neg_eq_add,Nat.cast_mul] at h
  have hx := (Complex.nonneg_iff.mp h).1
  simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.one_re,mul_zero,sub_zero] at hx
  have h' : (Fintype.card n : ℝ) ≤ (m : ℝ) + 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card n : ℝ) + 1 by positivity)
    linarith
  exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast h')

end Queries
end Phase.Operations
end

end Papers.quantum_learning_and_measurement
