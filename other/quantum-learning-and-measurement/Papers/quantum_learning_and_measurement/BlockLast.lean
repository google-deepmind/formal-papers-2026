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

public import Papers.quantum_learning_and_measurement.BlockModel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit split of the last output

The output index is B and the product of all other port indices is P. An
injection of two copies of F into B handles both even and odd output sizes.
The resulting signed perturbation is annihilated by tracing out B.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Last

variable {B F P : Type*} [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]
  [Fintype P] [DecidableEq P]

/-- `traceOut` is given by `Matrix.of fun a b => ∑ z, M (z, a) (z, b)`. -/
def traceOut (M : Mat (B × P)) : Mat P := Matrix.of fun a b => ∑ z, M (z, a) (z, b)

omit [Fintype P] [DecidableEq B] [DecidableEq P] in
theorem traceOut_add (M N : Mat (B × P)) :
    traceOut (M + N) = traceOut M + traceOut N := by
  ext
  simp [traceOut, sum_add_distrib]

omit [Fintype P] in
theorem traceOut_one :
    traceOut (1 : Mat (B × P)) = (Fintype.card B : ℂ) • (1 : Mat P) := by
  ext a b
  simp [traceOut, Matrix.one_apply, mul_ite]

theorem traceOut_entry (M : Mat (B × P)) (a b : P) :
    traceOut M a b = Matrix.trace (((1 : Mat B) ⊗ₖ e b a) * M) := by
  simp [traceOut, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, e, Matrix.single_apply, ite_mul, mul_ite, ite_and]

/-- `Z` is given by `diagonal fun z => if z then (-1 : ℂ) else 1`. -/
def Z : Mat Bool := diagonal fun z => if z then (-1 : ℂ) else 1

theorem Z_self : IsSelfAdjoint Z := by
  unfold IsSelfAdjoint Z
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext b
  cases b <;> simp

theorem Z_sq : Z * Z = 1 := by
  unfold Z
  rw [diagonal_mul_diagonal]
  have h : (fun z : Bool => (if z then (-1 : ℂ) else 1) * (if z then -1 else 1)) =
      (fun _ => 1) := by
    funext z
    cases z <;> simp
  rw [h, diagonal_one]

theorem Z_trace : Matrix.trace Z = 0 := by simp [Z, trace_diagonal]

variable (f : (Bool × F) ↪ B) (P)

/-- `index` is given by `(Equiv.prodAssoc Bool F P).symm.toEmbedding.trans (f.prodMap
(Function.Embedding.refl P))`. -/
def index : (Bool × F × P) ↪ (B × P) :=
  (Equiv.prodAssoc Bool F P).symm.toEmbedding.trans (f.prodMap (Function.Embedding.refl P))

/-- `J` is given by `(1 : Mat (B × P)).submatrix id (index P f)`. -/
def J : Matrix (B × P) (Bool × F × P) ℂ :=
  (1 : Mat (B × P)).submatrix id (index P f)

omit [Fintype F] in
theorem isometry : (J P f)ᴴ * J P f = 1 := by
  unfold J
  rw [conjTranspose_submatrix, conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
    Matrix.submatrix_one _ (index P f).injective]

variable {P}

omit [Fintype F] in
theorem compress (R : Mat P) :
    (J P f)ᴴ * ((1 : Mat B) ⊗ₖ R) * J P f =
      (1 : Mat Bool) ⊗ₖ ((1 : Mat F) ⊗ₖ R) := by
  ext ⟨u, i, a⟩ ⟨v, j, b⟩
  simp only [J, conjTranspose_submatrix, conjTranspose_one, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.one_apply, id_eq, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte]
  change (((1 : Mat B) ⊗ₖ R) (f (u, i), a) (f (v, j), b)) = _
  simp [kroneckerMap_apply, Matrix.one_apply, ite_and, ite_mul, mul_ite]
  split_ifs <;> rfl

variable (P)

/-- `split` is given by `Split.ofIsometry (J P f) (isometry P f) Z Z_self Z_sq`. -/
def split : Split (B × P) (F × P) :=
  Split.ofIsometry (J P f) (isometry P f) Z Z_self Z_sq

theorem doubles : (split P f).DoublesTrace :=
  Split.isometry_doubles _ _ _ _ _

variable {P}

theorem traceOut_signed (H : Mat (F × P)) : traceOut ((split P f).signed H) = 0 := by
  ext a b
  rw [traceOut_entry]
  change Matrix.trace (((1 : Mat B) ⊗ₖ e b a) * (J P f * (Z ⊗ₖ H) * (J P f)ᴴ)) = 0
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
    compress, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kronecker,
    Z_trace, zero_mul]

theorem valid (H : Mat (F × P)) (ha : Admissible H) :
    0 ≤ (split P f).base H ∧
      traceOut ((split P f).base H) = (Fintype.card B : ℂ) • (1 : Mat P) := by
  exact ⟨(split P f).base_nonneg ha,
    by rw [Split.base, traceOut_add, traceOut_signed, add_zero, traceOut_one]⟩

/-- The largest possible two-copy embedding. -/
abbrev Half (B : Type*) [Fintype B] := Fin (Fintype.card B / 2)

/-- `halves` has type `(Bool × Half B) ↪ B` in an explicit split of the last output. -/
def halves (B : Type*) [Fintype B] : (Bool × Half B) ↪ B :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega))

omit [DecidableEq B] [DecidableEq P] in
theorem dimension (P : Type*) [Fintype P] (hb : 2 ≤ Fintype.card B) :
    Fintype.card (B × P) ≤ 3 * Fintype.card (Half B × P) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

omit [DecidableEq B] in
theorem coordinates (P : Type*) [Fintype P] (hb : 2 ≤ Fintype.card B) :
    Fintype.card (B × P) ^ 2 ≤ 9 * Fintype.card ((Half B × P) × (Half B × P)) := by
  have hd := Nat.pow_le_pow_left (dimension P hb) 2
  rw [mul_pow] at hd
  rw [Fintype.card_prod (Half B × P), ← sq]
  exact hd

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
