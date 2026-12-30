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

public import Papers.quantum_learning_and_measurement.BlockAlgebra
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rectangular tensor powers on words

The two matrix index sets may be different.  In particular a matrix with
few columns gives a positive block effect by taking its tensor power
and then multiplying by its adjoint.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D E L : Type*} {t : ℕ}

/-- `copies` is given by `Matrix.of fun i j => ∏ k, X (i k) (j k)`. -/
def copies (t : ℕ) (X : Matrix D L ℂ) : Matrix (Fin t → D) (Fin t → L) ℂ :=
  Matrix.of fun i j => ∏ k, X (i k) (j k)

theorem copies_apply (t : ℕ) (X : Matrix D L ℂ) (i : Fin t → D) (j : Fin t → L) :
    copies t X i j = ∏ k, X (i k) (j k) := rfl

theorem copies_mul [Fintype E] (t : ℕ) (X : Matrix D E ℂ) (Y : Matrix E L ℂ) :
    copies t (X * Y) = copies t X * copies t Y := by
  ext i j
  simp only [copies_apply, Matrix.mul_apply]
  exact Fintype.prod_sum (fun k (a : E) => X (i k) a * Y a (j k)) |>.trans
    (sum_congr rfl fun _ _ => prod_mul_distrib)

theorem copies_star (t : ℕ) (X : Matrix D L ℂ) :
    copies t Xᴴ = (copies t X)ᴴ := by
  ext i j
  simp only [copies_apply, conjTranspose_apply, Complex.star_def, map_prod]

theorem copies_diagonal [DecidableEq D] (t : ℕ) (x : D → ℂ) :
    copies t (diagonal x) = diagonal (fun i => ∏ k, x (i k)) := by
  ext i j
  simp only [copies_apply, diagonal_apply, prod_ite_zero, mem_univ, forall_true_left,
    funext_iff (f := i) (g := j)]

@[simp] theorem copies_one [DecidableEq D] (t : ℕ) :
    copies t (1 : Mat D) = 1 := by
  simpa only [diagonal_one, prod_const_one] using copies_diagonal t (fun _ : D => 1)

theorem copies_trace [Fintype D] (t : ℕ) (X : Mat D) :
    Matrix.trace (copies t X) = Matrix.trace X ^ t := by
  classical
  simp only [Matrix.trace, diag_apply, copies_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (a : D) => X a a), prod_const, card_univ,
    Fintype.card_fin]

theorem copies_nonneg [Finite D] (t : ℕ) {X : Mat D} (hx : 0 ≤ X) :
    0 ≤ copies t X := by
  classical
  let _ := Fintype.ofFinite D
  have h := (CFC.sqrt_nonneg X).isSelfAdjoint.isHermitian.eq
  have he : X = CFC.sqrt X * (CFC.sqrt X)ᴴ := by rw [h, CFC.sqrt_mul_sqrt_self _ hx]
  rw [he, copies_mul, copies_star]
  exact (posSemidef_self_mul_conjTranspose _).nonneg

theorem copies_unitary [Fintype D] [DecidableEq D] (t : ℕ) {U : Mat D}
    (hu : star U * U = 1) : star (copies t U) * copies t U = 1 := by
  rw [star_eq_conjTranspose, ← copies_star, ← copies_mul, ← star_eq_conjTranspose, hu,
    copies_one]

theorem continuous_copies (t : ℕ) :
    Continuous (copies t : Matrix D L ℂ → Matrix (Fin t → D) (Fin t → L) ℂ) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun X : Matrix D L ℂ => ∏ k, X (i k) (j k))
  exact continuous_finsetProd _ fun k _ => continuous_id.matrix_elem _ _


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
