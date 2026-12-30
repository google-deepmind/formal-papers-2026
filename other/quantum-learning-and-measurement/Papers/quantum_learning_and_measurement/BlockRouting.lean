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

public import Papers.quantum_learning_and_measurement.BlockLaboratory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Register routing and local instruments

A permutation of a finite register is an allowed deterministic node.
A tester's operation on its own memory is extended by the identity on all
private registers. These are the elementary simulation rules for ports.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {M N T : Type u} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype T] [DecidableEq T] {G : Type u} {Ω : Type*} [Fintype G]

/-- `route` is given by `Matrix.reindex f f ρ`. -/
def route (f : M ≃ N) (ρ : Mat M) : Mat N := Matrix.reindex f f ρ

/-- `perm` is given by `(1 : Mat M).submatrix f.symm id`. -/
def perm (f : M ≃ N) : Matrix N M ℂ := (1 : Mat M).submatrix f.symm id

omit [Fintype M] [Fintype N] [DecidableEq N] in
theorem perm_entry (f : M ≃ N) (i : N) (j : M) :
    perm f i j = if f.symm i = j then 1 else 0 := by
  rw [perm, submatrix_apply, id_eq, Matrix.one_apply]

omit [DecidableEq N] in
omit [Fintype M] in
theorem perm_iso [Finite M] (f : M ≃ N) : (perm f)ᴴ * perm f = 1 := by
  let _ := Fintype.ofFinite M
  unfold perm
  rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, one_mul]
  rfl

omit [Fintype N] [DecidableEq N] in
theorem permute (f : M ≃ N) (ρ : Mat M) :
    perm f * ρ * (perm f)ᴴ = route f ρ := by
  ext i j
  simp only [route, reindex_apply, submatrix_apply, Matrix.mul_apply,
    conjTranspose_apply, perm_entry, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]

/-- `onRight` is given by `(1 : Mat T) ⊗ₖ K`. -/
def onRight (T : Type u) [DecidableEq T] (K : Matrix N M ℂ) : Matrix (T × N) (T × M) ℂ :=
  (1 : Mat T) ⊗ₖ K

omit [Fintype T] [Fintype M] [DecidableEq M] in
theorem onRight_sum (s : Finset Ω) (F : Ω → Mat M) :
    (∑ y ∈ s, onRight T (F y)) = onRight T (∑ y ∈ s, F y) := by
  ext i j
  simp only [onRight, Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

omit [Fintype T] [Fintype M] [DecidableEq M] in
theorem onRight_pos {F : Mat M} (hf : 0 ≤ F) : 0 ≤ onRight T F :=
  ((Matrix.PosSemidef.one (n := T)).kronecker (Matrix.nonneg_iff_posSemidef.mp hf)).nonneg

omit [Fintype T] [Fintype M] in
theorem onRight_complete (s : Finset Ω) {F : Ω → Mat M} (ht : ∑ y ∈ s, F y = 1) :
    (∑ y ∈ s, onRight T (F y)) = 1 := by
  rw [onRight_sum, ht, onRight, one_kronecker_one]

omit [Fintype M] [DecidableEq N] in
theorem onRight_kraus {n : ℕ} {K : Fin n → G → Matrix N M ℂ}
    (ht : ∑ b, ∑ g, (K b g)ᴴ * K b g = 1) :
    (∑ b, ∑ g, (onRight T (K b g))ᴴ * onRight T (K b g)) = 1 := by
  have he (b : Fin n) (g : G) :
      (onRight T (K b g))ᴴ * onRight T (K b g) = onRight T ((K b g)ᴴ * K b g) := by
    rw [onRight, onRight, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_one, one_mul]
  simp only [he, onRight_sum, ht]
  exact one_kronecker_one

variable {B P : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {r k : ℕ}

namespace Laboratory

theorem routing {ρ : Mat (B × P) → Mat M} (f : M ≃ N)
    (next : Laboratory r p c k E (fun X => route f (ρ X))) :
    Laboratory r p c k E ρ := by
  apply isometry (perm f) (perm_iso f)
  simpa only [permute] using next

theorem local_branch {ρ : Mat (B × P) → Mat (T × M)} {n : ℕ}
    (label : Ω → Fin n) (K : Fin n → G → Matrix N M ℂ)
    (ht : ∑ b, ∑ g, (K b g)ᴴ * K b g = 1)
    (next : ∀ b, Laboratory r p c k (E.filter fun y => label y = b)
      (fun X => instrument (fun g => onRight T (K b g)) (ρ X))) :
    Laboratory r p c k E ρ :=
  .branch label (fun b g => onRight T (K b g)) (onRight_kraus ht) next

end Laboratory
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
