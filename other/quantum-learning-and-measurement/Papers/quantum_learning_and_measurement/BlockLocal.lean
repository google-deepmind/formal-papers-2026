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

public import Papers.quantum_learning_and_measurement.BlockPortTree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Deterministic local operations

A recorded instrument can have just one possible outcome. In particular
the tester may use isometries, add ancillas and route its own wires while
leaving all private memories untouched.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N A T C R : Type u}
  [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]
  {Ω : Type v} {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {r k : ℕ}
  {root : Stage P PUnit.{u + 1}} {openNow : Pending P M} {ρ : Mat (B × P) → Mat (M × R)}

theorem PortTree.local_iso (V : Matrix N R ℂ) (hv : Vᴴ * V = 1)
    (next : PortTree root r p c openNow k E
      (fun X => onRight M V * ρ X * (onRight M V)ᴴ)) :
    PortTree root r p c openNow k E ρ := by
  apply PortTree.instrument (n := 1) (G := PUnit.{u+1}) (fun _ => 0) (fun _ _ => V)
  · simp [hv]
  intro b
  have hb : b = 0 := Subsingleton.elim _ _
  simpa [hb, Last.instrument] using next

omit [Fintype N] [Fintype M] [Fintype R] [DecidableEq N] in
theorem right_perm (e : R ≃ N) :
    onRight M (perm e) = perm (Equiv.prodCongr (Equiv.refl M) e) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [onRight, kroneckerMap_apply, perm_entry, Matrix.one_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply]
  split_ifs <;> simp_all

theorem PortTree.local_route (e : R ≃ N)
    (next : PortTree root r p c openNow k E
      (fun X => route (Equiv.prodCongr (Equiv.refl M) e) (ρ X))) :
    PortTree root r p c openNow k E ρ := by
  apply local_iso (perm e) (perm_iso e)
  simpa only [right_perm, permute] using next

omit [Fintype N] [DecidableEq N] in
/-- Conjugation by a matrix whose rows each select one input coordinate. -/
theorem weighted_selection (V : Matrix N M ℂ) (f : N → M) (d : N → ℂ)
    (h : ∀ i j, V i j = if f i = j then d i else 0) (X : Mat M) (i j : N) :
    (V * X * Vᴴ) i j = X (f i) (f j) * (d i * star (d j)) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, h, apply_ite star, star_zero,
    ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
