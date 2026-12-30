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

public import Papers.quantum_learning_and_measurement.BlockLocal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Supplying an independent Bell input

The tester can generate a fresh pair locally. It makes the first half
the next input and retains the second beside its existing memory.
This realizes the Choi experiment inside the port-tree semantics.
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
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype T] [DecidableEq T]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]
  {Ω : Type v} {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {r k : ℕ}
  {root : Stage P PUnit.{u + 1}} {openNow : Pending P M} {ρ : Mat (B × P) → Mat (M × R)}

/-- `feed` is given by `Matrix.of fun i j => if i.2.1 = j then amplitude A (i.1, i.2.2) else 0`.
-/
def feed (A R : Type u) [Fintype A] [DecidableEq A] [DecidableEq R] :
    Matrix (A × R × A) R ℂ :=
  Matrix.of fun i j => if i.2.1 = j then amplitude A (i.1, i.2.2) else 0

theorem feed_iso (A R : Type u) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype R] [DecidableEq R] :
    (feed A R)ᴴ * feed A R = 1 := by
  ext i j
  let F := fun w : R × A × A => if w.1 = i then
    (if w.1 = j then bell A w.2 w.2 else 0) else 0
  have h (k : A × R × A) : (feed A R)ᴴ i k * feed A R k j = F (swapHead A R A k) := by
    rw [conjTranspose_apply, feed, of_apply, of_apply]
    change _ = if k.2.1 = i then (if k.2.1 = j then
      bell A (k.1, k.2.2) (k.1, k.2.2) else 0) else 0
    rw [← amplitude_bell]
    split_ifs <;> simp [mul_comm]
  rw [Matrix.mul_apply, sum_congr rfl (fun k _ => h k), Equiv.sum_comp, Fintype.sum_prod_type]
  have h₀ : ∑ z, bell A z z = 1 := bell_trace A
  change ∑ w, ∑ z, (if w = i then (if w = j then bell A z z else 0) else 0) = _
  simp only [sum_ite_irrel, sum_const_zero, h₀, sum_ite_eq', mem_univ, ↓reduceIte, Matrix.one_apply]

/-- `supplied` is given by `onRight M (feed A R) * σ * (onRight M (feed A R))ᴴ`. -/
def supplied (A : Type u) [Fintype A] [DecidableEq A] (σ : Mat (M × R)) :
    Mat (M × A × R × A) :=
  onRight M (feed A R) * σ * (onRight M (feed A R))ᴴ

omit [Nonempty A] in
theorem supplied_entry (σ : Mat (M × R)) (i j : M × A × R × A) :
    supplied A σ i j = σ (i.1, i.2.2.1) (j.1, j.2.2.1) *
      bell A (i.2.1, i.2.2.2) (j.2.1, j.2.2.2) := by
  rw [← amplitude_bell]
  apply weighted_selection (onRight M (feed A R)) (fun z => (z.1, z.2.2.1))
    (fun z => amplitude A (z.2.1, z.2.2.2)) _ σ i j
  rintro ⟨m, a, x, b⟩ ⟨n, y⟩
  simp only [onRight, kroneckerMap_apply, Matrix.one_apply, feed, of_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem PortTree.supply (next : PortTree root r p c openNow k E (fun X => supplied A (ρ X))) :
    PortTree root r p c openNow k E ρ :=
  local_iso (feed A R) (feed_iso A R) next

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
