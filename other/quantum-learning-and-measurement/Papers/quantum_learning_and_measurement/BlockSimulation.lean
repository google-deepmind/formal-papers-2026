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
# Simulation of every finite port tree

A stronger laboratory receives all private registers. It can implement the
true tester by acting on only its own workspace, permuting the private
registers, and using the known earlier isometries for free. Each last
delivery invokes the unknown channel exactly once. This construction
preserves the entire transcript law and can only decrease charge.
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

theorem Laboratory.change_cost {c' : Ω → ℕ} {Z : Mat (B × P) → Mat M}
    (h : Laboratory r p c k E Z) (he : ∀ y ∈ E, c' y = c y) :
    Laboratory r p c' k E Z := by
  induction h with
  | finish F pos complete charge born =>
    exact .finish F pos complete (fun y hy => (he y hy).trans (charge y hy)) born
  | branch label K complete next ih =>
    exact .branch label K complete fun b => ih b (fun y hy => he y (mem_filter.mp hy).1)
  | final room next ih => exact .final room (ih he)

theorem PortTree.simulate (h : PortTree root r p c openNow k E ρ)
    (hk : k + openNow.count ≤ r) :
    ∃ a : Ω → ℕ, Laboratory r p a k E ρ ∧ ∀ y ∈ E, a y ≤ c y := by
  induction h with
  | @finish M R _ _ _ _ s k E ρ F pos complete charge born =>
    refine ⟨fun _ => k, ?_, fun y hy => (Nat.le_add_right _ _).trans (charge y hy).ge⟩
    exact .finish (fun y => onRight M (F y)) (fun y hy => onRight_pos (pos y hy))
      (onRight_complete E complete) (fun _ _ => rfl) born
  | instrument label K complete next ih =>
    choose a ha hc using fun b => ih b hk
    refine ⟨fun y => a (label y) y, Laboratory.local_branch label K complete ?_, ?_⟩
    · exact fun b => (ha b).change_cost fun y hy => by rw [(mem_filter.mp hy).2]
    · exact fun y hy => hc (label y) y (mem_filter.mpr ⟨hy, rfl⟩)
  | fresh room next ih =>
    obtain ⟨a, ha, hc⟩ := ih (by rw [Pending.count]; omega)
    exact ⟨a, Laboratory.routing (startRegister _ _) ha, hc⟩
  | switch move next ih =>
    rw [move.sizes.1] at hk
    obtain ⟨a, ha, hc⟩ := ih hk
    exact ⟨a, Laboratory.routing _ ha, hc⟩
  | earlier next ih =>
    simp only [Pending.count] at hk ih
    obtain ⟨a, ha, hc⟩ := ih hk
    exact ⟨a, Laboratory.port ha, hc⟩
  | last next ih =>
    rw [Pending.count] at hk
    obtain ⟨a, ha, hc⟩ := ih (by omega)
    exact ⟨a, Laboratory.last_port _ (by omega) ha, hc⟩

/-- Per-block simulation from the empty set of private registers. -/
theorem PortTree.initial [Fintype Ω] {σ : Mat (PUnit.{u + 1} × R)}
    (h : PortTree root r p c .empty 0 univ (fun _ => σ)) :
    ∃ a : Ω → ℕ, Laboratory r p a 0 univ (fun _ => σ) ∧ ∀ y, a y ≤ c y := by
  obtain ⟨a, ha, hc⟩ := h.simulate (by simp [Pending.count])
  exact ⟨a, ha, fun y => hc y (mem_univ _)⟩

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
