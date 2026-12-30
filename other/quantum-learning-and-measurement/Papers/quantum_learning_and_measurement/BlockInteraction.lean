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

public import Papers.quantum_learning_and_measurement.BlockDynamicPort
public import Papers.quantum_learning_and_measurement.BlockDiscretize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Measurable interleavings with resets and explicit physical ports

The private and learner memories are separate. One fresh operation
consumes a specimen, even when that specimen is subsequently dropped.
Each reset erases both kinds of memory. The entire earlier record can
be used to choose the next operation, including the reset state.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v w

open MeasureTheory
namespace Last

variable {B P M : Type u} [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M]
  {r k n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {p : Source B P → Set Ω → ℝ}
  {R : Type u} [Fintype R] [DecidableEq R]
  {root : Stage P PUnit.{u + 1}} {a : Pending P M} {ρ : Mat (B × P) → Mat (M × R)}

/-- Interaction in measurable interleavings with resets and explicit physical ports. -/
inductive Interaction (root : Stage P PUnit.{u + 1}) (r : ℕ) :
    {M R : Type u} → [Fintype M] → [DecidableEq M] → [Fintype R] → [DecidableEq R] →
    Pending P M → ℕ → ℕ → (Mat (B × P) → Mat (M × R)) →
    (Source B P → Set Ω → ℝ) → Prop
  | emit {M R : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      {a : Pending P M} {k n : ℕ} {ρ : Mat (B × P) → Mat (M × R)} (y : Ω) :
      Interaction root r a k n ρ (fun X s =>
        s.indicator (fun _ => (Matrix.trace (ρ X.val)).re) y)
  | reset {M R N : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      [Fintype N] [DecidableEq N] {a : Pending P M} {k n : ℕ} {ρ : Mat (B × P) → Mat (M × R)}
      (σ : Mat (PUnit.{u+1} × N)) (hp : 0 ≤ σ) (ht : Matrix.trace σ = 1)
      {p : Source B P → Set Ω → ℝ}
      (next : Interaction root r .empty 0 n (fun _ => σ) p) :
      Interaction root r a k n ρ (fun X s => (Matrix.trace (ρ X.val)).re * p X s)
  | branch {M R N G : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      [Fintype N] [DecidableEq N] [Fintype G] {a : Pending P M} {k n : ℕ}
      {ρ : Mat (B × P) → Mat (M × R)}
      {I : Type v} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
      (K : I → G → Matrix N R ℂ)
      (hi : Integrable (fun i => ∑ g, (K i g)ᴴ * K i g) μ)
      (ht : ∫ i, ∑ g, (K i g)ᴴ * K i g ∂μ = 1)
      {q : I → Source B P → Set Ω → ℝ}
      (hq : ∀ X s, MeasurableSet s → Integrable (fun i => q i X s) μ)
      (next : ∀ i, Interaction root r a k n
        (fun X => instrument (fun g => onRight M (K i g)) (ρ X)) (q i)) :
      Interaction root r a k n ρ (fun X s => ∫ i, q i X s ∂μ)
  | fresh {M R : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      {a : Pending P M} {k n : ℕ} {ρ : Mat (B × P) → Mat (M × R)}
      {p : Source B P → Set Ω → ℝ} (room : k + a.count < r)
      (next : Interaction root r (.push root a) k n
        (fun X => route (startRegister M R) (ρ X)) p) :
      Interaction root r a k (n + 1) ρ p
  | switch {M R N : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      [Fintype N] [DecidableEq N] {a : Pending P M} {b : Pending P N}
      {k n : ℕ} {ρ : Mat (B × P) → Mat (M × R)} {p : Source B P → Set Ω → ℝ}
      {e : M ≃ N} (move : Switch a b e)
      (next : Interaction root r b k n
        (fun X => route (Equiv.prodCongr e (Equiv.refl R)) (ρ X)) p) :
      Interaction root r a k n ρ p
  | earlier {M T A C R : Type u} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
      [Fintype A] [DecidableEq A] [Nonempty A] [Fintype C] [DecidableEq C] [Nonempty C]
      [Fintype R] [DecidableEq R] {rest : Pending P M} {tail : Stage P ((T × A) × C)}
      {k n : ℕ} {ρ : Mat (B × P) → Mat ((T × M) × A × R)} {p : Source B P → Set Ω → ℝ}
      (next : Interaction root r (.push tail rest) k n (fun X => earlierAction C (ρ X)) p) :
      Interaction root r (.push (.more A C tail) rest) k n ρ p
  | last {M T A R : Type u} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
      [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R]
      {rest : Pending P M} {pack : T × A ≃ P} {k n : ℕ}
      {ρ : Mat (B × P) → Mat ((T × M) × A × R)} {p : Source B P → Set Ω → ℝ}
      (next : Interaction root r rest (k + 1) n (fun X => finalAction pack X (ρ X)) p) :
      Interaction root r (.push (.last A pack) rest) k n ρ p

/-- The budget in the stronger laboratory equals the unopened budget
plus the number of pending specimens which may still be completed. -/
theorem Interaction.simulate (h : Interaction root r a k n ρ p) (hk : k + a.count ≤ r) :
    Dynamics r k (n + a.count) ρ p := by
  induction h with
  | emit y => exact .emit y
  | reset σ hp ht next ih =>
    apply Dynamics.reset σ hp ht
    simp only [Pending.count, Nat.add_zero, Nat.zero_le, forall_const] at ih
    exact ih.weaken _
  | branch μ K hi ht hq next ih =>
    exact .local_branch μ K hi ht hq (fun i => ih i hk)
  | @fresh M R _ _ _ _ a k n ρ p room next ih =>
    apply Dynamics.routing (startRegister _ _)
    rw [show n + 1 + a.count = n + (a.count + 1) by omega]
    exact ih (by rw [Pending.count]; omega)
  | switch move next ih =>
    rw [move.sizes.1] at hk ⊢
    exact .routing _ (ih hk)
  | earlier next ih =>
    simp only [Pending.count] at hk ih ⊢
    exact .port (ih hk)
  | last next ih =>
    rw [Pending.count] at hk ⊢
    rw [← Nat.add_assoc]
    exact .last_port _ (by omega) (ih (by omega))

/-- `Interactive` is given by `∃ (R : Type u) (_ : Fintype R) (_ : DecidableEq R) (σ : Mat
(PUnit.{u+1} × R)), 0 ≤ σ ∧ Matrix.trace σ = 1 ∧ Interaction root r .empty 0 n (fun _ => σ) p`. -/
def Interactive (root : Stage P PUnit.{u + 1}) (r n : ℕ) (p : Source B P → Set Ω → ℝ) : Prop :=
  ∃ (R : Type u) (_ : Fintype R) (_ : DecidableEq R) (σ : Mat (PUnit.{u+1} × R)),
    0 ≤ σ ∧ Matrix.trace σ = 1 ∧ Interaction root r .empty 0 n (fun _ => σ) p

theorem Interactive.simulate (h : Interactive root r n p) : Learner r n p := by
  obtain ⟨R, _, _, σ, hp, ht, hi⟩ := h
  exact ⟨_, _, _, σ, hp, ht, hi.simulate (by simp [Pending.count])⟩

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
