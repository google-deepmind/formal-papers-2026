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

public import Papers.quantum_learning_and_measurement.BlockPortAction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interleaving finite processes at their physical ports

M indexes the private memory of the open specimens and R the learner's
memory. Only R is available in the learner's instruments or final POVM.
A fresh specimen adds an empty register. Any pending specimen may move to
the front by adjacent switches. Each call consumes exactly the next port.
The charge includes all opened specimens, even those abandoned early.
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

/-- Port Tree in interleaving finite processes at their physical ports. -/
inductive PortTree (root : Stage P PUnit.{u + 1}) (r : ℕ)
    (p : Mat (B × P) → Ω → ℝ) (c : Ω → ℕ) :
    {M R : Type u} → [Fintype M] → [DecidableEq M] → [Fintype R] → [DecidableEq R] →
    Pending P M → ℕ → Finset Ω → (Mat (B × P) → Mat (M × R)) → Prop
  | finish {M R : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      {a : Pending P M} {k : ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat (M × R)}
      (F : Ω → Mat R) (pos : ∀ y ∈ E, 0 ≤ F y) (complete : ∑ y ∈ E, F y = 1)
      (charge : ∀ y ∈ E, c y = k + a.count)
      (born : ∀ y ∈ E, ∀ X, Device X →
        p X y = (Matrix.trace (onRight M (F y) * ρ X)).re) :
      PortTree root r p c a k E ρ
  | instrument {M R N G : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      [Fintype N] [DecidableEq N] [Fintype G]
      {a : Pending P M} {k : ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat (M × R)} {n : ℕ}
      (label : Ω → Fin n) (K : Fin n → G → Matrix N R ℂ)
      (complete : ∑ b, ∑ g, (K b g)ᴴ * K b g = 1)
      (next : ∀ b, PortTree root r p c a k (E.filter fun y => label y = b)
        (fun X => Last.instrument (fun g => onRight M (K b g)) (ρ X))) :
      PortTree root r p c a k E ρ
  | fresh {M R : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      {a : Pending P M} {k : ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat (M × R)}
      (room : k + a.count < r)
      (next : PortTree root r p c (.push root a) k E (fun X => route (startRegister M R) (ρ X))) :
      PortTree root r p c a k E ρ
  | switch {M R N : Type u} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
      [Fintype N] [DecidableEq N] {a : Pending P M} {b : Pending P N}
      {k : ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat (M × R)}
      {e : M ≃ N} (move : Switch a b e)
      (next : PortTree root r p c b k E
        (fun X => route (Equiv.prodCongr e (Equiv.refl R)) (ρ X))) :
      PortTree root r p c a k E ρ
  | earlier {M T A C R : Type u} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
      [Fintype A] [DecidableEq A] [Nonempty A] [Fintype C] [DecidableEq C] [Nonempty C]
      [Fintype R] [DecidableEq R]
      {rest : Pending P M} {tail : Stage P ((T × A) × C)}
      {k : ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat ((T × M) × A × R)}
      (next : PortTree root r p c (.push tail rest) k E (fun X => earlierAction C (ρ X))) :
      PortTree root r p c (.push (.more A C tail) rest) k E ρ
  | last {M T A R : Type u} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
      [Fintype A] [DecidableEq A] [Nonempty A] [Fintype R] [DecidableEq R]
      {rest : Pending P M} {pack : T × A ≃ P}
      {k : ℕ} {E : Finset Ω} {ρ : Mat (B × P) → Mat ((T × M) × A × R)}
      (next : PortTree root r p c rest (k + 1) E (fun X => finalAction pack X (ρ X))) :
      PortTree root r p c (.push (.last A pack) rest) k E ρ

namespace PortTree

theorem charge_bound (h : PortTree root r p c openNow k E ρ)
    (hk : k + openNow.count ≤ r) {y : Ω} (hy : y ∈ E) :
    k + openNow.count ≤ c y ∧ c y ≤ r := by
  induction h with
  | finish F pos complete charge born => rw [charge y hy]; exact ⟨le_rfl, hk⟩
  | instrument label K complete next ih =>
    exact ih (label y) hk (mem_filter.mpr ⟨hy, rfl⟩)
  | fresh room next ih =>
    simp only [Pending.count] at ih
    have ht := ih (by omega) hy
    omega
  | switch move next ih =>
    rw [move.sizes.1] at hk ⊢
    exact ih hk hy
  | earlier next ih =>
    simp only [Pending.count] at hk ih ⊢
    exact ih hk hy
  | last next ih =>
    simp only [Pending.count] at hk ⊢
    have ht := ih (by omega) hy
    omega

end PortTree
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
