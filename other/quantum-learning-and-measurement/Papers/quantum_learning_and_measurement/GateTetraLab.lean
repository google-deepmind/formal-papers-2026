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

public import Papers.quantum_learning_and_measurement.GateTetraLive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Translation from the physical laboratory to a single positive tester
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

/-- `active` is given by `fun b => K * ρ b * Kᴴ`. -/
def active {A B : Type} [Fintype A] (K : Matrix B A ℂ)
    (ρ : RegisterLaw n A) : RegisterLaw n B := fun b => K * ρ b * Kᴴ

/-- `received` is given by `fun b => onRegister (b i k) (ρ b)`. -/
def received (i : Fin n) (k : Bool) (ρ : RegisterLaw n (D × L)) :
    RegisterLaw n (D × L) := fun b => onRegister (b i k) (ρ b)

/-- `collectPaths` is given by `fun b j => ∑ r, p r b j`. -/
def collectPaths {R : Type} [Fintype R] (p : R → Report n) : Report n :=
  fun b j => ∑ r, p r b j

/-- Outcomes are obtained by the usual unnormalized state propagation.
A classical signal selects the continuation. The process may stop at any node. -/
inductive Lab (n : ℕ) : {A : Type} → [Fintype A] → Stage (n := n) →
    RegisterLaw n A → Report n → Prop where
  | finish {A : Type} [Fintype A] (g : Answers n) {s : Stage (n:=n)}
      (ρ : RegisterLaw n A) : Lab n s ρ (say g ρ)
  | operate {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
      {s : Stage (n:=n)} {ρ : RegisterLaw n A}
      (K : R → Matrix B A ℂ) (hk : ∑ r, (K r)ᴴ*K r = 1) (p : R → Report n)
      (continuations : ∀ r, Lab n s (active (K r) ρ) (p r)) :
      Lab n s ρ (collectPaths p)
  | query {A : Type} [Fintype A] {s : Stage (n:=n)}
      {ρ : RegisterLaw n (D × A)} {p : Report n}
      (i : Fin n) (k : Bool) (hi : s i = beforeCall k)
      (continuation : Lab n (Function.update s i (afterCall k)) (received i k ρ) p) :
      Lab n s ρ p

theorem lab_rule {s : Stage (n := n)} {p : Report n} {ρ : RegisterLaw n L}
    (tree : Lab n s ρ p) (W : Matrix L (ListSpace n) ℂ)
    (e : ∀ b, ρ b = bulk b s W) : implementsBranch s W p := by
  induction tree with
  | finish g ρ =>
    rw [show ρ = _ from funext e]
    exact can_stop _ _ _
  | @operate A B R _ _ _ _ s ρ K hk p _ ih =>
    have branches (r : R) := ih r (K r * W) (fun b => by rw [at_control,← e]; rfl)
    unfold implementsBranch at branches
    choose E he hq using branches
    refine ⟨accumulated E, .operate K hk E he,fun b hb j => ?_⟩
    simp only [accumulated,Matrix.sum_mul,Matrix.trace_sum,collectPaths]
    exact Finset.sum_congr rfl fun r _ => hq r b hb j
  | query i k hi _ ih =>
    obtain ⟨E,he,hp⟩ := ih (connect i k W) (fun b => by rw [slot_run b hi,← e]; rfl)
    exact ⟨E,.query i k hi he,hp⟩

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
