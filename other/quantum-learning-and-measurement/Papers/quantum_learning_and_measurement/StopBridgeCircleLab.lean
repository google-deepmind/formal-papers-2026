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

public import Papers.quantum_learning_and_measurement.StopBridgePulseCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite phase experiments with a fixed multiset

Every boundary may use an instrument on all isolated outputs. Its
classical result can select both the next prefix and the known phase
correction. An experiment in declared mode has only one endpoint in
each fresh packet, after the boundary decisions have been made.
-/

open Matrix Phase Phase.Metrology Finset Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle
open WordFamily StopTail StopHull Prices

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Real
variable {G : Grid n} {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

variable {B : Multiset ℕ} {flex : Bool}
  {α : Type} [Fintype α] [DecidableEq α] {X : ℝ → Mat α}


/-- Lab in finite phase experiments with a fixed multiset. -/
inductive Lab (flex : Bool) (Ω : Type) [Fintype Ω] :
    Multiset ℕ → {α : Type} → [Fintype α] → [DecidableEq α] →
    (ℝ → Mat α) → (Ω → ℝ → ℝ) → Prop
  | finish {α : Type} [Fintype α] [DecidableEq α] (X : ℝ → Mat α) {H : Ω → Mat α}
      (hh : POVM H) :
      Lab flex Ω 0 X (fun y x => rp (H y) (X x))
  | process {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
      {γ : ι → Type} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
      {C : ∀ i, Operation α (γ i)} {B : Multiset ℕ} {X : ℝ → Mat α}
      {Q : ι → Ω → ℝ → ℝ} (hc : Complete C)
      (next : ∀ i, Lab flex Ω B ((C i).push ∘ X) (Q i)) :
      Lab flex Ω B X (marginal Q)
  | step {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {G : Grid n}
      {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
      {B : Multiset ℕ} {X : ℝ → Mat α} {Q : Fin n → Ω → ℝ → ℝ}
      (p : Packet G β) (ha : Allowed flex B G)
      (next : ∀ i, Lab flex Ω (B.erase (duration G i)) (fun x => X x ⊗ₖ p.out i x) (Q i)) :
      Lab flex Ω B X (marginal Q)

/-- `Performs` is given by `∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
X.PosSemidef ∧ X.trace = 1 ∧ Lab flex Ω B (fun _ => X) P`. -/
def Performs (flex : Bool) (B : Multiset ℕ) (P : Ω → ℝ → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (X : Mat α),
    X.PosSemidef ∧ X.trace = 1 ∧ Lab flex Ω B (fun _ => X) P

theorem Lab.periodic (h : Lab flex Ω B X P) (hx : Function.Periodic X (2 * π)) :
    ∀ y, Function.Periodic (P y) (2*π) := by
  induction h with
  | finish _ hh => exact fun y => hx.comp (rp _)
  | @process α ι _ _ _ γ _ _ C B X Q hc _ ih =>
    intro y x
    exact sum_congr rfl fun i _ => ih i (hx.comp (C i).push) y x
  | @step α _ _ n G β _ _ B X Q p ha _ ih =>
    intro y x
    refine sum_congr rfl fun i _ => ih i ?_ y x
    intro t
    dsimp only
    rw [hx t,p.periodic i t]

theorem Performs.periodic (h : Performs flex B P) : ∀ y, Function.Periodic (P y) (2*π) := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h
  exact hh.periodic (fun _ => rfl)

/-- `atPhase` is given by `X (θ+t)`. -/
def atPhase (X : ℝ → Mat α) (θ t : ℝ) := X (θ+t)

/-- Fields of `Score` for finite phase experiments with a fixed multiset: `smooth`, `total`,
`bound`. -/
structure Score (θ : ℝ) (X : ℝ → Mat α) (P : Ω → ℝ → ℝ) (J : ℝ) : Prop where
  /-- `Score.smooth` has type `Smooth (shift P θ)`. -/
  smooth : Smooth (shift P θ)
  /-- `Score.total` has type `∀ t, ∑ y, shift P θ y t = mass (atPhase X θ) t`. -/
  total : ∀ t, ∑ y, shift P θ y t = mass (atPhase X θ) t
  /-- `Score.bound` has type `StopFilter.information (shift P θ) ≤ qfi (atPhase X θ) + mass
  (atPhase X θ) 0 * J`. -/
  bound : StopFilter.information (shift P θ) ≤ qfi (atPhase X θ) + mass (atPhase X θ) 0 * J

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
