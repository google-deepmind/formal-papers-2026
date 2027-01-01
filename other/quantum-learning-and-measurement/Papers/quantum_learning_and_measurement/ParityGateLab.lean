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

public import Papers.quantum_learning_and_measurement.ParityGateRecord
public import Papers.quantum_learning_and_measurement.ParityGateAccuracy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common tester for all input lists of a physical adaptive circuit
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ} {L : Type} [Fintype L]

/-- Lab in A common tester for all input lists of a physical adaptive circuit. -/
inductive Lab (n : ℕ) : {A : Type} → [Fintype A] → Stage (n := n) → Order n →
    RegisterLaw n A → Report n → Prop where
  | finish {A : Type} [Fintype A] (g : Bool) {s : Stage (n:=n)} {d : Order n}
      (ρ : RegisterLaw n A) : Lab n s d ρ (say g ρ)
  | operate {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [DecidableEq A]
      {s : Stage (n:=n)} {d : Order n} {ρ : RegisterLaw n A}
      (K : R → Matrix B A ℂ) (hk : ∑ r, (K r)ᴴ*K r = 1) (p : R → Report n)
      (continuations : ∀ r, Lab n s d (active (K r) ρ) (p r)) :
      Lab n s d ρ (collectPaths p)
  | query {A : Type} [Fintype A] {s : Stage (n:=n)} {d : Order n}
      {ρ : RegisterLaw n (D × A)} {p : Report n}
      (i : Fin n) (k side : Bool) (hi : s i = beforeCall k)
      (continuation : Lab n (Function.update s i (afterCall k)) (remember d i k side)
        (received i k side d ρ) p) :
      Lab n s d ρ p

theorem lab_rule {s : Stage (n := n)} {d : Order n} {p : Report n} {ρ : RegisterLaw n L}
    (tree : Lab n s d ρ p) (W : Matrix L (ListSpace n) ℂ)
    (e : ∀ a, ρ a = bulk (slots a d) s W) : implementsBranch s d W p := by
  induction tree with
  | finish g ρ =>
    rw [show ρ = _ from funext e]
    exact can_stop _ _ _ _
  | @operate A B R _ _ _ _ s d ρ K hk p _ ih =>
    have branches (r : R) := ih r (K r * W) (fun a => by rw [at_control,← e]; rfl)
    unfold implementsBranch at branches
    choose E he hq using branches
    refine ⟨accumulated E, .operate K hk E he,fun a j => ?_⟩
    simp only [accumulated,Matrix.sum_mul,Matrix.trace_sum,collectPaths]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => hq r a j
  | @query A _ s d ρ p i k side hi _ ih =>
    have e' (a : Assignment _) : received i k side d ρ a =
        bulk (slots a (remember d i k side)) (Function.update s i (afterCall k)) (connect i k W) :=
            by
      rw [slot_run _ hi,received,e]
      simp only [bulk,past_states a d s i k side hi]
    obtain ⟨E,he,hp⟩ := ih (connect i k W) e'
    exact ⟨E,.query i k side hi he,hp⟩

/-- `runLab` is given by `Lab n (fun _ => .fresh) (fun _ => false) (fun _ => (1 : Mat Unit)) p`.
-/
def runLab (p : Report n) : Prop :=
  Lab n (fun _ => .fresh) (fun _ => false) (fun _ => (1 : Mat Unit)) p

lemma initial_bulk (b : Slots n) :
    (1 : Mat Unit) = bulk b (fun _ => .fresh) (rootWire n) := by
  ext u v
  cases u
  cases v
  simp [bulk,Matrix.mul_apply,rootWire,slotLog,logbook_empty]

theorem lab_tester {p : Report n} (h : runLab p) :
    ∃ E : Panel n, interleaved E ∧ ∀ a j, (∑ d : Order n, (E (d,j) * gates a d).trace) = p a j :=
  lab_rule h (rootWire n) (fun _ => initial_bulk _)

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
