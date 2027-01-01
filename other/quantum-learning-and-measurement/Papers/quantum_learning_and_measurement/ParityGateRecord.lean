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

public import Papers.quantum_learning_and_measurement.ParityGateInputs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Forgetting the internal transcript when the laboratory declares its answer
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ} {L : Type} [Fintype L]

/-- Abbreviation for `Assignment n → Bool → ℂ`. -/
abbrev Report (n : ℕ) := Assignment n → Bool → ℂ
/-- Abbreviation for `Assignment n → Mat A`. -/
abbrev RegisterLaw (n : ℕ) (A : Type) := Assignment n → Mat A

/-- `implementsBranch` is given by `∃ E : Panel n, Branch n s d W E ∧ ∀ a : Assignment n, ∀ j, (∑
r : Order n, (E (r,j) * gates a r).trace) = p a j`. -/
def implementsBranch (s : Stage (n := n)) (d : Order n)
    (W : Matrix L (ListSpace n) ℂ) (p : Report n) :=
  ∃ E : Panel n, Branch n s d W E ∧
    ∀ a : Assignment n, ∀ j, (∑ r : Order n, (E (r,j) * gates a r).trace) = p a j

/-- `say` is given by `fun a j => if j = g then (ρ a).trace else 0`. -/
def say (g : Bool) (ρ : RegisterLaw n L) : Report n :=
  fun a j => if j = g then (ρ a).trace else 0

theorem can_stop (s : Stage (n := n)) (d : Order n) (W : Matrix L (ListSpace n) ℂ) (g : Bool) :
    implementsBranch s d W (say g (fun a => bulk (slots a d) s W)) := by
  obtain ⟨E,hE,he⟩ := spare s W d g
  refine ⟨E,hE,fun a j => ?_⟩
  unfold say
  split
  next hj =>
    subst j
    have h := accounting a hE
    rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_eq_single_of_mem g
      (Finset.mem_univ g)] at h
    · exact h
    intro k _ hk
    apply Finset.sum_eq_zero
    intro r _
    rw [he (r,k) hk,Matrix.zero_mul,Matrix.trace_zero]
  next hj =>
    apply Finset.sum_eq_zero
    intro r _
    rw [he (r,j) hj,Matrix.zero_mul,Matrix.trace_zero]

/-- `active` is given by `fun a => K * ρ a * Kᴴ`. -/
def active {A B : Type} [Fintype A] (K : Matrix B A ℂ)
    (ρ : RegisterLaw n A) : RegisterLaw n B := fun a => K * ρ a * Kᴴ
/-- `received` is given by `fun a => onRegister (slots a (remember d i k side) i k) (ρ a)`. -/
def received (i : Fin n) (k side : Bool) (d : Order n)
    (ρ : RegisterLaw n (D × L)) : RegisterLaw n (D × L) :=
  fun a => onRegister (slots a (remember d i k side) i k) (ρ a)

/-- `collectPaths` is given by `fun a j => ∑ r, p r a j`. -/
def collectPaths {R : Type} [Fintype R] (p : R → Report n) : Report n :=
  fun a j => ∑ r, p r a j

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
