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

public import Papers.quantum_learning_and_measurement.GateTetraAction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# State propagation on independent inputs and early termination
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

/-- `legalSlots` is given by `∀ i k, Channel (b i k)`. -/
def legalSlots (b : Slots n) := ∀ i k, Channel (b i k)
/-- Abbreviation for `Slots n → Answers n → ℂ`. -/
abbrev Report (n : ℕ) := Slots n → Answers n → ℂ
/-- Abbreviation for `Slots n → Mat A`. -/
abbrev RegisterLaw (n : ℕ) (A : Type) := Slots n → Mat A

/-- `implementsBranch` is given by `∃ E : Panel n, Branch n s W E ∧ ∀ b : Slots n, legalSlots b →
∀ j, (E j * Stream.tensor (productCalls b)).trace = p b j`. -/
def implementsBranch (s : Stage (n := n)) (W : Matrix L (ListSpace n) ℂ) (p : Report n) :=
  ∃ E : Panel n, Branch n s W E ∧
    ∀ b : Slots n, legalSlots b → ∀ j, (E j * Stream.tensor (productCalls b)).trace = p b j

/-- `say` is given by `fun b j => if j = g then (ρ b).trace else 0`. -/
def say (g : Answers n) (ρ : RegisterLaw n L) : Report n :=
  fun b j => if j = g then (ρ b).trace else 0

lemma preceding_independent (b : Slots n) (h : legalSlots b) (i : Fin n) :
    preceding (productCalls b i) (b i false) := by
  refine ⟨h i false,fun u v a c => ?_⟩
  have ht : (∑ r : D, b i true (r,a) (r,c)) = (1:Mat D) a c :=
    congrFun (congrFun (h i true).2 a) c
  simp only [productCalls,kroneckerMap_apply]
  rw [← Finset.mul_sum,ht,mul_comm]

lemma can_stop (s : Stage (n := n)) (W : Matrix L (ListSpace n) ℂ) (g : Answers n) :
    implementsBranch s W (say g (fun b => bulk b s W)) := by
  obtain ⟨E,hE,he⟩ := spare s W g
  refine ⟨E,hE,fun b hb j => ?_⟩
  have hg : (∑ z, E z) = E g := Finset.sum_eq_single_of_mem _ (Finset.mem_univ g) (fun z _ => he z)
  unfold say
  split
  next hj =>
    subst j
    rw [← hg]
    exact branch_mass (preceding_independent b hb) hE
  next hj => rw [he j hj,Matrix.zero_mul,Matrix.trace_zero]

omit [Fintype M] in
lemma at_control (K : Matrix M L ℂ) (s : Stage (n := n)) (W : Matrix L (ListSpace n) ℂ)
    (b : Slots n) :
    bulk b s (K*W) = K * bulk b s W * Kᴴ := by
  simp only [bulk,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
