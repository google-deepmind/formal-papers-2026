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

public import Papers.quantum_learning_and_measurement.GateTetraInterleave

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completing an early decision with unused calls on a fresh input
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

/-- `unusedTurns` in completing an early decision with unused calls on a fresh input. -/
def unusedTurns : Depth → ℕ
  | .fresh => 2
  | .first => 1
  | .both => 0

/-- `unmade` is given by `∑ i, unusedTurns (s i)`. -/
def unmade (s : Stage (n := n)) := ∑ i, unusedTurns (s i)

lemma less_after (s : Stage (n := n)) (i : Fin n) (k : Bool) (hi : s i = beforeCall k) :
    unmade (Function.update s i (afterCall k)) < unmade s := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ i,?_⟩
  · by_cases hj : j=i
    · subst j
      rw [Function.update_self,hi]
      cases k <;> decide
    rw [Function.update_of_ne hj]
  · rw [Function.update_self,hi]
    cases k <;> decide

/-- `extra` is given by `Matrix.of fun a l => if a=(0,l) then 1 else 0`. -/
def extra (L : Type) [DecidableEq L] : Matrix (D × L) L ℂ :=
  Matrix.of fun a l => if a=(0,l) then 1 else 0

lemma extra_unit [DecidableEq L] :
    (extra L)ᴴ * extra L = 1 := by
  ext a b
  simp [extra,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem spare {L : Type} [Fintype L] (s : Stage (n := n)) (W : Matrix L (ListSpace n) ℂ) (g :
    Answers
    n) :
    ∃ E, Branch n s W E ∧ ∀ j, j ≠ g → E j = 0 := by
  classical
  by_cases h : ∀ i, s i = .both
  · rw [show s = (fun _ => .both) from funext h]
    exact ⟨_,.finish g W,fun j hj => ite_eq_right hj⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk⟩ : ∃ k, s i = beforeCall k := by
    cases he : s i
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
    · exact (hi he).elim
  have hd := less_after s i k hk
  obtain ⟨E,hE,he⟩ := spare (Function.update s i (afterCall k))
    (connect i k (extra L * W)) g
  refine ⟨accumulated (fun _ : Unit => E),.operate (fun _ : Unit => extra L)
    (by simp [extra_unit]) (fun _ => E) (fun _ => .query i k hk hE),?_⟩
  intro j hj
  simp [accumulated,he j hj]
termination_by unmade s

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
