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

public import Papers.quantum_learning_and_measurement.ParityGateBranch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization still holds when the first call selects the orientation
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ} {L : Type} [Fintype L] {c : ℂ}
    {Z : Fin n → Bool → Mat Space} {X : Fin n → Bool → Mat Port}

/-- `selected` is given by `fun j => A j (d j)`. -/
def selected {α : Type} (A : Fin n → Bool → α) (d : Order n) := fun j => A j (d j)

lemma unchanged_past (s : Stage (n := n)) (d : Order n) (i : Fin n) (k side : Bool)
    (hi : s i = beforeCall k) :
    logbook c (selected Z (remember d i k side)) (selected X (remember d i k side)) s =
      logbook c (selected Z d) (selected X d) s := by
  ext u v
  simp only [logbook,Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro j _
  cases k
  · by_cases he : j=i
    · subst j
      rw [hi]
      rfl
    simp only [selected,remember,Bool.false_eq_true,ite_false,Function.update_of_ne he]
  rfl

lemma branch_mass (h : ∀ j k, preceding c (Z j k) (X j k)) {s : Stage (n := n)}
    {d : Order n} {W : Matrix L (ListSpace n) ℂ} {E : Panel n} (tree : Branch n s d W E) :
    (∑ t, (E t * Stream.tensor (selected Z t.1)).trace) =
    mass W (logbook c (selected Z d) (selected X d) s) := by
  induction tree with
  | finish d g W =>
    rw [logbook_full,mass_pair]
    simp [announce,ite_mul,apply_ite Matrix.trace]
  | @operate A B R _ _ _ _ s d W K hk F _ ih =>
    rw [← mass_split W (logbook c (selected Z d) (selected X d) s) K hk]
    simp only [accumulated,Matrix.sum_mul,Matrix.trace_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => ih i
  | @query A _ s d W E i k side hi _ ih =>
    let d' := remember d i k side
    have he : ∀ j, preceding c (selected Z d' j) (selected X d' j) :=
      fun j => h j (d' j)
    rw [ih,mass_after he s i k hi W,unchanged_past s d i k side hi]

theorem adaptive_mass (h : ∀ j k, preceding c (Z j k) (X j k))
    {E : Panel n} (ht : interleaved E) :
    (∑ t, (E t * Stream.tensor (selected Z t.1)).trace) = c^n := by
  rw [branch_mass h ht,mass_start]

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
