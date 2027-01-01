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

public import Papers.quantum_learning_and_measurement.GateTetraReaderWeight
public import Papers.quantum_learning_and_measurement.GateTetraReaderBlock
public import Papers.quantum_learning_and_measurement.GateTetraReaderLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A physical circuit attaining the list bound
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

/-- Read any remaining subset in sequence. The initial register is allowed
to carry the probability of a path through all earlier measurements. -/
theorem read_subset (S : Finset (Fin n)) (s : Stage (n := n)) (a : Answers n)
    (ρ : RegisterLaw n Unit) (h : ∀ i ∈ S, s i = .fresh) :
    Lab n s ρ (remaining S a ρ) := by
  induction S using Finset.induction_on generalizing s a ρ with
  | empty =>
    rw [remaining_empty]
    exact Lab.finish a ρ
  | @insert i S hi ih =>
    rw [← collect_one S a ρ i hi]
    refine read_one i (h i (Finset.mem_insert_self _ _)) ρ _ ?_
    intro y
    apply ih
    intro j hj
    exact still_fresh (i:=i) (j:=j) (fun e => hi (e ▸ hj)) (h j (by simp [hj]))

theorem read_list (n : ℕ) : runLab (readerRecord n) := by
  let s : Stage (n:=n) := fun _ => .fresh
  let ρ : RegisterLaw n Unit := fun _ => 1
  let a : Answers n := fun _ => 0
  have pr : remaining Finset.univ a ρ = readerRecord n := by
    funext b g
    simp [remaining,readerRecord,ρ]
  rw [← pr]
  exact read_subset _ s a ρ (fun _ _ => rfl)

/-- `recordedScores` is given by `{x | ∃ p : Report n, runLab p ∧ x = boxRate p (fun j => choiOp
(gate j)) (fun j => choiOp (gate j)) 0}`. -/
def recordedScores (n : ℕ) : Set ℝ := {x | ∃ p : Report n, runLab p ∧ x =
  boxRate p (fun j => choiOp (gate j)) (fun j => choiOp (gate j)) 0}

/-- The maximum over actual circuits, including circuits controlled by earlier
readouts. A two-qutrit experiment realizes it for every list length. -/
theorem physical_list_optimum (n : ℕ) :
    IsGreatest (recordedScores n) (optimum^n) := by
  refine ⟨⟨readerRecord n,read_list n,(reader_exact n).symm⟩,?_⟩
  rintro _ ⟨p,h,rfl⟩
  exact recorded_circuit h

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
