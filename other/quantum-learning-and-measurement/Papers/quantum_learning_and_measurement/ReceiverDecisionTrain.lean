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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionPulse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite sequences of rotations in the same two-dimensional space
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {E ι : Type*}

theorem initial_rotation : Run E Qubit (fun _ => rotated 0) (fun _ _ => 0) := by
  apply Run.start
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [qubit_norm,rotated,ket_zero,ket_one]

theorem train (r : ι → E → ℝ) (s : Finset ι) :
    Run E Qubit (fun x => rotated (∑ i ∈ s, r i x))
      (fun x y => ∑ i ∈ s, |r i x-r i y|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (initial_rotation (E:=E))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,add_comm (r j _),add_comm |r j _-r j _|]
    exact add_pulse ih (r j)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `realized` is given by `Run E Qubit (fun x => rotated (L.eval x)) (fun x y => ‖x-y‖)`. -/
def realized (L : Phase E) := Run E Qubit (fun x => rotated (L.eval x)) (fun x y => ‖x-y‖)

theorem realization (L : Phase E) : realized L := by
  have h := add_pulse (a:=fun _ : E => 0) initial_rotation (fun x => L.eval x)
  simp only [zero_add] at h
  refine Run.relax (fun x y => ?_) h
  rw [← map_sub]
  exact L.bound _

theorem observed {A : Type*} [Fintype A] {L : Phase E} (h : realized L) (M : Readout A) :
    (experiment h (implement M)).law = (coherent L M).law := by
  funext x
  exact implemented M _

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
