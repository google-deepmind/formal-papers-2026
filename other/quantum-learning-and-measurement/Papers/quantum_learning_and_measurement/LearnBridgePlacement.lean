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

public import Papers.quantum_learning_and_measurement.LearnBridgeSchedule

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interleaving the two branches in laboratory time
-/

open MeasureTheory
noncomputable section
namespace QuantumLearning.Control.Probe

open Mesh ProductTest

variable {n p q m : ℕ} {r : Cells n m}
  {s : Fin n → Bool} {xs : List (Fin n)}

/-- `side` is given by `decide (q ≤ i.val)`. -/
def side (q p : ℕ) (i : Fin (q + p)) := decide (q ≤ i.val)

theorem earlier_left {i j : Fin (q + p)} (h : j < i) (hi : i.val < q) :
    branchOrder q p j i := by
  have hj : j.val < q := by omega
  exact Or.inl ⟨⟨j.val,hj⟩, ⟨i.val,hi⟩, h, rfl, rfl⟩

theorem earlier_right {i j : Fin (q + p)} (h : i < j) (hi : q ≤ i.val) :
    branchOrder q p j i := by
  let u : Fin p := ⟨j.val-q, by omega⟩
  let v : Fin p := ⟨i.val-q, by omega⟩
  have hv : v < u := by simp only [u,v,Fin.lt_def]; omega
  refine Or.inr ⟨u.rev, v.rev, Fin.rev_lt_rev.mpr hv, ?_, ?_⟩
  · ext
    simp [u]
    omega
  ext
  simp [v]
  omega

theorem branch_compatible {r : Cells (q + p) m} (ho : Ordered (branchOrder q p) r) :
    Compatible (side q p) r := by
  intro i j hij
  unfold side
  split
  next hi =>
    exact le_of_not_gt fun h => (ho _ _ (earlier_right h (of_decide_eq_true hi))).not_ge hij
  next hi =>
    exact le_of_not_gt fun h => (ho _ _ (earlier_left h
      (lt_of_not_ge (by simpa using hi)))).not_ge hij

theorem branch_placement {r : Cells (q + p) m} (ho : Ordered (branchOrder q p) r) :
    arrange (side q p) (schedule r) = inputs (q+p) :=
  arrange_schedule (branch_compatible ho)


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
