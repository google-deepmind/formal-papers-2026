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

public import Papers.quantum_learning_and_measurement.LearnBridgeCollisionIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous sorting within two branches
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

/-- Abbreviation for `Perm q × Perm p`. -/
abbrev Shuffles (q p : ℕ) := Perm q × Perm p

/-- `permutePair` is given by `(orderIndex q p).symm.trans ((Equiv.sumCongr e.1 e.2).trans
(orderIndex q p))`. -/
def permutePair (e : Shuffles q p) : Perm (q+p) :=
  (orderIndex q p).symm.trans ((Equiv.sumCongr e.1 e.2).trans (orderIndex q p))

theorem permute_index (e : Shuffles q p) (i : Fin q ⊕ Fin p) :
    permutePair e (orderIndex q p i) =
      orderIndex q p (Equiv.sumCongr e.1 e.2 i) := by simp [permutePair]

theorem permute_left (e : Shuffles q p) (x : Times (q + p)) :
    (splitTimes q p (reorder (permutePair e) x)).1 = reorder e.1 (splitTimes q p x).1 := by
  funext i
  rw [split_left, reorder_eval, reorder_eval, split_left, ← order_left,
    permute_index]
  rfl

theorem permute_right (e : Shuffles q p) (x : Times (q + p)) :
    (splitTimes q p (reorder (permutePair e) x)).2 = reorder e.2 (splitTimes q p x).2 := by
  funext i
  rw [split_right, reorder_eval, reorder_eval, split_right, ← order_right,
    permute_index]
  rfl

theorem permute_order (e : Shuffles q p) (x : Times (q + p)) :
    reorder (permutePair e) x ∈ allowed (branchOrder q p) ↔
      StrictMono (reorder e.1 (splitTimes q p x).1) ∧
      StrictMono (reorder e.2 (splitTimes q p x).2) := by
  rw [branch_iff,permute_left,permute_right]

theorem permute_disjoint {s : Set (Times (q + p))} (hs : s ⊆ allowed (branchOrder q p)) :
    (↑(univ : Finset (Shuffles q p)) : Set (Shuffles q p)).PairwiseDisjoint
      (fun e => reorder (permutePair e) ⁻¹' s) := by
  intro e _ f _ hne
  apply Set.disjoint_left.mpr
  intro x he hf
  have hu := (permute_order e x).mp (hs he)
  have hv := (permute_order f x).mp (hs hf)
  exact hne (Prod.ext (increasing_unique hu.1 hv.1) (increasing_unique hu.2 hv.2))


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
