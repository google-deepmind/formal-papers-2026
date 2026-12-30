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

public import Papers.quantum_learning_and_measurement.LearnBridgeCellPulse
public import Mathlib.Data.List.Sort

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Emission order of the noncommutative insertions
-/

open MeasureTheory
noncomputable section
namespace QuantumLearning.Control.Probe

open Mesh ProductTest

variable {n p q m : ℕ} {r : Cells n m}
  {s : Fin n → Bool} {xs : List (Fin n)}

/-- `inputs` is given by `List.ofFn (id : Fin n → Fin n)`. -/
def inputs (n : ℕ) := List.ofFn (id : Fin n → Fin n)

/-- `schedule` is given by `(inputs n).mergeSort (fun i j => decide (r i ≤ r j))`. -/
def schedule (r : Cells n m) :=
  (inputs n).mergeSort (fun i j => decide (r i ≤ r j))

/-- `arrange` in emission order of the noncommutative insertions. -/
def arrange (s : Fin n → Bool) : List (Fin n) → List (Fin n)
  | [] => []
  | i::is => if s i then arrange s is ++ [i] else i :: arrange s is

theorem arrange_perm (s : Fin n → Bool) (xs : List (Fin n)) : (arrange s xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons i xs ih =>
    rw [arrange]
    split
    · exact (List.perm_append_singleton _ _).trans (ih.cons _)
    exact ih.cons _

theorem schedule_perm (r : Cells n m) : (schedule r).Perm (inputs n) :=
  List.mergeSort_perm _ _

theorem schedule_sorted (r : Cells n m) : (schedule r).Pairwise (fun i j => r i ≤ r j) := by
  simpa [schedule] using
    List.pairwise_mergeSort (le := fun i j => decide (r i ≤ r j))
      (by simpa using fun i j k => @le_trans _ _ (r i) (r j) (r k))
      (by simpa using fun i j => le_total (r i) (r j)) (inputs n)

/-- `Compatible` is given by `∀ i j, r i ≤ r j → if s i then j ≤ i else i ≤ j`. -/
def Compatible (s : Fin n → Bool) (r : Cells n m) :=
  ∀ i j, r i ≤ r j → if s i then j ≤ i else i ≤ j

theorem arrange_sorted (hc : Compatible s r) (hs : xs.Pairwise (fun i j => r i ≤ r j)) :
    (arrange s xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons i xs ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    have hv (j) (hj : j ∈ arrange s xs) := hc i j (h₁ j ((arrange_perm s xs).mem_iff.mp hj))
    rw [arrange]
    split
    next hi =>
      rw [List.pairwise_append]
      refine ⟨ih h₂, by simp, ?_⟩
      intro j hj k hk
      obtain rfl : k = i := by simpa using hk
      simpa [hi] using hv j hj
    next hi =>
      rw [List.pairwise_cons]
      exact ⟨fun j hj => by simpa [hi] using hv j hj, ih h₂⟩

theorem arrange_schedule (hc : Compatible s r) :
    arrange s (schedule r) = inputs n := by
  exact ((arrange_perm _ _).trans (schedule_perm r)).eq_of_pairwise'
    (arrange_sorted hc (schedule_sorted r)) (List.pairwise_ofFn.mpr fun _ _ h => h.le)


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
