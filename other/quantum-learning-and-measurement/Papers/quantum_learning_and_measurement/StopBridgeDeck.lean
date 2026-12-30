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

public import Papers.quantum_learning_and_measurement.StopBridgeGood

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Spending a fixed multiset of lengths on every possible record

The input word is a coupling with unrestricted attempts. Each decision
to continue uses only the remaining reserve, before reading the next
word symbol. On exhaustion the remaining blocks are put in a fixed order.
-/

open Finset Filter Topology
noncomputable section
namespace QuantumLearning.ResetInventory
open StopTail


namespace Deck
variable {k : ℕ}

/-- `blocks` is given by `(List.finRange k).flatMap fun j => List.replicate (q j) j`. -/
def blocks (q : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).flatMap fun j => List.replicate (q j) j

theorem counts (q : Fin k → ℕ) (j : Fin k) : (blocks q).count j = q j := by
  rw [blocks,List.count_flatMap,← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  simp [List.count_replicate]

theorem total (q : Fin k → ℕ) (f : Fin k → ℕ) :
    ((blocks q).map f).sum = ∑ j, q j * f j := by
  have he (l : List (Fin k)) : (l.map f).sum = ∑ j, l.count j * f j := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons,add_mul,
        sum_add_distrib,beq_iff_eq,ite_mul,one_mul,zero_mul]
      simp [add_comm]
  rw [he]
  simp only [counts]

/-- `consume` is given by `if i = j then q j - 1 else q j`. -/
def consume (q : Fin k → ℕ) (i j : Fin k) := if i = j then q j - 1 else q j

/-- `run` in spending a fixed multiset of lengths on every possible record. -/
def run (q : Fin k → ℕ) : List (Fin k) → List (Fin k)
  | [] => blocks q
  | i :: l => if ∀ j, 0 < q j then i :: run (consume q i) l else blocks q

/-- `used` in spending a fixed multiset of lengths on every possible record. -/
def used (q : Fin k → ℕ) : List (Fin k) → ℕ
  | [] => 0
  | i :: l => if ∀ j, 0 < q j then used (consume q i) l + 1 else 0

theorem permutation (q : Fin k → ℕ) (l : List (Fin k)) : (run q l).Perm (blocks q) := by
  induction l generalizing q with
  | nil => simp [run]
  | cons i l ih =>
    rw [run]
    split
    · rename_i h
      refine List.perm_iff_count.mpr fun j => ?_
      rw [List.count_cons, List.perm_iff_count.mp (ih (consume q i)) j,counts,counts]
      by_cases hi : i = j
      · simpa [consume,hi] using Nat.sub_add_cancel (h j)
      · simp [consume,hi]
    · exact .refl _

theorem enough (q : Fin k → ℕ) (l : List (Fin k)) (h : ∀ j, l.count j < q j) :
    used q l = l.length ∧ l <+: run q l := by
  induction l generalizing q with
  | nil => simp [used]
  | cons i l ih =>
    have ha (j) : 0 < q j := Nat.zero_lt_of_lt (h j)
    have hs (j) : l.count j < consume q i j := by
      by_cases hi : i = j
      · subst j
        have hh := h i
        rw [List.count_cons_self] at hh
        rw [consume,ite_eq_left rfl]
        omega
      · simpa [List.count_cons,consume,hi] using h j
    obtain ⟨hu,t,ht⟩ := ih (consume q i) hs
    rw [used,run,ite_eq_left ha,ite_eq_left ha,hu,List.length_cons]
    exact ⟨rfl,t,by rw [List.cons_append,ht]⟩

theorem lower (q : Fin k → ℕ) (l : List (Fin k)) :
    used q l ≤ l.length := by
  induction l generalizing q with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [used,List.length_cons]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

end Deck
end QuantumLearning.ResetInventory
end

end Papers.quantum_learning_and_measurement
