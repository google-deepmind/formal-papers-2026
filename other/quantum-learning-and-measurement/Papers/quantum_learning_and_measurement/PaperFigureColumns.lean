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

public import Papers.quantum_learning_and_measurement.PaperFigureTotals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The coefficient at each power counts the placements in one bin
-/

noncomputable section
namespace Phase.MemorySchedule.Timing.Figure

open Set Filter Topology
open Phase.MemorySchedule Phase.MemorySchedule.Timing
open scoped BigOperators

/-- `atIndex` is given by `(l.filter fun x => decide (indexR x = k)).length`. -/
def atIndex (l : List ℝ) (k : ℕ) := (l.filter fun x => decide (indexR x = k)).length

/-- `weight` is given by `if k ≤ n then 65536^(n-k) else 0`. -/
def weight (k n : ℕ) : ℕ := if k ≤ n then 65536^(n-k) else 0

/-- `higher` is given by `(l.map fun x => weight k (indexR x)).sum`. -/
def higher (l : List ℝ) (k : ℕ) := (l.map fun x => weight k (indexR x)).sum

lemma weight_step (k n : ℕ) :
    weight k n = (if n = k then 1 else 0)+65536*weight (k+1) n := by
  rcases lt_trichotomy n k with h | h | h
  · simp [weight,h.ne,not_le.mpr h,show ¬ k+1 ≤ n by omega]
  · subst n
    simp [weight]
  have hl : k + 1 ≤ n := h
  rw [weight,weight,ite_eq_left h.le,ite_eq_left hl,ite_eq_right h.ne',
    show n-k = (n-(k+1))+1 by omega,pow_succ,mul_comm,zero_add]

lemma index_cons (x : ℝ) (l : List ℝ) (k : ℕ) :
    atIndex (x::l) k = (if indexR x = k then 1 else 0) + atIndex l k := by
  by_cases h : indexR x = k <;> simp [atIndex,h,add_comm]

lemma higher_step (l : List ℝ) (k : ℕ) :
    higher l k = atIndex l k + 65536*higher l (k+1) := by
  induction l with
  | nil => simp [higher,atIndex]
  | cons x l ih =>
    have h (j : ℕ) : higher (x::l) j = weight j (indexR x)+higher l j := by simp [higher]
    rw [h,h (k+1),weight_step k,ih,index_cons]
    ring

lemma higher_div {l : List ℝ} (hl : l.length < 65536) (k : ℕ) :
    higher l k = bulk l / 65536^k := by
  induction k with
  | zero => simp [higher,weight,bulk]
  | succ k ih =>
    have hk : atIndex l k < 65536 := lt_of_le_of_lt (List.length_filter_le _ _) hl
    rw [pow_succ,← Nat.div_div_eq_div_mul,← ih,higher_step l k,
      Nat.add_mul_div_left _ _ (by decide : 0 < 65536),Nat.div_eq_of_lt hk,zero_add]

theorem index_digit {l : List ℝ} (hl : l.length < 65536) (k : ℕ) :
    atIndex l k = (bulk l / 65536^k) % 65536 := by
  have hk : atIndex l k < 65536 := lt_of_le_of_lt (List.length_filter_le _ _) hl
  rw [← higher_div hl,higher_step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]

end Phase.MemorySchedule.Timing.Figure

end

end Papers.quantum_learning_and_measurement
