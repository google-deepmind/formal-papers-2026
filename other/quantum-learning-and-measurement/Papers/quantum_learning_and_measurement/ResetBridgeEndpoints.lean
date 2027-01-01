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

public import Papers.quantum_learning_and_measurement.ResetBridgeStackCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Relating the sparse endpoints to actual call-by-call survival
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


open Finset ResetInventory StopTail
namespace Endpoint

variable {m : Menu} {s : Schedule} {γ : Angle}


lemma monotone (s : Schedule) {i j : ℕ} (h : i ≤ j) (hj : j ≤ s.R) :
    s.grid.b i ≤ s.grid.b j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (s.grid.step j hj).le

lemma positive (s : Schedule) (j : Fin s.R) : 0 < s.duration j :=
  Nat.zero_lt_of_lt (s.grid.step _ j.isLt)

theorem strict (s : Schedule) : StrictMono s.duration := by
  intro i j h
  exact (monotone s (show i.val+1 ≤ j.val from h) j.isLt.le).trans_lt
    (s.grid.step _ j.isLt)

lemma last (s : Schedule) : s.duration s.terminal = s.grid.b s.R := by
  rw [Schedule.duration,Schedule.terminal,Fin.val_mk,Nat.sub_add_cancel s.law.pos]

lemma terminal_max (s : Schedule) (j : Fin s.R) : j ≤ s.terminal :=
  show j.val ≤ s.R-1 by omega

/-- `survival` is given by `∑ j : Fin s.R, if i < s.duration j then s.q j else 0`. -/
def survival (s : Schedule) (i : ℕ) :=
  ∑ j : Fin s.R, if i < s.duration j then s.q j else 0

lemma grouped (s : Schedule) {k : ℕ} (hk : k < s.R) {i : ℕ}
    (hi : i ∈ Ico (s.grid.b k) (s.grid.b (k + 1))) :
    survival s i = StopTail.tail s.R s.q k := by
  have h : Ico k s.R = (range s.R).filter (fun j => k ≤ j) := by
    ext j
    simp [and_comm]
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  rw [survival,StopTail.tail,h,sum_filter,sum_range]
  apply sum_congr rfl
  intro j _
  by_cases hj : k ≤ j.val
  · rw [ite_eq_left hj]
    exact ite_eq_left
      (hb.trans_le (monotone s (Nat.succ_le_succ hj) j.isLt))
  · rw [ite_eq_right hj]
    exact ite_eq_right
      (not_lt.mpr ((monotone s (Nat.lt_of_not_ge hj) hk.le).trans ha))

lemma partial_signal (s : Schedule) (k : ℕ) (hk : k ≤ s.R) :
    (∑ i ∈ range (s.grid.b k), Real.sqrt (survival s i)) =
      ∑ j ∈ range k, s.grid.width j * Real.sqrt (StopTail.tail s.R s.q j) := by
  induction k with
  | zero => simp [s.grid.origin]
  | succ k ih =>
    have he := s.grid.step k hk
    rw [← sum_range_add_sum_Ico _ he.le,ih (by omega),sum_range_succ]
    congr 1
    rw [show (∑ i ∈ Ico (s.grid.b k) (s.grid.b (k+1)), Real.sqrt (survival s i)) =
      ∑ _i ∈ Ico (s.grid.b k) (s.grid.b (k+1)), Real.sqrt (StopTail.tail s.R s.q k) from
      sum_congr rfl fun i hi => congrArg _ (grouped s hk hi)]
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub he.le,Grid.width]

theorem sum_survival {N : ℕ} (s : Schedule) (h : s.grid.b s.R ≤ N) :
    (∑ i ∈ range N, Real.sqrt (survival s i)) = s.H := by
  have he : ∀ i, s.grid.b s.R ≤ i → survival s i = 0 := by
    intro i hi
    exact sum_eq_zero fun j _ => ite_eq_right
      (not_lt.mpr ((monotone s j.isLt le_rfl).trans hi))
  rw [← sum_range_add_sum_Ico _ h,partial_signal s s.R le_rfl,s.signal,
    sum_eq_zero (fun i hi => by rw [he i (mem_Ico.mp hi).1,Real.sqrt_zero]),add_zero]

end Endpoint
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
