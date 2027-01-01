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

public import Papers.quantum_learning_and_measurement.StopBridgePriceSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

lemma log_three : Real.log 3 ≤ 3/2 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [Real.log_div (by norm_num) (by norm_num)] at h1
  linarith

lemma shifted_zero_lower_strong (hL : 0 < L) :
    1 + Real.log ((2*(L:ℝ)+1)/3)/2 ≤ shifted L 0 := by
  cases L with
  | zero => omega
  | succ n =>
    rw [shifted_split,Nat.cast_succ]
    have hh := log_lower n (by norm_num : (0:ℝ) ≤ 2)
    rw [show (1:ℝ)+2=3 by norm_num,show 2*(n:ℝ)+1+2 = 2*((n:ℝ)+1)+1 by ring] at hh
    linarith

lemma shifted_floor_lower (hn : 0 < n) :
    (1 + Real.log n) / 4 ≤ shifted n.sqrt 0 := by
  have hh := shifted_zero_lower_strong (Nat.sqrt_pos.mpr hn)
  rw [Real.log_div (by positivity) (by norm_num)] at hh
  have he := Real.log_le_log (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hn))
    ((root_ceil n).trans (show (n.sqrt:ℝ)+1 ≤ 2*n.sqrt+1 by
      linarith [Nat.cast_nonneg (α:=ℝ) n.sqrt]))
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at he
  linarith [log_three]

lemma center_high (hm : 0 < m) (hl : 1 ≤ Real.log m) :
    Real.log (1 + 2 * √(logScale m)) / 2 * (1 + 1 / Real.log m) ≤ center m + 5/2 := by
  have hp := zero_lt_one.trans_le hl
  have hz := logScale_one hm hl
  have hs : 1 ≤ √(logScale m) := by simpa using hz
  have hh := Real.log_le_log (show 0 < 1 + 2*√(logScale m) by positivity)
    (show 1 + 2 * √(logScale m) ≤ 3 * √(logScale m) by linarith)
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hs).ne',
    Real.log_sqrt (zero_le_one.trans hz),logScale_log hm hp] at hh
  have he : Real.log (1 + 2 * √(logScale m)) / 2 ≤ center m + 1 := by
    unfold center
    linarith [log_three]
  have ht : (center m + 1) / Real.log m ≤ 3/2 := by
    rw [div_le_iff₀ hp]
    linarith [center_le hp]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 + 1 / Real.log m)).trans ?_
  rw [mul_add,mul_one,← mul_div_assoc,mul_one]
  linarith

theorem Tree.Whole.uniform_upper (h : Whole m t) (hm : 0 < m) (hl : 1 ≤ Real.log m) :
    t.ratio ≤ center m + 5/2 := by
  rcases le_total t.declared (logScale m) with hw|hw
  · exact (h.low hm (zero_lt_one.trans_le hl) hw).trans (by linarith)
  exact (h.high hm (zero_lt_one.trans_le hl) hw).trans (center_high hm hl)

theorem all_upper (hm : 0 < m) (hl : 1 ≤ Real.log m) :
    rhoAll m ≤ center m + 5/2 := by
  obtain ⟨t,ht,he⟩ := (all_max m).1
  rw [← he]
  exact ht.uniform_upper hm hl

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
