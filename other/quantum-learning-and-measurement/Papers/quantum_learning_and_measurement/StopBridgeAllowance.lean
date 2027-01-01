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

public import Papers.quantum_learning_and_measurement.StopBridgeFunded

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

namespace Budget
variable {x c : ℝ} {t₀ b₀ B₀ : ℕ}


/-- `Large` is given by `128 ≤ Real.log m`. -/
def Large (m : ℕ) := 128 ≤ Real.log m

/-- `allowance` is given by `⌊logScale m / 64⌋₊`. -/
def allowance (m : ℕ) := ⌊logScale m / 64⌋₊

/-- `start` is given by `⟨m,allowance m,m/4⟩`. -/
def start (m : ℕ) : State := ⟨m,allowance m,m/4⟩

namespace Large

variable (h : Large m)

include h

lemma log_pos : 0 < Real.log m := by unfold Large at h; linarith

lemma log_eight : 8 ≤ Real.log m := by unfold Large at h; linarith

lemma log_one : 1 ≤ Real.log m := by unfold Large at h; linarith

lemma positive : 0 < m := Nat.pos_of_ne_zero fun he => by norm_num [Large,he] at h

lemma real_pos : 0 < (m:ℝ) := Nat.cast_pos.mpr h.positive

lemma size : 20 ≤ m := by
  have hh := Real.log_le_sub_one_of_pos h.real_pos
  have he : (20:ℝ) ≤ m := by unfold Large at h; linarith
  exact_mod_cast he

lemma scale_pos : 0 < logScale m := mul_pos h.real_pos h.log_pos

lemma scale_min : 128 ≤ logScale m :=
  le_trans h (le_mul_of_one_le_left h.log_pos.le (Nat.one_le_cast.mpr h.positive))

lemma upper : (allowance m:ℝ) ≤ logScale m / 64 :=
  Nat.floor_le (div_nonneg h.scale_pos.le (by norm_num))

lemma lower : logScale m / 128 ≤ (allowance m:ℝ) := by
  have hh := Nat.lt_floor_add_one (logScale m / 64)
  unfold allowance
  linarith [h.scale_min]

lemma allowance_pos : 0 < (allowance m:ℝ) :=
  (div_pos h.scale_pos (by norm_num : (0:ℝ)<128)).trans_le h.lower

lemma allowance_nat : 0 < allowance m := Nat.cast_pos.mp h.allowance_pos

lemma allowance_sq : (allowance m:ℝ) ≤ (m:ℝ)^2 / 64 := by
  refine h.upper.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [logScale,sq]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos h.real_pos).trans
    (sub_le_self _ zero_le_one)) h.real_pos.le

lemma length_bound (hb : b ≤ allowance m) : (b.sqrt:ℝ) ≤ (m:ℝ) / 8 := by
  refine (root_floor b).trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  refine (Nat.cast_le.mpr hb).trans (h.allowance_sq.trans_eq ?_)
  ring

lemma length_nat (hb : b ≤ allowance m) : b.sqrt ≤ m := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  linarith [h.length_bound hb,h.real_pos]

lemma room : 2*(allowance m:ℝ) ≤ drift m * ((m/4:ℕ):ℝ) := by
  have hn : (m:ℝ)/5 ≤ ((m/4:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    have := h.size
    exact_mod_cast (by omega : m ≤ m/4*5)
  have hd : Real.log m/6 ≤ drift m := by
    rw [drift]
    unfold Large at h
    linarith
  refine le_trans ?_ (mul_le_mul hd hn (by positivity) (drift_nonneg h.log_eight))
  have hh := h.upper
  have hp := h.scale_pos
  unfold logScale at hh hp
  linarith

lemma log_sq : Real.log m ^ 2 ≤ 4 * (m:ℝ) := by
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos h.real_pos)
  rw [Real.log_sqrt h.real_pos.le] at hh
  have he := pow_le_pow_left₀ h.log_pos.le
    (show Real.log m ≤ 2*√(m:ℝ) by linarith) 2
  rw [mul_pow,Real.sq_sqrt h.real_pos.le] at he
  norm_num at he
  exact he

end Large

end Budget
end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
