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

public import Papers.quantum_learning_and_measurement.StopBridgeFamilyBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Finset
noncomputable section
namespace QuantumLearning.StopBridge.Prices
open StopTail StopHull

variable {n m k i j L : ℕ}
variable {B : Multiset ℕ} {a b : ℕ} {t : Tree} {q : ℕ → ℝ}

/-- `logScale` is given by `(m:ℝ)*Real.log m`. -/
def logScale (m : ℕ) := (m:ℝ)*Real.log m
/-- `center` is given by `(Real.log m + Real.log (Real.log m)) / 4`. -/
def center (m : ℕ) := (Real.log m + Real.log (Real.log m)) / 4

lemma logScale_one (hm : 0 < m) (hl : 1 ≤ Real.log m) : 1 ≤ logScale m :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hm) hl

lemma logScale_log (hm : 0 < m) (hl : 0 < Real.log m) :
    Real.log (logScale m) = Real.log m + Real.log (Real.log m) := by
  rw [logScale,Real.log_mul (Nat.cast_pos.mpr hm).ne' hl.ne']

lemma center_le (hl : 0 < Real.log m) : center m ≤ Real.log m / 2 := by
  unfold center
  linarith [Real.log_le_sub_one_of_pos hl]

lemma floor_root_pos {x : ℝ} (hx : 1 ≤ x) : (0:ℝ) < ⌊√x⌋₊ := by
  exact Nat.cast_pos.mpr (Nat.le_floor (by simpa using hx))

lemma floor_root_le {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    (⌊√y⌋₊ : ℝ) / (y/x) ≤ √x := by
  have hp := hx.trans_le hy
  rw [div_le_iff₀ (div_pos hp hx),← mul_div_assoc,le_div_iff₀ hx]
  have he := Real.sqrt_le_sqrt hy
  have hh := mul_le_mul_of_nonneg_left he
    (mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
  have h1 := Real.sq_sqrt hx.le
  have h2 := Real.sq_sqrt hp.le
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg y)) hx.le).trans ?_
  linarith [congrArg (· * √y) h1,congrArg (· * √x) h2]

lemma Tree.Whole.low (h : Whole m t) (hm : 0 < m) (hl : 0 < Real.log m)
    (hw : t.declared ≤ logScale m) : t.ratio ≤ center m + 1 := by
  have hx := h.ratio_le hm (le_refl (0:ℝ))
  rw [zero_mul,zero_div,add_zero,mul_one] at hx
  have hp := (Nat.one_le_cast.mpr hm).trans h.declared
  have hh := Real.log_le_log (floor_root_pos hp)
    ((Nat.floor_le (Real.sqrt_nonneg t.declared)).trans (Real.sqrt_le_sqrt hw))
  rw [Real.log_sqrt ((zero_le_one.trans hp).trans hw),logScale_log hm hl] at hh
  refine (hx.trans (shifted_zero_upper _)).trans ?_
  unfold center
  linarith

lemma Tree.Whole.high (h : Whole m t) (hm : 0 < m) (hl : 0 < Real.log m)
    (hw : logScale m ≤ t.declared) :
    t.ratio ≤ Real.log (1 + 2 * √(logScale m)) / 2 * (1 + 1 / Real.log m) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hm
  have hz : 0 < logScale m := mul_pos hp hl
  have ht := hp.trans_le h.declared
  have hx := div_pos ht hz
  have hh := h.ratio_le hm hx.le
  have he : t.declared / logScale m * m / t.declared = 1 / Real.log m := by
    unfold logScale
    field_simp
  rw [he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (shifted_midpoint _ hx).trans (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add le_rfl ?_)) (by norm_num))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (floor_root_le hz hw) (by norm_num)

end QuantumLearning.StopBridge.Prices
end

end Papers.quantum_learning_and_measurement
