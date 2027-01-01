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

public import Papers.quantum_learning_and_measurement.RetryGeometry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Error and call prices for a one-call retry branch -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

/-- `denom` is given by `k^2 + 3`. -/
def denom (k : ℝ) : ℝ := k^2 + 3
/-- `w` is given by `(2*k+2)/denom k`. -/
def w (k : ℝ) : ℝ := (2*k+2)/denom k
/-- `rate` is given by `(x-w k)/(y-w k)`. -/
def rate (k : ℝ) : ℝ := (x-w k)/(y-w k)
/-- `cleanError` is given by `(1-rate k)*3/denom k`. -/
def cleanError (k : ℝ) : ℝ := (1-rate k)*3/denom k
/-- `noise` is given by `1/200000`. -/
def noise : ℝ := 1/200000
/-- `errorCap` is given by `cleanError k + (2+rate k)*noise`. -/
def errorCap (k : ℝ) : ℝ := cleanError k + (2+rate k)*noise
/-- `retryCap` is given by `rate k + 2*noise`. -/
def retryCap (k : ℝ) : ℝ := rate k + 2*noise

lemma denom_pos (k : ℝ) : 0 < denom k := by unfold denom; positivity

lemma x_exact : x = 2483117923/171536557923 := by norm_num [x,b,a]

lemma h_bounds : 86289660/100000000 < h ∧ h < 86289661/100000000 := by
  have he : h*c = (a/2)*c + a*(1-a^2) := by
    have hc := positive_c
    unfold h v
    field_simp
    ring
  unfold a at he
  constructor
  · apply lt_of_mul_lt_mul_right _ positive_c.le
    linarith [c_bounds.2]
  · apply lt_of_mul_lt_mul_right _ positive_c.le
    linarith [c_bounds.1]

lemma y_bounds : 659454/1000000 < y ∧ y < 659455/1000000 := by
  unfold y
  obtain ⟨lo,hi⟩ := h_bounds
  have hh : 0 ≤ h := by linarith
  constructor
  · nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 86289660/100000000) lo]
  · nlinarith [mul_self_lt_mul_self hh hi]

lemma x_pos : 0 < x := by rw [x_exact]; norm_num
lemma x_lt_y : x < y := by rw [x_exact]; linarith [y_bounds.1]
lemma x_lt_one : x < 1 := by rw [x_exact]; norm_num

lemma rate_unit {k : ℝ} (hk : w k < x) : 0 < rate k ∧ rate k < 1 := by
  have hn : 0 < y - w k := sub_pos.mpr (hk.trans x_lt_y)
  exact ⟨div_pos (sub_pos.mpr hk) hn, (div_lt_one hn).mpr (sub_lt_sub_right x_lt_y _)⟩

lemma rate_split {k : ℝ} (hk : w k < x) : (1-rate k)*w k + rate k*y = x := by
  have hn : 0 < y - w k := sub_pos.mpr (hk.trans x_lt_y)
  unfold rate
  field_simp
  ring

lemma rate_box (k l u : ℝ) (hk : w k < x) (hl : 0 < l) (hu : 0 < u)
    (hlo : l * (659455 / 1000000 - w k) < x - w k)
    (hhi : x - w k < u * (659454 / 1000000 - w k)) :
    l < rate k ∧ rate k < u := by
  have hn : 0 < y - w k := sub_pos.mpr (hk.trans x_lt_y)
  exact ⟨(lt_div_iff₀ hn).mpr ((mul_lt_mul_of_pos_left
    (sub_lt_sub_right y_bounds.2 _) hl).trans hlo),
    (div_lt_iff₀ hn).mpr (hhi.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right y_bounds.1 _) hu))⟩

lemma admissible186 : w 186 < x := by norm_num [w,denom,x_exact]

lemma box186 : 5652/1000000 < rate 186 ∧ rate 186 < 5653/1000000 := by
  apply rate_box _ _ _ admissible186 <;> norm_num [x_exact,w,denom]

theorem robust186 : errorCap 186 < 97/1000000 ∧ retryCap 186 < 57/10000 := by
  unfold errorCap retryCap cleanError denom noise
  obtain ⟨lo,hi⟩ := box186
  constructor <;> linarith

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
