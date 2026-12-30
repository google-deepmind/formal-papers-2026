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

public import Papers.quantum_learning_and_measurement.KerrCrossing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The outer horizon, the forward generator condition and the proper-time bound
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- `horizon` is given by `1 + Real.sqrt (1-a^2)`. -/
def horizon (a : ℝ) := 1 + Real.sqrt (1-a^2)
/-- `limitTime` is given by `8/3 * (R*Real.sqrt R - horizon a*Real.sqrt (horizon a))`. -/
def limitTime (a R : ℝ) := 8/3 * (R*Real.sqrt R - horizon a*Real.sqrt (horizon a))

theorem horizon_bounds (a : ℝ) : horizon a ∈ Icc 1 2 := by
  have h : Real.sqrt (1-a^2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [sq_nonneg a]
  unfold horizon
  constructor <;> linarith [Real.sqrt_nonneg (1-a^2)]

theorem horizon_root {a : ℝ} (ha : a ^ 2 ≤ 1) :
    (horizon a)^2-2*horizon a+a^2 = 0 := by
  unfold horizon
  linarith only [Real.sq_sqrt (sub_nonneg.mpr ha)]

/-- Physical inputs to the sufficient condition in the paper. -/
structure Permit (a R e l q : ℝ) : Prop where
  /-- `Permit.spin` has type `a^2 ≤ 1`. -/
  spin : a^2 ≤ 1
  /-- `Permit.start` has type `2 < R`. -/
  start : 2 < R
  /-- `Permit.positive` has type `0 < e`. -/
  positive : 0 < e
  /-- `Permit.energy` has type `1-1/(2*R) ≤ e^2`. -/
  energy : 1-1/(2*R) ≤ e^2
  /-- `Permit.carter` has type `0 ≤ q`. -/
  carter : 0 ≤ q
  /-- `Permit.angle` has type `l^2+q ≤ 1`. -/
  angle : l^2+q ≤ 1

variable {a R e l q : ℝ}

theorem future_generator (h : Permit a R e l q) :
    0 < e-a*l/(2*horizon a) := by
  have hR := h.start
  have hB := (horizon_bounds a).1
  have ha := h.spin
  have hl : l^2 ≤ 1 := by linarith only [h.angle,h.carter]
  have hal : a*l ≤ 1 := by nlinarith [sq_nonneg (a-l)]
  have hb : 1/(2*R) ≤ 1/4 := by
    rw [div_le_iff₀ (by linarith : 0 < 2*R)]
    linarith
  have he : 1/2 < e := by nlinarith only [h.positive,h.energy,hb]
  have hu : a*l/(2*horizon a) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 2*horizon a)]
    linarith
  linarith

theorem no_zero (h : Permit a R e l q) {r : ℝ} (hr : r ∈ Icc (horizon a) R) :
    0 < radial a e l q r := by
  have h₁ := (horizon_bounds a).1.trans hr.1
  have h₂ : 0 < r := by linarith
  exact lt_of_lt_of_le (by positivity)
    (capture_margin h.spin h.start.le h₁ hr.2 h.energy h.carter h.angle)

theorem time_pos (h : 2 < R) (a : ℝ) : 0 < limitTime a R := by
  have hb := horizon_bounds a
  have ht := hb.2.trans_lt h
  have hh : 0 < horizon a := lt_of_lt_of_le zero_lt_one hb.1
  unfold limitTime
  apply mul_pos (by norm_num)
  apply sub_pos.mpr
  exact (mul_lt_mul_of_pos_right ht (Real.sqrt_pos.mpr hh)).trans_le
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.le) (hh.trans ht).le)

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
