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

public import Papers.quantum_learning_and_measurement.KerrTimeBounds
public import Papers.quantum_learning_and_measurement.KerrTurnRate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An antiderivative that bounds both elapsed return times
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `arc` is given by `Real.arctan (x / Real.sqrt b) / Real.sqrt b`. -/
def arc (b x : ℝ) := Real.arctan (x / Real.sqrt b) / Real.sqrt b

theorem arc_deriv {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasDerivAt (arc b) (1/(b+x^2)) x := by
  have hs := Real.sqrt_pos.mpr hb
  have hg := Real.sq_sqrt hb.le
  unfold arc
  convert (((hasDerivAt_id' x).div_const (Real.sqrt b)).arctan).div_const (Real.sqrt b) using 1
  rw [div_pow,hg]
  field_simp
  exact hg

/-- `antideriv` is given by `Real.sqrt 2 * ((turn l + inner l/2)*x + x^3/3 + k * inner l ^ 2 * arc
(turn l) x)`. -/
def antideriv (l k x : ℝ) :=
  Real.sqrt 2 * ((turn l + inner l/2)*x + x^3/3 + k * inner l ^ 2 * arc (turn l) x)

variable {l : ℝ}

theorem turn_pos (h : incoming l) : 0 < turn l := by
  linarith only [(roots_order h).2.2.1]

theorem antideriv_rate (h : incoming l) (k x : ℝ) :
    HasDerivAt (antideriv l k) (comparison l k x) x := by
  have ha := (hasDerivAt_id' x).const_mul (turn l + inner l/2)
  have hb := ((hasDerivAt_id' x).pow 3).div_const 3
  have hc := (arc_deriv (turn_pos h) x).const_mul (k * inner l ^ 2)
  unfold antideriv
  convert ((ha.add hb).add hc).const_mul (Real.sqrt 2) using 1
  unfold comparison swing
  norm_num
  ring

theorem arc_bounds (h : incoming l) :
    0.7 ≤ 2 * arc (turn l) (extent l) ∧ 2 * arc (turn l) (extent l) ≤ 1 := by
  have ht := turn_pos h
  have ht₁ := (roots_order h).2.2.1
  have ht₂ : turn l < 16.8 := by
    rcases h with rfl|rfl
    · linarith only [exact_turns.1.2]
    · linarith only [exact_turns.2.2]
  have hs := Real.sqrt_pos.mpr ht
  have hs₁ : 3.8 < Real.sqrt (turn l) := by nlinarith [Real.sq_sqrt ht.le]
  have hs₂ : Real.sqrt (turn l) < 4.1 := by nlinarith [Real.sq_sqrt ht.le]
  have he : 60 < extent l := by
    unfold extent start
    nlinarith [Real.sqrt_nonneg (3800 - turn l),Real.sq_sqrt (show 0 ≤ 3800-turn l by linarith)]
  have he₀ : 0 < extent l := by linarith
  have hr : 0 < extent l / Real.sqrt (turn l) := by positivity
  have hr' : (extent l / Real.sqrt (turn l))⁻¹ < 0.07 := by
    rw [inv_div,div_lt_iff₀ he₀]
    linarith only [hs₂,he]
  have hu := Real.arctan_lt_pi_div_two (extent l / Real.sqrt (turn l))
  have hd := Real.arctan_lt_self (inv_pos.mpr hr)
  rw [Real.arctan_inv_of_pos hr] at hd
  unfold arc
  rw [← mul_div_assoc]
  constructor
  · rw [le_div_iff₀ hs]
    linarith only [hd,hr',hs₂,Real.pi_gt_d2]
  · rw [div_le_iff₀ hs]
    linarith only [hu,hs₁,Real.pi_lt_d2]

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
