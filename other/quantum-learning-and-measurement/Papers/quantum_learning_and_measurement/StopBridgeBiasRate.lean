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

public import Papers.quantum_learning_and_measurement.StopBridgeFixedError

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}

open ResetInventory
variable {s : Schedule}


/-- `tilt` is given by `10^7 / Real.log m ^ 7`. -/
def tilt (m : ℕ) := 10^7 / Real.log m ^ 7
/-- `slack` is given by `10^7 / Real.log m ^ 6`. -/
def slack (m : ℕ) := 10^7 / Real.log m ^ 6
/-- `miss` is given by `10^20 / (m * Real.log m ^ 10)`. -/
def miss (m : ℕ) := 10^20 / (m * Real.log m ^ 10)
/-- `penalty` is given by `miss m + π^2 * (pilotCost m + tailBound m)`. -/
def penalty (m : ℕ) := miss m + π^2 * (pilotCost m + tailBound m)

theorem miss_nonneg (m : ℕ) : 0 ≤ miss m := by unfold miss; positivity
theorem slack_nonneg (m : ℕ) : 0 ≤ slack m := by unfold slack; positivity
theorem penalty_nonneg (m : ℕ) : 0 ≤ penalty m := by
  unfold penalty pilotCost tailBound
  exact add_nonneg (miss_nonneg _) (by positivity)

namespace Stage
variable (h : Stage m s)
include h

theorem margin : slack m ≤ 1 / (2 * Real.log m) := by
  have hp := h.log_pos
  rw [slack,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_left₀ (by norm_num) h.logs 5
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,hp]

theorem tilt_nonneg : 0 ≤ tilt m := by
  have := h.log_pos
  unfold tilt
  positivity

theorem bias_charge (hx : |x| ≤ radius m) : (tilt m * |x|)^2 ≤ miss m := by
  have hp := h.log_pos
  have hm := h.real_pos
  have hh := h.tilt_nonneg
  refine (pow_le_pow_left₀ (mul_nonneg hh (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hx hh) 2).trans ?_
  rw [tilt,radius,tolerance,miss,mul_pow,mul_pow,div_pow,div_pow,Real.sq_sqrt hm.le]
  field_simp
  norm_num

theorem fixed_charge (hx : |x| ≤ radius m) :
    ((length m:ℝ)^2 * |x|^3 / 6)^2 ≤ miss m := by
  have hp := h.log_pos
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (h.bias_charge hx)
  have he : 16384 / Real.log m ^ 8 / 6 ≤ tilt m := by
    rw [tilt]
    field_simp
    linarith only [h.logs]
  have hh := mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (h.radius_bound hx) (by norm_num : (0:ℝ) ≤ 6)).trans he)
    (abs_nonneg x)
  rw [mul_pow,← sq_abs x] at hh
  linarith only [hh]

end Stage
end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
