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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionDistance
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The action scale for equal masses and a one-diameter separation in SI units
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `diameter` is given by `15/10^7`. -/
def diameter : ℝ := 15/10^7
/-- `density` is given by `2000`. -/
def density : ℝ := 2000
/-- `mass` is given by `density * (4/3) * π * (diameter/2)^3`. -/
def mass : ℝ := density * (4/3) * π * (diameter/2)^3
/-- `inertia` is given by `mass/2 * diameter^2`. -/
def inertia : ℝ := mass/2 * diameter^2
/-- `planck` is given by `662607015/10^42`. -/
def planck : ℝ := 662607015/10^42
/-- `reduced` is given by `planck/(2*π)`. -/
def reduced : ℝ := planck/(2*π)
/-- `unitAction` is given by `inertia/(2*reduced) * (500/6) * (1/10^70)`. -/
def unitAction : ℝ := inertia/(2*reduced) * (500/6) * (1/10^70)

theorem moments :
    inertia = density*π*diameter^5/12 ∧ 39760782021/10^37 < inertia ∧
      inertia < 39760782023/10^37 := by
  unfold inertia mass diameter density
  refine ⟨by ring,?_,?_⟩
  · linarith only [Real.pi_gt_d20]
  · linarith only [Real.pi_lt_d20]

theorem scale_formula : unitAction =
    π^2 * ((2000:ℝ)/12*(15/10^7)^5 * (10^42/662607015) * (500/6) * (1/10^70)) := by
  unfold unitAction reduced planck
  rw [moments.1]
  unfold density diameter
  rw [← mul_div_assoc 2 (662607015/10^42:ℝ) (2*π),div_div_eq_mul_div]
  ring

theorem unit_bounds :
    1570968636933904618/10^79 < unitAction ∧ unitAction < 1570968636933904620/10^79 := by
  rw [scale_formula]
  have ha := pow_lt_pow_left₀ Real.pi_gt_d20 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hb := pow_lt_pow_left₀ Real.pi_lt_d20 Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
  exact ⟨by linarith only [ha],by linarith only [hb]⟩

theorem unit_pos : 0 < unitAction := lt_trans (by norm_num) unit_bounds.1

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
