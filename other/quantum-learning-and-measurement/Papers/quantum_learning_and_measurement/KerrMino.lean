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

public import Papers.quantum_learning_and_measurement.KerrInward
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The radial quadrature for Mino time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- `minoRate` is given by `1 / Real.sqrt (factor u x)`. -/
def minoRate (u : Momentum) (x : ℝ) := 1 / Real.sqrt (factor u x)
/-- `mino` is given by `primitive (minoRate u)`. -/
def mino (u : Momentum) := primitive (minoRate u)

variable {u : Momentum} {x : ℝ}

theorem radius_pos (h : x ∈ chart) : 0 < radius x :=
  lt_trans (by norm_num) (chart_bounds h).1

theorem radius_cont : Continuous radius := continuous_const.sub continuous_id'

theorem factor_pos (p : Drop u) (h : x ∈ chart) : 0 < factor u x := by
  have hr := radius_pos h
  exact lt_of_lt_of_le (by positivity) (uniform_margin p (chart_bounds h))

theorem factor_cont (u : Momentum) : Continuous (factor u) := by
  unfold factor radial radius
  fun_prop

theorem mino_reg (p : Drop u) : Regular chart (minoRate u) := by
  refine ⟨chart_domain,continuousOn_const.div (factor_cont u).sqrt.continuousOn ?_,?_⟩
  · exact fun _ hx => (Real.sqrt_pos.mpr (factor_pos p hx)).ne'
  · exact fun _ hx => one_div_pos.mpr (Real.sqrt_pos.mpr (factor_pos p hx))

theorem mino_max (p : Drop u) (h : x ∈ chart) :
    minoRate u x ≤ 0.9 / (radius x * Real.sqrt (radius x)) := by
  have hr := radius_pos h
  have hf := factor_pos p h
  have hsq : (radius x * Real.sqrt (radius x))^2 ≤ (0.9 * Real.sqrt (factor u x))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt hf.le]
    have hm : 4/3*(radius x)^3 ≤ factor u x := uniform_margin p (chart_bounds h)
    linarith only [hm,show 0 < radius x^3 by positivity]
  unfold minoRate
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact le_of_sq_le_sq hsq (by positivity)

theorem upper_primitive (h : x ∈ chart) :
    HasDerivAt (fun y => 1.8 / Real.sqrt (radius y))
      (0.9 / (radius x * Real.sqrt (radius x))) x := by
  have hr := radius_pos h
  have hd : HasDerivAt radius (-1) x := by
    simpa only using! ((hasDerivAt_id' x).const_sub start)
  have hg := (hasDerivAt_const x (1.8:ℝ)).div (hd.sqrt hr.ne') (Real.sqrt_pos.mpr hr).ne'
  convert hg using 1
  rw [Real.sq_sqrt hr.le]
  field_simp
  ring

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
