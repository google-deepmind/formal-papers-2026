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

public import Papers.quantum_learning_and_measurement.KerrLatitude

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Proper-time quadrature from the radial and polar solutions
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- `sigma` is given by `(radius x)^2+spin^2*(Real.sin (latitude u x))^2`. -/
def sigma (u : Momentum) (x : ℝ) :=
  (radius x)^2+spin^2*(Real.sin (latitude u x))^2
/-- `properRate` is given by `sigma u x * minoRate u x`. -/
def properRate (u : Momentum) (x : ℝ) := sigma u x * minoRate u x
/-- `proper` is given by `primitive (properRate u)`. -/
def proper (u : Momentum) := primitive (properRate u)
/-- `distanceAt` is given by `solve chart (properRate u)`. -/
def distanceAt (u : Momentum) := solve chart (properRate u)

variable {u : Momentum} {x : ℝ}

theorem latitude_cont (p : Drop u) : ContinuousOn (latitude u) chart :=
  continuousOn_of_forall_continuousAt (fun _ hx => (latitude_rate p hx).continuousAt)

theorem sigma_cont (p : Drop u) : ContinuousOn (sigma u) chart :=
  (radius_cont.pow 2).continuousOn.add (continuousOn_const.mul
      ((Real.continuous_sin.comp_continuousOn (latitude_cont p)).pow 2))

theorem sigma_bound (u : Momentum) (h : x ∈ chart) :
    0 < sigma u x ∧ sigma u x ≤ 2*radius x^2 := by
  have hr := radius_pos h
  have hh := (chart_bounds h).1
  have ht := Real.sin_sq_add_cos_sq (latitude u x)
  unfold sigma spin
  exact ⟨by positivity,by nlinarith [sq_nonneg (Real.cos (latitude u x))]⟩

theorem proper_reg (p : Drop u) : Regular chart (properRate u) :=
  ⟨chart_domain,(sigma_cont p).mul (mino_reg p).cont,
    fun x hx => mul_pos (sigma_bound u hx).1 ((mino_reg p).pos x hx)⟩

theorem proper_max (p : Drop u) (h : x ∈ chart) :
    properRate u x ≤ 4*Real.sqrt (radius x) := by
  have hr := radius_pos h
  have hp := Real.sqrt_pos.mpr hr
  have h₀ := (mino_reg p).pos x h
  have hb := mul_le_mul (sigma_bound u h).2 (mino_max p h) h₀.le (by positivity)
  refine hb.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have e : 4*Real.sqrt (radius x) * (radius x*Real.sqrt (radius x)) = 4*radius x^2 := by
    linear_combination 4*radius x * Real.sq_sqrt hr.le
  rw [e]
  linarith only [sq_nonneg (radius x)]

theorem tau_start (u : Momentum) : proper u 0 = 0 := prim_zero _

theorem tau_horizon (p : Drop u) :
    0 < proper u atH ∧ proper u atH ≤ limitTime spin start := by
  obtain ⟨ha,hb,hc⟩ := horizon_interior
  have h := proper_reg p
  have ht := primitive_strict h chart_domain.zero hb ha
  rw [prim_zero] at ht
  have key (y : ℝ) (hy : y ∈ chart) :
      HasDerivAt (fun z => -8/3*(radius z * Real.sqrt (radius z)))
        (4*Real.sqrt (radius y)) y := by
    have hd : HasDerivAt radius (-1) y := (hasDerivAt_id' y).const_sub start
    convert (radius_primitive (radius_pos hy) hd).const_mul (-8/3) using 1
    ring
  have bd := rate_comparison chart_domain h.cont key (fun _ hy => proper_max p hy)
    chart_domain.zero hb ha.le
  simp only [prim_zero,hc,show radius 0 = start by simp [radius]] at bd
  refine ⟨ht,?_⟩
  unfold limitTime proper
  linarith only [bd]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
