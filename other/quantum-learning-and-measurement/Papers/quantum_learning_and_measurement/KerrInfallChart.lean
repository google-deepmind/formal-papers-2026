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

public import Papers.quantum_learning_and_measurement.KerrInfallData

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bounds on the horizon interval and the polar contribution to the proper time
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Timing

open Set Filter Topology
open MeasureTheory
open scoped Real

/-- `corr` is given by `spin^2 * (Real.sin (latitude u x))^2`. -/
def corr (u : Momentum) (x : ℝ) := spin^2 * (Real.sin (latitude u x))^2

theorem exterior_radius : horizon spin ∈ Icc 1.71414 1.71415 := by
  have p := Real.sq_sqrt (show 0 ≤ 1-spin^2 by norm_num [spin])
  have q := Real.sqrt_nonneg (1-spin^2)
  unfold horizon spin at *
  constructor <;> nlinarith only [p,q]

theorem chart_inclusion {x : ℝ} (hx : x ∈ Icc 0 atH) : x ∈ chart := by
  exact chart_domain.cv.ordConnected.out chart_domain.zero horizon_interior.2.1 hx

theorem exterior_interval {x : ℝ} (hx : x ∈ Icc 0 atH) :
    radius x ∈ Icc 1.7 3800 := by
  unfold radius start
  have hh := hx.2
  unfold atH start at hh
  constructor <;> linarith only [exterior_radius.1,hh,hx.1]

theorem polar_limit {u : Momentum} (p : Example u) {x : ℝ} (hx : x ∈ Icc 0 atH) :
    corr u x ∈ Icc 0 0.00003 := by
  have h₁ := (phase_bounds p.toDrop (chart_inclusion hx)).2.1
  have h₂ : latPhase u x ^ 2 ≤ 4 := by
    rw [abs_lt] at h₁
    nlinarith only [h₁.1,h₁.2]
  have h₃ : Real.sin (latitude u x)^2 ≤ latitude u x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have h₄ : latitude u x^2 ≤ 0.000015*4 := by
    unfold latitude
    rw [mul_pow]
    exact mul_le_mul p.small h₂ (sq_nonneg _) (by norm_num)
  unfold corr spin
  exact ⟨by positivity,by linarith only [h₃,h₄]⟩

end QuantumLearning.Tidal.Flow.Timing


end

end Papers.quantum_learning_and_measurement
