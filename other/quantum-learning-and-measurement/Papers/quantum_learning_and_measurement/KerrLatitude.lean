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

public import Papers.quantum_learning_and_measurement.KerrPolar
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Latitude and angular velocity in the radial chart
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

open MeasureTheory

/-- `latPhase` is given by `solve band (polarRate u) (mino u x)`. -/
def latPhase (u : Momentum) (x : ℝ) := solve band (polarRate u) (mino u x)
/-- `latitude` is given by `inclination u*latPhase u x`. -/
def latitude (u : Momentum) (x : ℝ) := inclination u*latPhase u x
/-- `angular` is given by `inclination u * Real.sqrt (latitudeSq u (latPhase u x))`. -/
def angular (u : Momentum) (x : ℝ) :=
  inclination u * Real.sqrt (latitudeSq u (latPhase u x))

variable {u : Momentum} {x : ℝ}

theorem phase_bounds (p : Drop u) (h : x ∈ chart) :
    latPhase u x ∈ band ∧ |latPhase u x| < 1.5 ∧
    HasDerivAt (latPhase u) (Real.sqrt (latitudeSq u (latPhase u x))*minoRate u x) x := by
  have h₁ := mino_duration p h
  have h₂ : mino u x ∈ band := abs_lt.mp (h₁.trans (by norm_num : (1.5:ℝ) < 2))
  obtain ⟨a,_,b,c⟩ := short_inverse (polar_reg p) (fun _ hy => polar_slow p hy) h₂
  simp only [polarRate,one_div,inv_inv] at c
  exact ⟨a,b.trans_lt h₁,c.comp x (mino_rate p h)⟩

theorem latitude_rate (p : Drop u) (h : x ∈ chart) :
    HasDerivAt (latitude u) (angular u x * minoRate u x) x := by
  unfold angular
  rw [mul_assoc]
  exact (phase_bounds p h).2.2.const_mul _

theorem avoids_axis (p : Drop u) (h : x ∈ chart) :
    |latitude u x| < 1.5 ∧ 0 < Real.cos (latitude u x) := by
  have hb := (phase_bounds p h).2.1
  have hl : |latitude u x| < 1.5 := by
    unfold latitude
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inclination_lt p).le).trans_lt hb
  exact ⟨hl,Real.cos_pos_of_mem_Ioo (abs_lt.mp (hl.trans (by linarith [Real.pi_gt_three])))⟩

theorem angular_identity (p : Drop u) (h : x ∈ chart) :
    angular u x ^ 2 = carter u - flatten u * (Real.sin (latitude u x))^2 := by
  have hp := (latitude_bounds p (phase_bounds p h).1).1
  unfold angular
  rw [mul_pow,Real.sq_sqrt hp.le]
  change inclination u^2 * latitudeSq u (latPhase u x) =
    inclination u^2 - flatten u * (Real.sin (latitude u x))^2
  unfold latitudeSq latitude
  by_cases hs : inclination u = 0
  · simp [hs]
  field_simp

theorem equator_start (p : Drop u) :
    latitude u 0 = 0 ∧ angular u 0 = inclination u := by
  have h₀ : latPhase u 0 = 0 := by
    unfold latPhase mino
    rw [prim_zero,solve_zero (polar_reg p)]
  simp [latitude,angular,h₀,latitudeSq]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
