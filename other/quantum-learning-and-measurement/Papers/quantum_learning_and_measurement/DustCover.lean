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

public import Papers.quantum_learning_and_measurement.DustSector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# At least one of four rotations points into the compressed region
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate


/-- `tilt` is given by `rotation turn`. -/
def tilt := rotation turn
/-- `inward` is given by `{z : ℂ | (alignment z).re ≤ -threshold z}`. -/
def inward := {z : ℂ | (alignment z).re ≤ -threshold z}

theorem tilt_re (z : ℂ) : (alignment (tilt z)).re = (alignment z).im := by
  rw [tilt,rotation_step]
  simp

theorem tilt_im (z : ℂ) : (alignment (tilt z)).im = -(alignment z).re := by
  rw [tilt,rotation_step]
  simp

theorem component (a b c : ℝ) (h : 2 * c ^ 2 ≤ a * a + b * b) :
    a ≤ -c ∨ b ≤ -c ∨ -a ≤ -c ∨ -b ≤ -c := by
  by_contra! h'
  obtain ⟨p,q,r,s⟩ := h'
  have ha := mul_pos (show 0 < c+a by linarith) (show 0 < c-a by linarith)
  have hb := mul_pos (show 0 < c+b by linarith) (show 0 < c-b by linarith)
  nlinarith only [h,ha,hb]

theorem four_choices (z : ℂ) :
    z ∈ inward ∨ tilt z ∈ inward ∨ tilt (tilt z) ∈ inward ∨ tilt (tilt (tilt z)) ∈ inward := by
  have h := radial_bound z
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  have h0 (w : ℂ) : threshold (tilt w) = threshold w := rotate_threshold w
  simp only [inward,mem_ofPred_eq,tilt_re,tilt_im,h0]
  exact component _ _ _ h

theorem inward_meas : MeasurableSet inward := by
  apply measurableSet_le
  · exact (show Continuous (fun z => (alignment z).re) by unfold alignment; fun_prop).measurable
  · exact (show Continuous (fun z => -threshold z) by unfold threshold; fun_prop).measurable

/-- `band` is given by `Metric.closedBall (0:ℂ) b \ Metric.closedBall 0 a`. -/
def band (a b : ℝ) := Metric.closedBall (0:ℂ) b \ Metric.closedBall 0 a
/-- `sector` is given by `band a b ∩ inward`. -/
def sector (a b : ℝ) := band a b ∩ inward

theorem band_iff {z : ℂ} {a b : ℝ} : z ∈ band a b ↔ a < ‖z‖ ∧ ‖z‖ ≤ b := by
  simp only [band,mem_sdiff,Metric.mem_closedBall,dist_zero_right,not_le,and_comm]

theorem tilt_band {z : ℂ} {a b : ℝ} (hz : z ∈ band a b) : tilt z ∈ band a b := by
  rw [band_iff,LinearIsometryEquiv.norm_map]
  exact band_iff.mp hz

theorem sector_meas (a b : ℝ) : MeasurableSet (sector a b) :=
  (measurableSet_closedBall.diff measurableSet_closedBall).inter inward_meas

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
