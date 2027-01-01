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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Angular distance from chord distance on the unit sphere
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


open InnerProductGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x y : H}

theorem tangent {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ π / 2) :
    a * Real.cos a ≤ Real.sin a := by
  rcases hb.eq_or_lt with rfl|hl
  · rw [Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero]
    norm_num
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hl⟩
  rw [← le_div_iff₀ hc,← Real.tan_eq_sin_div_cos]
  exact Real.le_tan ha hl

theorem cos_eq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (angle x y) = 1 - ‖x-y‖^2/2 := by
  rw [norm_sub_sq_real,cos_angle,hx,hy]
  ring

theorem half_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    2*Real.sin (angle x y/2) = ‖x-y‖ := by
  have hn := angle_nonneg x y
  have hl := angle_le_pi x y
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ angle x y/2 by linarith) (by linarith)
  have hb := Real.cos_two_mul' (angle x y/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_eq hx hy] at hb
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  linarith only [hb,Real.sin_sq_add_cos_sq (angle x y/2)]

theorem angle_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ ‖x-y‖ + π/2 * ‖x-y‖^2 := by
  have hn := angle_nonneg x y
  have hl := angle_le_pi x y
  have hp : 0 ≤ angle x y/2 := by positivity
  have ha := mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi hp hl (by linarith)) hn
  rw [cos_eq hx hy] at ha
  have ht := tangent hp (by linarith)
  linarith only [ha,ht,half_chord hx hy,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x-y‖)]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
