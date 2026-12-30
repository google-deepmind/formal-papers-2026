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

public import Papers.quantum_learning_and_measurement.DustAxes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual shortening of one separation and stretching of its quarter turn
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set

/-- `changeFloor` is given by `13410867/10^41`. -/
def changeFloor : ℝ := 13410867/10^41

theorem change_pos : 0 < changeFloor := by norm_num [changeFloor]

theorem real_axis_shortens {x v : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (h : Trajectory vacuum earth finish x v) (hx : x 0 = (b : ℂ)) (hv : v 0 = 0) :
    ‖x finish‖ < (1-changeFloor)*b := by
  have hu := (abs_le.mp (final_error h hx hv)).2
  rw [(leading_axes b hb.le).1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at hu
  have hc : ‖1+shear earth finish‖ + errorFraction < 1-changeFloor := by
    rw [fraction_value,changeFloor]
    linarith only [contraction_axis]
  exact (sub_le_iff_le_add'.mp hu).trans_lt (by
    rw [← add_mul]; exact mul_lt_mul_of_pos_right hc hb)

theorem imaginary_axis_extends {x v : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (h : Trajectory vacuum earth finish x v) (hx : x 0 = Complex.I * b) (hv : v 0 = 0) :
    (1+changeFloor)*b < ‖x finish‖ := by
  have hl := (abs_le.mp (final_error h hx hv)).1
  rw [(leading_axes b hb.le).2,norm_mul Complex.I,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hb] at hl
  have hc : 1+changeFloor < ‖1-shear earth finish‖ - errorFraction := by
    rw [fraction_value,changeFloor]
    linarith only [extension_axis]
  have hi := mul_lt_mul_of_pos_right hc hb
  rw [sub_mul] at hi
  linarith only [hi,hl]

theorem distance_changes (b : ℝ) (hb : 0 < b) :
    (∃ x v, Trajectory vacuum earth finish x v ∧ x 0 = (b:ℂ) ∧ v 0 = 0 ∧
      ‖x finish‖ < b - changeFloor*b) ∧
    (∃ x v, Trajectory vacuum earth finish x v ∧ x 0 = Complex.I*b ∧ v 0 = 0 ∧
      b + changeFloor*b < ‖x finish‖) := by
  obtain ⟨x,v,h,hx,hv⟩ := earth_small.from_rest b
  obtain ⟨y,u,g,hy,hu⟩ := earth_small.from_rest (Complex.I*b)
  refine ⟨⟨x,v,h,hx,hv,?_⟩,⟨y,u,g,hy,hu,?_⟩⟩
  · simpa only [sub_mul,one_mul] using real_axis_shortens hb h hx hv
  · simpa only [add_mul,one_mul] using imaginary_axis_extends hb g hy hu

theorem change_metres : 2/10^40 < changeFloor*diameter := by
  norm_num [changeFloor,diameter]

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
