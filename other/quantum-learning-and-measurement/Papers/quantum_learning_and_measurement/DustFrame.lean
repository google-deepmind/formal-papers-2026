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

public import Papers.quantum_learning_and_measurement.DustLength

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The projection of the integrated shear in its compressive frame
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain

open Set MeasureTheory
open scoped ComplexConjugate

open scoped Real

/-- `magnitude` is given by `‖shear earth finish‖`. -/
def magnitude := ‖shear earth finish‖
/-- `axis` is given by `Circle.exp ((-shear earth finish).arg/2)`. -/
def axis := Circle.exp ((-shear earth finish).arg/2)

theorem angle_double (θ : ℝ) : (Circle.exp θ : ℂ)^2 = (Circle.exp (2*θ) : ℂ) := by
  rw [two_mul,Circle.exp_add,Circle.coe_mul,sq]

theorem axis_square : (magnitude:ℂ) * (axis:ℂ)^2 = -shear earth finish := by
  rw [axis,angle_double,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Circle.coe_exp]
  simpa only [magnitude,norm_neg] using Complex.norm_mul_exp_arg_mul_I (-shear earth finish)

theorem compression_axis : shear earth finish * conj (axis:ℂ)^2 = -(magnitude:ℂ) := by
  have he : (axis:ℂ)*conj (axis:ℂ) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow,Complex.ofReal_one]
  calc
    _ = -((magnitude:ℂ)*(axis:ℂ)^2)*conj (axis:ℂ)^2 := by rw [axis_square,neg_neg]
    _ = -(magnitude:ℂ)*((axis:ℂ)*conj (axis:ℂ))^2 := by ring
    _ = _ := by rw [he,one_pow,mul_one]

theorem radial_projection (θ : ℝ) :
    (alignment (ray axis θ)).re = -(magnitude * Real.cos (2*θ)) := by
  rw [alignment,ray,rotation_apply,map_mul,mul_pow,← mul_assoc,compression_axis,← map_pow,
    angle_double,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.I_re,
    Complex.I_im,Complex.neg_im,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem radial_square (θ : ℝ) :
    ‖leading (ray axis θ)‖^2 = 1 + magnitude^2 - 2*magnitude*Real.cos (2*θ) := by
  rw [squared_response,ray_unit,radial_projection]
  unfold magnitude
  ring

end QuantumLearning.Receiver.Grain


end

end Papers.quantum_learning_and_measurement
