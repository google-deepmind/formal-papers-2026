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

public import Papers.quantum_learning_and_measurement.StopBridgeHalfInverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

open Complex (I)

theorem circle_add (a b : ℝ) : circle (a+b) = circle a * circle b := by
  simp only [circle_exp,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem circle_pi : circle π = -1 := by rw [circle_exp,Complex.exp_pi_mul_I]

theorem circle_trig (a : ℝ) : circle a = cos a + sin a * I := by
  rw [circle_exp,Complex.exp_ofReal_mul_I]

theorem circle_not_zero (a : ℝ) : circle a ≠ 0 := by rw [circle_exp];exact Complex.exp_ne_zero _

theorem arctan_sin (a : ℝ) : sin (arctan a) = a * cos (arctan a) := by
  have he := tan_arctan a
  rw [tan_eq_sin_div_cos] at he
  exact (div_eq_iff (cos_arctan_pos a).ne').mp he

theorem cayley (a : ℝ) :
    circle (2 * arctan a) = (1 + I*(a:ℂ))/(1 - I*(a:ℂ)) := by
  have hh : circle (2 * arctan a) * circle (-(arctan a)) = circle (arctan a) := by
    rw [← circle_add,show 2*arctan a + -arctan a = arctan a by ring]
  rw [eq_div_iff (circle_not_zero _) |>.mpr hh]
  rw [circle_trig (arctan a),circle_trig (-(arctan a)),cos_neg,sin_neg,arctan_sin,
    Complex.ofReal_neg,Complex.ofReal_mul]
  have he : (cos (arctan a) : ℂ) ≠ 0 := by exact_mod_cast (cos_arctan_pos a).ne'
  rw [show (cos (arctan a):ℂ) + (a:ℂ)*cos (arctan a) * I =
      cos (arctan a) * (1 + I*(a:ℂ)) by ring,
    show (cos (arctan a):ℂ) + -((a:ℂ)*cos (arctan a)) * I =
      cos (arctan a) * (1 - I*(a:ℂ)) by ring,mul_div_mul_left _ _ he]

theorem cayley_cos (a : ℝ) : cos (2 * arctan a) = (1 - a^2)/(1+a^2) := by
  rw [← circle_re,cayley,Complex.div_re,Complex.normSq_apply]
  simp
  ring

theorem cayley_arc (a : ℝ) :
    circle (π-2 * arctan a) = -(1 - I*(a:ℂ))/(1 + I*(a:ℂ)) := by
  rw [show π-2 * arctan a = π+2*arctan (-a) by rw [arctan_neg];ring,circle_add,circle_pi,
    cayley,Complex.ofReal_neg,mul_neg,sub_neg_eq_add,neg_one_mul,neg_div,sub_eq_add_neg]

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
