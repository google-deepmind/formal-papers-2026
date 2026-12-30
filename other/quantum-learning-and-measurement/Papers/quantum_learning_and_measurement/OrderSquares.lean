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

public import Papers.quantum_learning_and_measurement.OrderNecessary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two circuits at either value of the last input
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {a b c r : ℝ}

/-- `energy` is given by `a*x^2 + b*y^2 + c*(u^2+v^2) + 2*r*(x-y)*(u+v)`. -/
def energy (a b c r x y u v : ℝ) :=
  a*x^2 + b*y^2 + c*(u^2+v^2) + 2*r*(x-y)*(u+v)

theorem isolated (q : Slice a b c r) (h : a * b = 0) : r = 0 := by
  rcases (add_nonneg q.left q.pair).eq_or_lt with hs|hs
  · exact q.zero hs.symm
  have hh := q.cone
  rw [h,zero_mul] at hh
  have hr := nonpos_of_mul_nonpos_right hh (by linarith : 0 < 2*(a+b))
  nlinarith

theorem energy_nonneg (q : Slice a b c r) (x y u v : ℝ) :
    0 ≤ energy a b c r x y u v := by
  rcases (mul_nonneg q.left q.pair).eq_or_lt with h|h
  · rw [isolated q h.symm, energy]
    have ha := q.left
    have hb := q.pair
    have hc := q.middle
    simp only [mul_zero, zero_mul,add_zero]
    positivity
  have hs : 0 ≤ a*b*c-2*(a+b)*r^2 := sub_nonneg.mpr q.cone
  have ht : 0 ≤ a*b*c := mul_nonneg h.le q.middle
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(a*b) by positivity)
  rw [show 2*(a*b)*energy a b c r x y u v =
      2*b*(a*x+r*(u+v))^2 + 2*a*(b*y-r*(u+v))^2 +
      (a*b*c-2*(a+b)*r^2)*(u+v)^2 + (a*b*c)*(u-v)^2 by unfold energy; ring]
  have ha := q.left
  have hb := q.pair
  positivity

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
