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

public import Papers.quantum_learning_and_measurement.OrderDomain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A rational certificate of the fixed-order upper endpoint
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {a b c r : ℝ}

/-- The weighted inequality is valid even on either closed face. -/
theorem slice_squares (q : Slice a b c r) (x y : ℝ) :
    4*r*(x+y) ≤ a*x^2 + b*y^2 + 2*c := by
  rcases (mul_nonneg q.left q.pair).eq_or_lt with h|h
  · have hr : r = 0 := by
      rcases (add_nonneg q.left q.pair).eq_or_lt with h'|h'
      · exact q.zero h'.symm
      have ht := q.cone
      rw [← h, zero_mul] at ht
      nlinarith [nonpos_of_mul_nonpos_right ht (by linarith : 0 < 2*(a+b))]
    rw [hr]
    nlinarith only [mul_nonneg q.left (sq_nonneg x), mul_nonneg q.pair (sq_nonneg y),
      q.middle]
  apply le_of_mul_le_mul_left _ h
  nlinarith only [mul_nonneg q.pair (sq_nonneg (a*x-2*r)),
    mul_nonneg q.left (sq_nonneg (b*y-2*r)), q.cone]

/-- Rational underestimates for the two square roots suffice. -/
theorem slice_bound (q : Slice a b c r) {t : ℝ} (ht : |t| ≤ r)
    (A B C T U x y : ℝ)
    (h : 0 ≤ 2 * U - C) (hx : (2 * U - C) * x ^ 2 ≤ 2 * U - A)
    (hy : (2 * U - C) * y ^ 2 ≤ 2 * U - B) (hp : |T| ≤ 4 * (2 * U - C) * (x + y)) :
    a*A + b*B + 2*c*C + t*T ≤ U := by
  have hs := mul_le_mul_of_nonneg_left (slice_squares q x y) h
  have hk : t*T ≤ r*(4*(2*U-C)*(x+y)) := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht hp (abs_nonneg _) q.edge)
  nlinarith only [hs,hk,mul_le_mul_of_nonneg_left hx q.left,
    mul_le_mul_of_nonneg_left hy q.pair,congrArg (fun z : ℝ => 2*U*z) q.trace]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
