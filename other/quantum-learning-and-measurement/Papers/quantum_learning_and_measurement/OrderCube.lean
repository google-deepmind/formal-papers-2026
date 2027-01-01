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
# Sharp quadratic certificates of the parallel and coherent upper endpoints
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {a b r : ℝ}

theorem diagonal_bound (q : Cube a b r) (A E U : ℝ)
    (hx : A ≤ 2 * U) (hy : E ≤ 2 * U) : a*A + 3*b*E ≤ U := by
  nlinarith only [mul_le_mul_of_nonneg_left hx q.left, mul_le_mul_of_nonneg_left hy q.middle,
    congrArg (fun z : ℝ => U*z) q.trace]

theorem cube_bound (q : Cube a b r) {t : ℝ} (ht : |t| ≤ r)
    (A E T U d e : ℝ)
    (hd : |T| ≤ 6 * d) (he : e = E - A + 2 * d) (he' : 0 < e)
    (hu : d ^ 2 ≤ (2 * U - E) * e) :
    a*A + 3*b*E + t*T ≤ U := by
  let s := 2*Real.sqrt (a/2)
  have hs : s^2 = 2*a := by
    unfold s
    nlinarith only [Real.sq_sqrt (show 0 ≤ a/2 by linarith [q.left])]
  have ht' : t*T ≤ r*(6*d) := by
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ht hd (abs_nonneg _) q.edge)
  have hk : a*A + 3*b*E + t*T ≤ E/2 + d*s - e*a := by
    rw [he]
    unfold s
    nlinarith only [ht',congrArg (fun z : ℝ => E*z) q.trace,
      mul_le_mul_of_nonneg_left (edge_cap q) (show 0 ≤ d by linarith [abs_nonneg T])]
  apply hk.trans
  apply le_of_mul_le_mul_left _ he'
  nlinarith only [sq_nonneg (e*s-d), hu, congrArg (fun z : ℝ => e^2*z) hs]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
