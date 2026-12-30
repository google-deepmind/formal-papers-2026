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

public import Papers.quantum_learning_and_measurement.CertFiniteBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The fourth moment of the random phase linear form
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
theorem multiply_row (f : D → ℂ) (x : Draw D) :
    (‖rowSum f x‖^2)^2 = ∑ i, ∑ j,
      (cross x i j * ((‖rowSum f x‖^2:ℝ):ℂ) * (f i * conj (f j))).re := by
  let t := ‖rowSum f x‖^2
  change t^2 = _
  have he : ((t^2:ℝ):ℂ) = ∑ i, ∑ j, cross x i j * (t:ℂ) * (f i * conj (f j)) := by
    rw [sq,Complex.ofReal_mul]
    calc
      _ = (∑ i, ∑ j, cross x i j * (f i * conj (f j))) * (t : ℂ) :=
        congrArg (· * (t : ℂ)) (row_expand f x)
      _ = _ := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [← Complex.ofReal_re (t^2),he,Complex.re_sum]
  simp only [Complex.re_sum,t]

theorem row_sq (f : D → ℂ) :
    ∑ x : Draw D, (‖rowSum f x‖^2)^2 ≤ count D * 2 * energy f ^ 2 := by
  simp only [multiply_row]
  rw [Finset.sum_comm,← cross_sum_total]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Complex.re_sum,← Finset.sum_mul]
  exact cross_sum_le f i j

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
