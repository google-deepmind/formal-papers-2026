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

public import Papers.quantum_learning_and_measurement.OrderVelocity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace pairing for rational Fisher bounds
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


open Metrology

/-- `tr8` is given by `dot8 M N 0 0 + dot8 M N 1 1 + dot8 M N 2 2 + dot8 M N 3 3 + dot8 M N 4 4 +
dot8 M N 5 5 + dot8 M N 6 6 + dot8 M N 7 7`. -/
def tr8 (M N : QMatrix) : ℚ :=
  dot8 M N 0 0 + dot8 M N 1 1 + dot8 M N 2 2 + dot8 M N 3 3 + dot8 M N 4 4 + dot8 M N 5 5 +
      dot8 M N 6 6 + dot8 M N 7 7

theorem tr8_eq (M N : QMatrix) : tr8 M N = (M*N).trace := by
  rw [Matrix.trace, Fin.sum_univ_eight]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_eight, tr8, dot8]

theorem trace_pair (M N : QMatrix) : rp (toC M) (toC N) = (tr8 M N : ℝ) := by
  rw [rp, ← toC_mul, tr8_eq, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, toC_apply, Complex.re_sum, Complex.ratCast_re, Rat.cast_sum]

theorem scored {F V L G : QMatrix} (w : Velocity F V L G) (j : ℚ) (h : tr8 F G = j) :
    ∃ H : Fin 8 → CM, (∀ i, (H i).PosSemidef) ∧ (∑ i, H i) = toC F ∧
      oneFisher H phaseState phaseDerivative = (j : ℝ) := by
  rw [← h, ← trace_pair]
  exact lower_design w

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
