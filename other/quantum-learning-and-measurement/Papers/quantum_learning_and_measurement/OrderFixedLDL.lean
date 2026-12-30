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

public import Papers.quantum_learning_and_measurement.OrderComplex
public import Papers.quantum_learning_and_measurement.OrderFixedWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive pivots for the fixed matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `fixedchol` has type `QMatrix` in positive pivots for the fixed matrix. -/
def fixedchol : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  -2911/36126, 0, 1, 0, 0, 0, 0, 0;
  0, 2911/3652, 0, 1, 0, 0, 0, 0;
  -2911/36126, 0, -8473921/176166065, 0, 1, 0, 0, 0;
  0, 2911/3652, 0, -8473921/10191451, 0, 1, 0, 0;
  0, 0, 105162786/176166065, 0, 52581393/83846072, 0, 1, 0;
  0, 0, 0, -10630972/10191451, 0, -5315486/858765, 0, 1]

/-- `fixedpivots` is given by `![18063/50000, 913/25000, 35233213/722520000, 10191451/365200000,
53567159249/1101037906250, 877829583/101914510000, 38492449/4192303600000, 38492449/42938250000]`.
-/
def fixedpivots : Fin 8 → ℚ := ![18063/50000, 913/25000, 35233213/722520000, 10191451/365200000,
    53567159249/1101037906250, 877829583/101914510000, 38492449/4192303600000, 38492449/42938250000]

/-- `fixedinv` has type `QMatrix` in positive pivots for the fixed matrix. -/
def fixedinv : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  2911/36126, 0, 1, 0, 0, 0, 0, 0;
  0, -2911/3652, 0, 1, 0, 0, 0, 0;
  14878121/176166065, 0, 8473921/176166065, 0, 1, 0, 0, 0;
  0, -14878121/10191451, 0, 8473921/10191451, 0, 1, 0, 0;
  -8473921/83846072, 0, -52581393/83846072, 0, -52581393/83846072, 0, 1, 0;
  0, -8473921/858765, 0, 5315486/858765, 0, 5315486/858765, 0, 1]

theorem fixed_pd : (toC fixedF).PosDef := by
  apply factor_positive (L:=fixedchol) (W:=fixedinv) (d:=fixedpivots)
    (M:= Matrix.of fun i j => fixedchol i j * fixedpivots j)
  · decide +kernel
  · apply check8
    decide +kernel
  · ext i j
    rw [mul_diagonal,Matrix.of_apply]
  · apply check8
    decide +kernel

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
