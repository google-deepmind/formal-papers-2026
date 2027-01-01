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
public import Papers.quantum_learning_and_measurement.OrderParallelWitness

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive pivots for the parallel matrix
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `parallelchol` has type `QMatrix` in positive pivots for the parallel matrix. -/
def parallelchol : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 1]

/-- `parallelpivots` is given by `![74767/250000, 50233/750000, 50233/750000, 50233/750000,
50233/750000, 50233/750000, 50233/750000, 74767/250000]`. -/
def parallelpivots : Fin 8 → ℚ := ![74767/250000, 50233/750000, 50233/750000, 50233/750000,
    50233/750000, 50233/750000, 50233/750000, 74767/250000]

/-- `parallelinv` has type `QMatrix` in positive pivots for the parallel matrix. -/
def parallelinv : QMatrix := !![1, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 1]

theorem parallel_pd : (toC parallelF).PosDef := by
  apply factor_positive (L:=parallelchol) (W:=parallelinv) (d:=parallelpivots)
    (M:= Matrix.of fun i j => parallelchol i j * parallelpivots j)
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
