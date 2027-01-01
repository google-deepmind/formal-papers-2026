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

public import Papers.quantum_learning_and_measurement.GateTetraGates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integer normalizing data for the two-call general tester
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
/-- `address` has type `Fin 27` in integer normalizing data for the two-call general tester. -/
def address (r : Core) : Fin 27 :=
  ⟨r.1.2.val * 9 + r.1.1.val * 3 + r.2.val, by omega⟩

/-- `numbers` has type `Matrix (Fin 27) (Fin 27) ℤ` in integer normalizing data for the two-call
general tester. -/
def numbers : Matrix (Fin 27) (Fin 27) ℤ :=
  !![30, 0, 0, 0, 14, 0, 0, 0, 15, 0, -12, 0, 5, 0, 0, 0, 0, 0, 0, 0, -19, 0, 0, 0, -7, 0, 0;
    0, 17, 0, -13, 0, 0, 0, 0, 0, 14, 0, 0, 0, -7, 0, 0, 0, 10, 0, 0, 0, 0, 0, 3, 0, 2, 0;
    0, 0, 17, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, -15, 0, 10, 0, 0, 0, 9, 0, 0, 0, 5;
    0, -13, 0, 36, 0, 0, 0, 0, 0, -22, 0, 0, 0, -19, 0, 0, 0, -29, 0, 0, 0, 0, 0, 5, 0, -15, 0;
    14, 0, 0, 0, 24, 0, 0, 0, 15, 0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 0, -29, 0, 0, 0, 10, 0, 0;
    0, 0, 0, 0, 0, 4, 0, 3, 0, 0, 0, 12, 0, 0, 0, -2, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 5, 0, 10, 0, 0, 0, -9, 0, 0, 0, -12;
    0, 0, 0, 0, 0, 3, 0, 14, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 12, 0, 7, 0, 0, 0, 0, 0;
    15, 0, 0, 0, 15, 0, 0, 0, 34, 0, -9, 0, 9, 0, 0, 0, 0, 0, 0, 0, -22, 0, 0, 0, 14, 0, 0;
    0, 14, 0, -22, 0, 0, 0, 0, 0, 34, 0, 0, 0, 15, 0, 0, 0, 15, 0, 0, 0, 0, 0, -9, 0, 9, 0;
    -12, 0, 0, 0, 10, 0, 0, 0, -9, 0, 16, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0;
    0, 0, 0, 0, 0, 12, 0, 7, 0, 0, 0, 14, 0, 0, 0, 3, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0;
    5, 0, 0, 0, 10, 0, 0, 0, 9, 0, 2, 0, 17, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 0, 2, 0, 0;
    0, -7, 0, -19, 0, 0, 0, 0, 0, 15, 0, 0, 0, 30, 0, 0, 0, 14, 0, 0, 0, 0, 0, -12, 0, 5, 0;
    0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 17, 0, -13, 0, 10, 0, 0, 0, 14, 0, 0, 0, -7;
    0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, -2, 0, 12, 0, 0, 0, 0, 0;
    0, 0, -15, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, -13, 0, 36, 0, -29, 0, 0, 0, -22, 0, 0, 0, -19;
    0, 10, 0, -29, 0, 0, 0, 0, 0, 15, 0, 0, 0, 14, 0, 0, 0, 24, 0, 0, 0, 0, 0, 10, 0, 10, 0;
    0, 0, 10, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, -29, 0, 24, 0, 0, 0, 15, 0, 0, 0, 14;
    0, 0, 0, 0, 0, -2, 0, 12, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0;
    -19, 0, 0, 0, -29, 0, 0, 0, -22, 0, 5, 0, -15, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, -13, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 7, 0, 0, 0, 12, 0, 0, 0, 3, 0, 14, 0, 0, 0, 0, 0;
    0, 0, 9, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 14, 0, -22, 0, 15, 0, 0, 0, 34, 0, 0, 0, 15;
    0, 3, 0, 5, 0, 0, 0, 0, 0, -9, 0, 0, 0, -12, 0, 0, 0, 10, 0, 0, 0, 0, 0, 16, 0, 2, 0;
    -7, 0, 0, 0, 10, 0, 0, 0, 14, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, -13, 0, 0, 0, 17, 0, 0;
    0, 2, 0, -15, 0, 0, 0, 0, 0, 9, 0, 0, 0, 5, 0, 0, 0, 10, 0, 0, 0, 0, 0, 2, 0, 17, 0;
    0, 0, 5, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, -7, 0, -19, 0, 14, 0, 0, 0, 15, 0, 0, 0, 30]

/-- `N` is given by `numbers (address i) (address j)`. -/
def N (i j : Core) : ℤ := numbers (address i) (address j)

/-- `extend` is given by `if i.2.1 = j.2.1 then M (i.1,i.2.2) (j.1,j.2.2) else 0`. -/
def extend (M : Core → Core → ℤ) (i j : Space) : ℤ :=
  if i.2.1 = j.2.1 then M (i.1,i.2.2) (j.1,j.2.2) else 0

/-- `h` is given by `3*(extend N i j + extend N i.swap j.swap) + if i = j then 1 else 0`. -/
def h (i j : Space) : ℤ :=
  3*(extend N i j + extend N i.swap j.swap) + if i = j then 1 else 0

/-- `V` is given by `233655257641`. -/
def V : ℤ := 233655257641
/-- `R` is given by `118727919959`. -/
def R : ℤ := 118727919959
/-- `Z` is given by `272342305400832`. -/
def Z : ℤ := 272342305400832

/-- `w` is given by `V * h i j + if i = j then R else 0`. -/
def w (i j : Space) : ℤ := V * h i j + if i = j then R else 0

/-- `W` is given by `Matrix.of fun i j => (w i j : ℂ) / Z`. -/
def W : Mat Space := Matrix.of fun i j => (w i j : ℂ) / Z

theorem tableTrace : ∀ i j : Port, N (i,0) (j,0) + N (i,1) (j,1) + N (i,2) (j,2) =
    if i = j then 64 else 0 := by decide +kernel

theorem weightIdentity : V * 1161 + R * 9 = Z := by decide +kernel

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
