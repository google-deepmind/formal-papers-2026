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

public import Papers.quantum_learning_and_measurement.GateTetraTable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Recovering all entries from the two printed tables
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


/-- `six` is given by `!![4, 3, 12, -2, -2, 0; 3, 14, 7, 0, 12, 7; 12, 7, 14, 3, 0, 7; -2, 0, 3,
4, -2, 12; -2, 12, 0, -2, 4, 3; 0, 7, 7, 12, 3, 14]`. -/
def six : Matrix (Fin 6) (Fin 6) ℤ :=
    !![4, 3, 12, -2, -2, 0;
    3, 14, 7, 0, 12, 7;
    12, 7, 14, 3, 0, 7;
    -2, 0, 3, 4, -2, 12;
    -2, 12, 0, -2, 4, 3;
    0, 7, 7, 12, 3, 14]

/-- `seven` has type `Matrix (Fin 7) (Fin 7) ℤ` in recovering all entries from the two printed
tables. -/
def seven : Matrix (Fin 7) (Fin 7) ℤ :=
    !![30, 14, 15, -12, 5, -19, -7;
    14, 24, 15, 10, 10, -29, 10;
    15, 15, 34, -9, 9, -22, 14;
    -12, 10, -9, 16, 2, 5, 3;
    5, 10, 9, 2, 17, -15, 2;
    -19, -29, -22, 5, -15, 36, -13;
    -7, 10, 14, 3, 2, -13, 17]

/-- `places6` is given by `![5,7,11,15,19,21]`. -/
def places6 : Fin 6 → ℕ := ![5,7,11,15,19,21]
/-- `places7` is given by `![0,4,8,10,12,20,24]`. -/
def places7 : Fin 7 → ℕ := ![0,4,8,10,12,20,24]

/-- `translate` is given by `9*((p/9 + t.val)%3) + 3*((p/3 + t.val)%3) + (p + t.val)%3`. -/
def translate (t : D) (p : ℕ) : ℕ :=
  9*((p/9 + t.val)%3) + 3*((p/3 + t.val)%3) + (p + t.val)%3

/-- `place` is given by `∑ k, if (address i).val = idx k then (∑ l, if (address j).val = idx l
then A k l else 0) else 0`. -/
def place {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (idx : Fin m → ℕ) (i j : Core) : ℤ :=
  ∑ k, if (address i).val = idx k then
      (∑ l, if (address j).val = idx l then A k l else 0) else 0

theorem table_exact : ∀ i j : Core,
    N i j = place six places6 i j + ∑ t : D, place seven (translate t ∘ places7) i j := by
  decide +kernel

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
