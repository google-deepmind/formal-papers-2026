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

public import Papers.quantum_learning_and_measurement.GateTetraFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separation of the four parity sectors
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
/-- `serial` has type `Fin 81` in separation of the four parity sectors. -/
def serial (x : Space) : Fin 81 :=
  ⟨x.1.2.val * 27 + x.1.1.val * 9 + x.2.2.val * 3 + x.2.1.val, by omega⟩

/-- `color` is given by
`![0,3,2,3,0,1,2,1,0,3,0,1,0,3,2,1,2,3,2,1,0,1,2,3,0,3,2,3,0,1,0,3,2,1,2,3,0,3,2,3,0,1,2,1,0,1,2,3,
    2,1,0,3,0,1,2,1,0,1,2,3,0,3,2,1,2,3,2,1,0,3,0,1,0,3,2,3,0,1,2,1,0]
(serial x)`. -/
def color (x : Space) : Label := ![0,3,2,3,0,1,2,1,0,3,0,1,0,3,2,1,2,3,2,1,0,1,2,3,0,3,2,3,0,1,0,3,
    2,1,2,3,0,3,2,3,0,1,2,1,0,1,2,3,2,1,0,3,0,1,2,1,0,1,2,3,0,3,2,1,2,3,2,1,0,3,0,1,0,3,2,3,0,1,2,1,
    0] (serial x)

/-- `addr0` is given by
`![0,0,0,0,1,0,0,0,2,0,3,0,4,0,0,0,0,0,0,0,5,0,0,0,6,0,0,0,7,0,8,0,0,0,0,0,9,0,0,0,10,0,0,0,11,0,0,
    0,0,0,12,0,13,0,0,0,14,0,0,0,15,0,0,0,0,0,0,0,16,0,17,0,18,0,0,0,19,0,0,0,20]
(serial x)`. -/
def addr0 (x : Space) : Fin 21 := ![0,0,0,0,1,0,0,0,2,0,3,0,4,0,0,0,0,0,0,0,5,0,0,0,6,0,0,0,7,0,8,0,
    0,0,0,0,9,0,0,0,10,0,0,0,11,0,0,0,0,0,12,0,13,0,0,0,14,0,0,0,15,0,0,0,0,0,0,0,16,0,17,0,18,0,0,
    0,19,0,0,0,20] (serial x)
/-- `addr1` has type `Fin 20` in separation of the four parity sectors. -/
def addr1 (x : Space) : Fin 20 := ![0,8,19,9,0,0,18,1,0,11,0,2,0,12,13,3,14,10,17,4,0,5,15,7,0,6,16,
    16,0,6,0,17,4,7,5,15,0,18,1,19,0,8,0,9,0,10,3,14,2,11,0,13,0,12,12,13,0,14,10,3,0,2,11,15,7,5,6,
    16,0,4,0,17,0,0,9,1,0,18,8,19,0] (serial x)

/-- `masked` is given by `if color i = color j ∧ use (color i) then A (f i) (f j) else 0`. -/
def masked {n : Type} (A : Matrix n n ℤ) (f : Space → n)
    (use : Label → Prop) [DecidablePred use] (i j : Space) : ℤ :=
  if color i = color j ∧ use (color i) then A (f i) (f j) else 0

theorem mask_pos {n : Type} {A : Matrix n n ℤ} (h : (ofInt A).PosSemidef)
    (f : Space → n) (use : Label → Prop) [DecidablePred use] :
    (ofInt (masked A f use)).PosSemidef := by
  let M : Mat Label := diagonal (fun k => if use k then 1 else 0)
  have hm : M.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i; split <;> norm_num
  let e (i : Space) := (color i,f i)
  have ht : ofInt (masked A f use) = (M ⊗ₖ ofInt A).submatrix e e := by
    ext i j
    by_cases h₁ : color i = color j
    · by_cases h₂ : use (color j) <;> simp [ofInt,masked,e,M,h₁,h₂]
    simp [ofInt,masked,e,M,h₁]
  rw [ht]
  exact (hm.kronecker h).submatrix e

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
