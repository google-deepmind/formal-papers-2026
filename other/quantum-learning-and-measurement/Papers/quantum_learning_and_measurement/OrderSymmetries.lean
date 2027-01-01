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

public import Papers.quantum_learning_and_measurement.OrderAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetries of the averaged total, with or without the last slot prescribed
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {F : CM}

theorem mirror_symm (F : CM) : Reflects (mirror F) := by
  intro i j
  simp only [mirror,reflect,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply,
    Matrix.transpose_apply,rev2]
  rw [add_comm]

theorem flip_turn (i : Ix) : flipBits (turn i) = turn (flipBits i) :=
  (bits i).2.2.2.2.2.2.2.2.2.1

theorem flip_swap (i : Ix) : flipBits (firstTwo i) = firstTwo (flipBits i) :=
  (bits i).2.2.2.2.2.2.2.2.2.2

theorem joint_reflects (F : CM) : Reflects (jointAvg F) := by
  intro i j
  simp only [jointAvg,orbit,rotate,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply]
  rw [mirror_symm F i j,mirror_symm F (turn i) (turn j),
    mirror_symm F (turn (turn i)) (turn (turn j))]
  simp only [flip_turn]

theorem joint_cyclic (F : CM) : Cyclic (jointAvg F) := by
  intro i j
  simp only [jointAvg,orbit,rotate,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply,
    turn3]
  rw [add_assoc, add_comm (mirror F i j)]

theorem last_reflects (F : CM) : Reflects (lastAvg F) := by
  intro i j
  simp only [lastAvg,exchange,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply]
  rw [mirror_symm F i j,mirror_symm F (firstTwo i) (firstTwo j)]
  simp only [flip_swap]

theorem last_exchanged (F : CM) : Exchanged (lastAvg F) := by
  intro i j
  simp only [lastAvg,exchange,Matrix.smul_apply,Matrix.add_apply,Matrix.submatrix_apply,sw2]
  rw [add_comm]

theorem last_preserved (h : Last F) : Last (lastAvg F) := by
  have aux (i j : Ix) (ne : low i ≠ low j) : mirror F i j = 0 := by
    have nn : low (flipBits j) ≠ low (flipBits i) := by
      obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := bits i
      obtain ⟨_,_,_,_,_,_,_,_,b,_⟩ := bits j
      rw [a,b]
      exact (Fin.rev_injective.ne ne.symm)
    simp [mirror,reflect,h i j ne,h _ _ nn]
  intro i j ne
  have en : low (firstTwo i) ≠ low (firstTwo j) := by
    rw [(bits i).2.2.2.2.2.1,(bits j).2.2.2.2.2.1]
    exact ne
  simp [lastAvg,exchange,aux i j ne,aux _ _ en]

theorem diagonal_preserved (h : Diag F) : Diag (jointAvg F) := by
  have aux (i j : Ix) (ne : i ≠ j) : mirror F i j = 0 := by
    have nn : flipBits j ≠ flipBits i := oppositeIx.injective.ne ne.symm
    simp [mirror,reflect,h i j ne,h _ _ nn]
  intro i j ne
  have n₁ : turn i ≠ turn j := cycleIx.injective.ne ne
  have n₂ : turn (turn i) ≠ turn (turn j) := cycleIx.injective.ne n₁
  simp [jointAvg,orbit,rotate,aux i j ne,aux _ _ n₁,aux _ _ n₂]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
