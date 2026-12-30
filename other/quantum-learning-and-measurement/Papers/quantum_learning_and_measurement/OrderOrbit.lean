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

public import Papers.quantum_learning_and_measurement.OrderSuffices

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A coherently permuted final input fills the whole joint cone
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `rotate` is given by `F.submatrix turn turn`. -/
def rotate (F : CM) : CM := F.submatrix turn turn
/-- `exchange` is given by `F.submatrix firstTwo firstTwo`. -/
def exchange (F : CM) : CM := F.submatrix firstTwo firstTwo
/-- `reflect` is given by `Fᵀ.submatrix flipBits flipBits`. -/
def reflect (F : CM) : CM := Fᵀ.submatrix flipBits flipBits
/-- `orbit` is given by `(1/3 : ℂ) • (F + rotate F + rotate (rotate F))`. -/
def orbit (F : CM) := (1/3 : ℂ) • (F + rotate F + rotate (rotate F))

theorem rotate_plate (a b c d : ℝ) (x y z : ℂ) :
    rotate (plate a b c d x y z) = plate a c d b y z x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotate,turn,plate]

theorem average_last (a b c : ℝ) (t : ℂ) :
    orbit (shape false a b c t) = shape true a ((b+2*c)/3) ((b+2*c)/3) (2*t/3) := by
  rw [← plate_last, ← plate_full,orbit,rotate_plate,rotate_plate]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plate,map_ofNat] <;> ring

theorem from_fixed {F : CM} (h : F ∈ jointSet) :
    ∃ K ∈ fixSet, K.PosSemidef ∧ F = orbit K := by
  obtain ⟨a,b,t,q,e⟩ := h
  obtain ⟨d,c,hs,hb⟩ := recover_slices q
  have hn : ‖3*t/2‖ = 3*‖t‖/2 := by simp
  rw [← hn] at hs
  refine ⟨shape false a d c (3*t/2),⟨a,d,c,_,hs,rfl⟩,slice_complex hs,?_⟩
  rw [e, average_last, hb, show 3*b/3=b by ring, show 2*(3*t/2)/3=t by ring]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
