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

public import Papers.quantum_learning_and_measurement.OrderPrepare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An isometric superposition of the three placements of the final call
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- `cols` is given by `B.submatrix id turn`. -/
def cols (B : Matrix Lab Ix ℂ) := B.submatrix id turn
/-- `branch` is given by `![B, cols B, cols (cols B)]`. -/
def branch (B : Matrix Lab Ix ℂ) : Fin 3 → Matrix Lab Ix ℂ := ![B, cols B, cols (cols B)]
/-- `third` is given by `(Real.sqrt (1/3) : ℂ)`. -/
def third : ℂ := (Real.sqrt (1/3) : ℂ)
/-- `superpose` is given by `third • listMatrix (branch B)`. -/
def superpose (B : Matrix Lab Ix ℂ) := third • listMatrix (branch B)

/-- `HasChoice` is given by `∃ B, HasLast B ∧ D = superpose B`. -/
def HasChoice (D : Matrix (Fin 3 × Lab) Ix ℂ) :=
  ∃ B, HasLast B ∧ D = superpose B

theorem cols_gram (B : Matrix Lab Ix ℂ) : (cols B)ᴴ * cols B = rotate (Bᴴ * B) := by
  ext i j
  rfl

theorem third_sq : star third * third = 1/3 := by
  rw [third,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem third_normal : Prepared (fun _ : Fin 3 => third) := by
  rw [Prepared,Fin.sum_univ_three,← Complex.star_def,third_sq]
  norm_num

theorem superpose_gram (B : Matrix Lab Ix ℂ) :
    (superpose B)ᴴ * superpose B = orbit (Bᴴ * B) := by
  rw [superpose,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,third_sq,
    list_gram,Fin.sum_univ_three]
  simp only [branch, Matrix.cons_val, cols_gram,orbit]

theorem make_choice {F : CM} (h : F ∈ jointSet) :
    ∃ B, HasChoice B ∧ Bᴴ*B = F := by
  obtain ⟨K,hK,_,he⟩ := from_fixed h
  obtain ⟨B,hB,hg⟩ := make_last hK
  exact ⟨superpose B,⟨B,hB,rfl⟩,by rw [superpose_gram,hg,he]⟩

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
