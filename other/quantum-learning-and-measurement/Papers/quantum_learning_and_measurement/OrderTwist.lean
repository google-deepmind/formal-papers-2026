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

public import Papers.quantum_learning_and_measurement.OrderCoordinates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Removing the phase of every parity edge with a single diagonal unitary
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


variable {a b c d : ℝ} {x y z w : ℂ}

/-- `twist` is given by `diagonal ![1,w,w,w^2,w,w^2,w^2,w^3]`. -/
def twist (w : ℂ) : CM := diagonal ![1,w,w,w^2,w,w^2,w^2,w^3]

theorem polar (t : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ t = w * (‖t‖:ℂ) := by
  by_cases h : t = 0
  · exact ⟨1,by simp, by simp [h]⟩
  refine ⟨t/(‖t‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
  · have ht : (‖t‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [div_mul_cancel₀ _ ht]

theorem twisted (hw : ‖w‖ = 1) (a b c d : ℝ) (x y z : ℂ) :
    twist w * plate a b c d x y z * (twist w)ᴴ =
      plate a b c d (w*x) (w*y) (w*z) := by
  have h : w ≠ 0 := by intro h; simp [h] at hw
  ext i j
  unfold twist
  rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [plate,← Complex.inv_eq_conj hw] <;> field_simp

theorem shift_phase (hw : ‖w‖ = 1) (p : (plate a b c d x y z).PosSemidef) :
    (plate a b c d (w*x) (w*y) (w*z)).PosSemidef := by
  rw [← twisted hw]
  exact p.mul_mul_conjTranspose_same _

theorem unsigned (hw : ‖w‖ = 1) (p : (plate a b c d (w * x) (w * y) (w * z)).PosSemidef) :
    (plate a b c d x y z).PosSemidef := by
  have h : w ≠ 0 := by intro h; simp [h] at hw
  have h' : ‖w⁻¹‖ = 1 := by simp [hw]
  simpa only [inv_mul_cancel_left₀ h] using shift_phase h' p

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
