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

public import Papers.quantum_learning_and_measurement.OrderDominance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All comparison signs can be aligned on the three-dimensional cube
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



/-- `cubePhase` is given by `diagonal ![1,-u,-v,-(u*v),-w,-(u*w),-(v*w),u*v*w]`. -/
def cubePhase (u v w : ℂ) : CM :=
  diagonal ![1,-u,-v,-(u*v),-w,-(u*w),-(v*w),u*v*w]

theorem gauge_plate (a b c d : ℝ) {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let M := plate a b c d (u*x) (v*y) (w*z)
    (cubePhase u v w)ᴴ * M * cubePhase u v w =
      Matrix.of fun i j => (↑(comparison M i j) : ℂ) := by
  have u0 : u ≠ 0 := by intro h; simp [h] at hu
  have v0 : v ≠ 0 := by intro h; simp [h] at hv
  have w0 : w ≠ 0 := by intro h; simp [h] at hw
  dsimp only
  ext i j
  unfold cubePhase
  rw [diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [comparison,plate,← Complex.inv_eq_conj hu,← Complex.inv_eq_conj hv,
      ← Complex.inv_eq_conj hw,hu,hv,hw,abs_of_nonneg hx,abs_of_nonneg hy,
      abs_of_nonneg hz] <;> field_simp

theorem budget_plate {a b c d : ℝ} {x y z : ℂ} (p : (plate a b c d x y z).PosSemidef) :
    ∃ s : Ix → ℝ, (∀ j, 0 < s j) ∧ ∀ i,
      charge (plate a b c d x y z) s i ≤ (plate a b c d x y z i i).re := by
  apply paid
  apply comparison_psd p.isHermitian
  obtain ⟨u,hu,ux⟩ := polar x
  obtain ⟨v,hv,vy⟩ := polar y
  obtain ⟨w,hw,wz⟩ := polar z
  have e := gauge_plate a b c d hu hv hw (norm_nonneg x) (norm_nonneg y) (norm_nonneg z)
  rw [← ux, ← vy, ← wz] at e
  rw [← e]
  exact p.conjTranspose_mul_mul_same _

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
