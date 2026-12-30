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

public import Papers.quantum_learning_and_measurement.LearnBridgeParitySettings
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A controlled principal inverse on the half disk
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

namespace Inverse

variable {a b c z y E O U V : ℂ}

theorem disk_norm (h : ‖z - 1‖ ≤ 1 / 2) : 1/2 ≤ ‖z‖ := by
  have hx := norm_sub_norm_le z (1:ℂ)
  have hy := norm_sub_norm_le (1:ℂ) z
  rw [norm_sub_rev] at hy
  rw [norm_one] at hy
  linarith

theorem disk_nonzero (h : ‖z - 1‖ ≤ 1 / 2) : z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (disk_norm h))

theorem disk_log (ha : ‖a - 1‖ ≤ 1 / 2) (hb : ‖b - 1‖ ≤ 1 / 2) :
    ‖Complex.log a - Complex.log b‖ ≤ 2 * ‖a-b‖ := by
  let B := Metric.closedBall (1:ℂ) (1/2)
  have h (z : ℂ) : z ∈ B ↔ ‖z-1‖ ≤ 1/2 := by rw [Metric.mem_closedBall,dist_eq_norm]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun z => z⁻¹)
    ?_ ?_ (convex_closedBall _ _) ((h _).mpr hb) ((h _).mpr ha)
  · intro z hz
    refine (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl ?_))).hasDerivWithinAt
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans ((h _).mp hz))).1
    rw [Complex.sub_re,Complex.one_re] at hh
    linarith
  intro z hz
  rw [norm_inv]
  have hn := disk_norm ((h _).mp hz)
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖z‖)]
  linarith

theorem log_bound (h : ‖z - 1‖ ≤ 1 / 2) : ‖Complex.log z‖ ≤ 1 := by
  have he := disk_log h (by norm_num : ‖(1:ℂ)-1‖ ≤ 1/2)
  rw [Complex.log_one,sub_zero] at he
  linarith

/-- `artanh` is given by `(Complex.log (1+z) - Complex.log (1-z)) / 2`. -/
def artanh (z : ℂ) : ℂ := (Complex.log (1+z) - Complex.log (1-z)) / 2

theorem disk_add (h : ‖z‖ ≤ 1 / 2) : ‖1+z-1‖ ≤ 1/2 := by simpa using h

theorem disk_sub (h : ‖z‖ ≤ 1 / 2) : ‖1-z-1‖ ≤ 1/2 := by
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  exact h

theorem artanh_diff (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2) :
    ‖artanh a - artanh b‖ ≤ 2 * ‖a-b‖ := by
  have h₁ := disk_log (disk_add ha) (disk_add hb)
  have h₂ := disk_log (disk_sub ha) (disk_sub hb)
  rw [add_sub_add_left_eq_sub] at h₁
  rw [sub_sub_sub_cancel_left,norm_sub_rev b a] at h₂
  rw [artanh,artanh,← sub_div,sub_sub_sub_comm,norm_div,Complex.norm_ofNat]
  refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem principal (h : ‖z‖ ≤ 2) : Complex.log (Complex.exp z) = z := by
  have he := abs_le.mp ((Complex.abs_im_le_norm z).trans h)
  exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])


end Inverse
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
