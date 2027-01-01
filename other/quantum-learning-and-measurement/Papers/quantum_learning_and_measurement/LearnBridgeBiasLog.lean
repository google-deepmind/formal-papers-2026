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

public import Papers.quantum_learning_and_measurement.LearnBridgeContrastStable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Second-order variation of the complex inverse on the accepted disk
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Wick.Inverse
variable {a b c z y E O U V : ℂ}

theorem log_remainder (ha : ‖a - 1‖ ≤ 1 / 2) (hb : ‖b - 1‖ ≤ 1 / 2) :
    ‖Complex.log a - Complex.log b - (a-b)/b‖ ≤ 8 * ‖a-b‖^2 := by
  have h := disk_log ha hb
  by_cases hf : ‖Complex.log a - Complex.log b‖ ≤ 1
  · have ht := Complex.norm_exp_sub_one_sub_id_le hf
    rw [Complex.exp_sub,Complex.exp_log (disk_nonzero ha),Complex.exp_log (disk_nonzero hb),
      show a/b-1=(a-b)/b by rw [sub_div,div_self (disk_nonzero hb)],norm_sub_rev] at ht
    exact ht.trans ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith))
  refine (norm_sub_le _ _).trans ?_
  have hb' := disk_norm hb
  rw [norm_div]
  have hi : ‖a-b‖ / ‖b‖ ≤ 2*‖a-b‖ := (div_le_iff₀
    (by linarith : 0 < ‖b‖)).mpr (by nlinarith [norm_nonneg (a-b)])
  nlinarith

/-- `slope` is given by `((1+z)⁻¹ + (1-z)⁻¹)/2`. -/
def slope (z : ℂ) := ((1+z)⁻¹ + (1-z)⁻¹)/2

theorem slope_bound (hz : ‖z‖ ≤ 1 / 2) : ‖slope z‖ ≤ 2 := by
  have hinv {x : ℂ} (hx : ‖x-1‖ ≤ 1/2) : ‖x⁻¹‖ ≤ 2 := by
    rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (disk_nonzero hx))]
    linarith [disk_norm hx]
  rw [slope,norm_div,Complex.norm_ofNat]
  linarith [norm_add_le (1+z)⁻¹ (1-z)⁻¹,hinv (disk_add hz),hinv (disk_sub hz)]

theorem artanh_remainder (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2) :
    ‖artanh a - artanh b - slope b * (a-b)‖ ≤ 8 * ‖a-b‖^2 := by
  have hp := log_remainder (disk_add ha) (disk_add hb)
  have hm := log_remainder (disk_sub ha) (disk_sub hb)
  rw [add_sub_add_left_eq_sub] at hp
  rw [sub_sub_sub_cancel_left,norm_sub_rev b a] at hm
  let f := Complex.log (1+a) - Complex.log (1+b) - (a-b)/(1+b)
  let g := Complex.log (1-a) - Complex.log (1-b) - (b-a)/(1-b)
  rw [show artanh a - artanh b - slope b * (a-b) = (f-g)/2 by
    unfold artanh slope f g; ring,norm_div,Complex.norm_ofNat]
  have hf : ‖f‖ ≤ 8*‖a-b‖^2 := hp
  have hg : ‖g‖ ≤ 8*‖a-b‖^2 := hm
  linarith [norm_sub_le f g]


end Wick.Inverse
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
