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

public import Papers.quantum_learning_and_measurement.LearnBridgeContrastInverse

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Stability of the thresholded ratio, including both rejection events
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

theorem robust_division (hU : 1 / 2 ≤ ‖U‖) (hE : 1 / 2 ≤ ‖E‖) (V O : ℂ) :
    ‖V/U - O/E‖ ≤ 2*‖V-O‖ + 4*‖O‖*‖U-E‖ := by
  have hu : 0 < ‖U‖ := by linarith
  have he : 0 < ‖E‖ := by linarith
  have hu' := norm_pos_iff.mp hu
  have he' := norm_pos_iff.mp he
  rw [show V/U - O/E = (V-O)/U + O*(E-U)/(U*E) by field_simp; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,div_le_iff₀ hu]
    nlinarith [norm_nonneg (V-O)]
  rw [norm_div,norm_mul,norm_mul,norm_sub_rev E U,div_le_iff₀ (mul_pos hu he)]
  have h : 1/4 ≤ ‖U‖*‖E‖ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg O) (norm_nonneg (U-E)))]

theorem Small.stable (h : Small a c) (U V : ℂ) :
    ‖estimate U V - c‖ ≤ 8 * (‖V - odd a c‖ + ‖odd a c‖ * ‖U - even a c‖) := by
  by_cases hv : Inverse.accepted U V
  · rw [estimate,ite_eq_left hv]
    have ht := artanh_diff hv.2 h.ratio
    rw [h.identify] at ht
    exact ht.trans (by linarith [robust_division hv.1 h.accepted.1 V (odd a c),norm_nonneg (V - odd
        a c)])
  rw [estimate,ite_eq_right hv,zero_sub,norm_neg]
  by_cases hu : 1/2 ≤ ‖U‖
  · have hx : 1/2 < ‖V/U‖ := lt_of_not_ge (fun h' => hv ⟨hu,h'⟩)
    rw [norm_div,lt_div_iff₀ (by linarith : 0 < ‖U‖)] at hx
    linarith [h.radius,h.odd_bound,norm_sub_norm_le V (odd a c),
      mul_nonneg (norm_nonneg (odd a c)) (norm_nonneg (U - even a c))]
  have hx := norm_sub_norm_le (even a c) U
  rw [norm_sub_rev] at hx
  have he : 1/4 ≤ ‖U - even a c‖ := by linarith [h.even_low]
  linarith [h.odd_low,mul_le_mul_of_nonneg_left he (norm_nonneg (odd a c)),
    norm_nonneg (V - odd a c)]

theorem Small.compare (h : Small a c) (k : Small b z) :
    ‖z - c‖ ≤ 8 * (‖odd b z - odd a c‖ + ‖odd a c‖ * ‖even b z - even a c‖) := by
  have ht := h.stable (even b z) (odd b z)
  rw [k.exact] at ht
  exact ht


end Inverse
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
