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

public import Papers.quantum_learning_and_measurement.LearnBridgeBiasLog

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A weighted quadratic remainder for the untruncated ratio
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate
noncomputable section
namespace QuantumLearning.Stationary
namespace Wick.Inverse
variable {a b c z y E O U V : ℂ}

/-- `differential` is given by `slope (O/E) * (x/E - O/E * (y/E))`. -/
def differential (E O x y : ℂ) := slope (O/E) * (x/E - O/E * (y/E))

theorem norm_over {q : ℂ} (h : 1 / 2 ≤ ‖q‖) (x : ℂ) : ‖x/q‖ ≤ 2*‖x‖ := by
  rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖q‖)]
  nlinarith [norm_nonneg x]

theorem differential_bound (he : accepted E O) (x y : ℂ) :
    ‖differential E O x y‖ ≤ 8*(‖x‖+‖O‖*‖y‖) := by
  rw [differential,norm_mul]
  refine (mul_le_mul (slope_bound he.2) (norm_sub_le _ _) (norm_nonneg _) zero_le_two).trans ?_
  rw [norm_mul]
  linarith [norm_over he.1 x,mul_le_mul (norm_over he.1 O) (norm_over he.1 y)
    (norm_nonneg _) (by positivity),norm_nonneg x]

theorem division_error (he : accepted E O) (hu : accepted U V) :
    ‖estimate U V - artanh (O/E) - differential E O (V-O) (U-E)‖ ≤
      8*‖V/U-O/E‖^2 + 4*‖U-E‖*‖V/U-O/E‖ := by
  have hE : E ≠ 0 := norm_pos_iff.mp (by linarith [he.1])
  have hU : U ≠ 0 := norm_pos_iff.mp (by linarith [hu.1])
  let z := V/U-O/E
  rw [estimate,ite_eq_left hu]
  have h :
      artanh (V/U) - artanh (O/E) - differential E O (V-O) (U-E) =
      (artanh (V/U) - artanh (O/E) - slope (O/E) * z) -
        slope (O/E) * ((U-E)/E) * z := by
    unfold differential z
    field_simp
    ring
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add (artanh_remainder hu.2 he.2) ?_)
  rw [norm_mul,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul (slope_bound he.2) (norm_over he.1 (U-E))
    (norm_nonneg _) zero_le_two).trans_eq (by ring)

theorem remainder_scalar {x y t z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hz : 0 ≤ z) (hu : z ≤ 2 * x + 4 * t * y) :
    8*z^2 + 4*y*z ≤ 512*(x^2+x*y+t*y^2) := by
  refine (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu 2)
    (by norm_num : (0:ℝ) ≤ 8)) (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤
        4*y))).trans ?_
  nlinarith only [sq_nonneg x,mul_nonneg hx hy,mul_nonneg ht (sq_nonneg y),
    mul_le_mul_of_nonneg_right ht' (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_right ht' (mul_nonneg ht (sq_nonneg y))]


end Wick.Inverse
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
