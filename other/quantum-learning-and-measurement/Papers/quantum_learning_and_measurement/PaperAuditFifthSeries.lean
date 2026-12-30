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

public import Papers.quantum_learning_and_measurement.WordBinaryAffine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A joint Taylor bound for both interpolation coefficients
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset WordBinary


theorem sinh_modulus (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.sinh ‖z‖ := by
  apply (Complex.hasSum_sinh z).norm_le_of_bounded (Real.hasSum_sinh ‖z‖)
  intro i
  rw [norm_div, norm_pow, Complex.norm_natCast]

private theorem modulus_pair (z : ℂ) (m : ℕ) :
    ‖z * (z ^ m / (m.factorial : ℂ)) -
      z ^ (m + 1) / ((m + 1).factorial : ℂ)‖ =
    ‖z‖ * (‖z‖ ^ m / (m.factorial : ℝ)) -
      ‖z‖ ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have h (R : Type) [Field R] (a : R) (hm : (m.factorial : R) ≠ 0)
      (hn : ((m+1).factorial : R) ≠ 0) :
      a * (a ^ m / (m.factorial : R)) - a ^ (m + 1) / ((m + 1).factorial : R) =
        a ^ (m+1) * m / ((m+1).factorial : R) := by
    field_simp
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [h ℂ _ (by positivity) (by positivity), h ℝ _ (by positivity) (by positivity),
    norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]

theorem remainder_modulus (z : ℂ) :
    ‖z * Complex.cosh z - Complex.sinh z‖ ≤
      ‖z‖ * Real.cosh ‖z‖ - Real.sinh ‖z‖ := by
  have hc := ((Complex.hasSum_cosh z).mul_left z).sub (Complex.hasSum_sinh z)
  have hr := ((Real.hasSum_cosh ‖z‖).mul_left ‖z‖).sub (Real.hasSum_sinh ‖z‖)
  exact hc.norm_le_of_bounded hr (fun i => (modulus_pair z (2 * i)).le)

theorem coupled {z t : ℂ} (hz : z ≠ 0) (ht : z * t = Complex.sinh z) :
    ‖t‖ + ‖Complex.cosh z - t‖ ≤ Real.cosh ‖z‖ := by
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [mul_add, ← norm_mul, ← norm_mul, mul_sub, ht]
  linarith only [sinh_modulus z, remainder_modulus z]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
