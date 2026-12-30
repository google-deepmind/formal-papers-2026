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

public import Papers.quantum_learning_and_measurement.EchoRepeatPhase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing one bounded test at the fluctuation scale
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory



theorem centered_scale {d : ℝ} {n : ℕ} (hd : 0 ≤ d) (hn : 1 ≤ n) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ n*t^2 ≤ (1:ℝ)/16 ∧
      4*n*d*t = min 1 (Real.sqrt n * d) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let w := Real.sqrt (n:ℝ)
  have hw : 1 ≤ w := Real.one_le_sqrt.mpr hn1
  have hw0 : 0 < w := by linarith
  have he : w^2=n := Real.sq_sqrt hn0.le
  by_cases h : w*d ≤ 1
  · refine ⟨1/(4*w),by positivity,?_,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [div_pow,← mul_div_assoc]
      field_simp
      nlinarith
    rw [min_eq_right h,← he]
    field_simp
  have hd0 : 0 < d := lt_of_le_of_ne hd (by rintro h'; subst d; simp at h)
  refine ⟨1/(4*(n:ℝ)*d),by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [show w ≤ (n:ℝ) by nlinarith, mul_le_mul_of_nonneg_right
      (show w ≤ (n:ℝ) by nlinarith) hd]
  · rw [div_pow,← mul_div_assoc]
    field_simp
    have hi : 1 ≤ (n:ℝ)*d^2 := by
      rw [← he,← mul_pow]
      nlinarith
    nlinarith
  rw [min_eq_left (le_of_not_ge h)]
  field_simp

theorem char_lift {z w : ℂ} {d t : ℝ} {n : ℕ} (hd : 0 ≤ d)
    (ht : 0 ≤ t) (h1 : (n : ℝ) * t ^ 2 ≤ 1 / 16)
    (hf : 4 * n * d * t = min 1 (Real.sqrt n * d))
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hm : 1 - t ^ 2 ≤ ‖w‖)
    (he : ‖z - w‖ = 2 * t * d) :
    min 1 (Real.sqrt n * d) / 5 ≤ ‖z^n-w^n‖ := by
  have had := one_add_mul_le_pow (a := ‖w‖-1) (by linarith [norm_nonneg w]) (n-1)
  rw [add_sub_cancel] at had
  have ha : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hpow : 15/16 ≤ ‖w‖^(n-1) := by
    nlinarith only [had,h1,mul_le_mul_of_nonneg_right ha (sq_nonneg t),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (n-1))]
  have hh : (n:ℝ)*‖z-w‖ ≤ 1/2 := by
    rw [he]
    nlinarith only [hf,min_le_left (1:ℝ) (Real.sqrt n*d)]
  apply le_trans _ (phase_carry hz hw hpow hh)
  rw [he,← hf]
  nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht) hd]

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
