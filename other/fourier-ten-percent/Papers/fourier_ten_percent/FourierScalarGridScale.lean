/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierTenPercentUpper
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The full scalar revelation grid stays in the same prescribed compact interval. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierScalarGridScale
open Filter Set FourierScalarRevealGrid FourierRevelationRates FourierTenPercentUpper
open scoped Topology

/-- For the logarithmic schedule, the step tends below any fixed positive bound, the initial
point lies above lo, and every shifted inspection point through the final stage lies in [lo,s]. -/
theorem compact_grid {A D lo s g : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hlo : lo < s) (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop,
      let b := D * invLog 18 n
      let J := batchCount A n
      0 ≤ b ∧ b ≤ g ∧ lo < grid s b J 0 ∧
        ∀ j : Fin J, grid s b J (j.val+1) ∈ Icc lo s := by
  filter_upwards [barrier_displacement A D hA hD hg,
    barrier_displacement A D hA hD (sub_pos.mpr hlo),
        log_grows.eventually_ge_atTop 1] with n hsmall htotal hL
  let b := D*invLog 18 n
  let J := batchCount A n
  have hp : 0 < L n := by linarith
  have hb : 0 ≤ b := mul_nonneg hD (one_div_nonneg.mpr (pow_nonneg hp.le _))
  have hJ : 0 < J := Nat.ceil_pos.mpr (mul_pos (by linarith : 0 < A+2) (pow_pos hp 17))
  have hJone : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  change b*J < g at hsmall
  change b*J < s-lo at htotal
  dsimp only
  refine ⟨hb, (le_mul_of_one_le_right hb hJone).trans hsmall.le, ?_, ?_⟩
  · change lo < s - b*((J:ℝ)-((0:ℕ):ℝ))
    simpa using (by linarith : lo < s-b*J)
  · intro j
    have hj : ((j.val+1:ℕ):ℝ) ≤ J := by exact_mod_cast (show j.val+1 ≤ J from j.isLt)
    have j0 : 0 ≤ ((j.val+1:ℕ):ℝ) := Nat.cast_nonneg _
    change lo ≤ s - b*((J:ℝ)-↑(j.val+1)) ∧ s - b*((J:ℝ)-↑(j.val+1)) ≤ s
    exact ⟨by nlinarith [mul_nonneg hb j0],sub_le_self _ (mul_nonneg hb (sub_nonneg.mpr hj))⟩

end FourierScalarGridScale

end

end Papers.fourier_ten_percent
