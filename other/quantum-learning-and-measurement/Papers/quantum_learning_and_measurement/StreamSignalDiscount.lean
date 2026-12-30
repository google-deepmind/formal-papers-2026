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

public import Papers.quantum_learning_and_measurement.StreamBase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Visibility costs of the two sign groups

Without the absolute-contrast cutoff, the selected scale is 1/max(1,y).
Its inverse discounted value is E(y), equal to exp(y) up to one and its
tangent continuation afterwards. The two costs add to at most 1 + E(y)
for total loss y.
-/

noncomputable section
namespace Phase.Stream

variable {x y Y k s : ℝ}

/-- `signalCost` is given by `if y ≤ 1 then Real.exp y else Real.exp 1 * y`. -/
def signalCost (y : ℝ) := if y ≤ 1 then Real.exp y else Real.exp 1 * y

lemma signal_exp_one : Real.exp 1 < 11/4 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

lemma signalCost_of_le (hy : y ≤ 1) : signalCost y = Real.exp y :=
  ite_eq_left hy

lemma signalCost_of_ge (hy : 1 ≤ y) : signalCost y = Real.exp 1 * y := by
  rcases hy.eq_or_lt with h|h
  · rw [← h, signalCost_of_le le_rfl, mul_one]
  · exact ite_eq_right (not_le.mpr h)

lemma signalCost_pos (y : ℝ) : 0 < signalCost y := by
  rcases le_total y 1 with h|h
  · rw [signalCost_of_le h]
    exact Real.exp_pos _
  · rw [signalCost_of_ge h]
    exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one h)

private lemma signal_secant (hy : 0 ≤ y) (h : y ≤ 1) :
    Real.exp y ≤ 1 - y + y * Real.exp 1 := by
  have hs := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (sub_nonneg.mpr h) hy
    (sub_add_cancel 1 y)
  simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] using hs

private lemma signal_linear (hy : 0 ≤ y) : signalCost y ≤ 1 + Real.exp 1 * y := by
  rcases le_total y 1 with h|h
  · rw [signalCost_of_le h]
    linarith only [signal_secant hy h, hy]
  · rw [signalCost_of_ge h]
    linarith

theorem signalCost_pair (hx : 0 ≤ x) (hy : 0 ≤ y) :
    signalCost x + signalCost y ≤ 1 + signalCost (x + y) := by
  rcases le_total (x+y) 1 with h|h
  · rw [signalCost_of_le h, signalCost_of_le (show x ≤ 1 by linarith),
      signalCost_of_le (show y ≤ 1 by linarith), Real.exp_add]
    linarith only [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hx))
      (sub_nonneg.mpr (Real.one_le_exp hy))]
  rw [signalCost_of_ge h]
  rcases le_total 1 x with h₁|h₁
  · rw [signalCost_of_ge h₁]
    linarith only [signal_linear hy]
  rcases le_total 1 y with h₂|h₂
  · rw [signalCost_of_ge h₂]
    linarith only [signal_linear hx]
  rw [signalCost_of_le h₁, signalCost_of_le h₂]
  linarith only [signal_secant hx h₁, signal_secant hy h₂, h]

lemma signalCost_small (hy : 0 ≤ y) (h : y ≤ 1 / 4) : signalCost y ≤ 1 + 4*y/3 := by
  rw [signalCost_of_le (by linarith)]
  apply (Real.exp_bound_div_one_sub_of_interval hy (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-y)]
  linarith only [mul_nonneg hy (sub_nonneg.mpr h)]

lemma signalCost_large (h : 1 / 4 ≤ y) : signalCost y ≤ 4*y + 1/3 := by
  rcases le_total y 1 with h₁|h₁
  · rw [signalCost_of_le h₁]
    have hq := signalCost_small (y := 1/4) (by norm_num) le_rfl
    rw [signalCost_of_le (by norm_num)] at hq
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/4-y)) (Real.exp_pos y).le
    rw [← Real.exp_add, sub_add_cancel] at ht
    have he : Real.exp y ≤ 4 := (Real.exp_le_exp.mpr h₁).trans
      (signal_exp_one.le.trans (by norm_num))
    linarith only [hq, ht, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)]
  · rw [signalCost_of_ge h₁]
    linarith only [h₁, mul_le_mul_of_nonneg_right signal_exp_one.le (show 0 ≤ y by linarith)]

/-- If neither sign test succeeds, the full list is in the small-loss regime. -/
theorem small_contrast (hk : 0 < k) (hk' : k ≤ 50 / 33) (hy : 0 ≤ y) (hY : y ≤ Y)
    (hgrid : k * (11 / 32 + Y) ≤ s) (hsmall : s < k / 4 * (1 + signalCost y)) :
    y < 1/4 ∧ s < k * (1/2 + y/3) ∧ s < 9/10 := by
  have h : y < 1/4 := by
    by_contra! h
    have hcost : 1 + signalCost y ≤ 4 * (11/32 + Y) := by
      linarith only [signalCost_large h,hY]
    linarith only [hgrid,hsmall,mul_le_mul_of_nonneg_left hcost hk.le]
  have hs : s < k * (1/2 + y/3) := by
    linarith only [hsmall, mul_le_mul_of_nonneg_left (signalCost_small hy h.le) hk.le]
  refine ⟨h,hs,hs.trans_le ?_⟩
  exact (mul_le_mul hk' (show 1/2 + y/3 ≤ 7/12 by linarith)
    (by positivity) (by norm_num)).trans (by norm_num)


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
