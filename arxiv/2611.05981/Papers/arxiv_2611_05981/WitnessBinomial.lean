module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.WitnessWords
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Bounding partial sums of the negative binomial series
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {a t ξ x : ℝ} {l r j : ℕ}

/-- Coefficient of degree r in the negative binomial series of order a. -/
@[expose] def rise (a : ℝ) (r : ℕ) := (∏ i ∈ range r, (a + i)) / r.factorial

theorem rise_zero (a : ℝ) : rise a 0 = 1 := by simp [rise]

theorem rise_pos (ha : 0 < a) (r : ℕ) : 0 < rise a r :=
  div_pos (prod_pos fun _ _ ↦ by positivity) (by positivity)

theorem rise_step (a : ℝ) (r : ℕ) :
    (r + 1 : ℝ) * rise a (r + 1) = (a + r) * rise a r := by
  rw [rise, rise, prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- Truncation through degree r. -/
@[expose] def truncation (a : ℝ) (r : ℕ) (x : ℝ) :=
  ∑ i ∈ range (r + 1), rise a i * x ^ i

theorem trunc_zero (a x : ℝ) : truncation a 0 x = 1 := by
  simp [truncation, rise_zero]

theorem trunc_step (a x : ℝ) (r : ℕ) :
    truncation a (r + 1) x = truncation a r x + rise a (r + 1) * x ^ (r + 1) :=
  sum_range_succ _ _

theorem trunc_const (a : ℝ) (r : ℕ) : truncation a r 0 = 1 := by
  induction r with
  | zero => exact trunc_zero ..
  | succ r ih => rw [trunc_step, ih, zero_pow (by omega), mul_zero, add_zero]

theorem trunc_derivative (a : ℝ) (r : ℕ) (hx : x < 1) :
    HasDerivAt (fun y ↦ (1 - y) ^ a * truncation a r y)
      (-(a + r) * rise a r * x ^ r * (1 - x) ^ (a - 1)) x := by
  have hp := sub_pos.mpr hx
  have hd := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := a) (Or.inl hp.ne')
  induction r with
  | zero =>
    simp only [trunc_zero, mul_one, Nat.cast_zero, add_zero, rise_zero, pow_zero]
    simpa using hd
  | succ r ih =>
    simp only [trunc_step, mul_add ((1 - _ : ℝ) ^ a)]
    have hh := ih.fun_add (hd.fun_mul ((hasDerivAt_pow (r + 1) x).const_mul (rise a (r + 1))))
    apply hh.congr_deriv
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ,
      show (1 - x) ^ a = (1 - x) ^ (a - 1) * (1 - x) by
        rw [rpow_sub_one hp.ne', div_mul_cancel₀ _ hp.ne']]
    linear_combination (x ^ r * (1 - x) ^ (a - 1)) * rise_step a r

theorem trunc_le (ha : 0 < a) (r : ℕ) (hx : 0 ≤ ξ) (hy : ξ < 1) :
    truncation a r ξ ≤ (1 - ξ) ^ (-a) := by
  have ht := fun x (h : x ∈ Set.Icc 0 ξ) ↦ trunc_derivative a r (h.2.trans_lt hy)
  have hd : AntitoneOn (fun x ↦ (1 - x) ^ a * truncation a r x) (Set.Icc 0 ξ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x h ↦ (ht x h).continuousAt.continuousWithinAt)
      (fun x h ↦ (ht x (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
    intro x h
    have hh := interior_subset h
    rw [(ht x hh).deriv]
    have ht' := hh.1
    have hp := sub_pos.mpr (hh.2.trans_lt hy)
    have hr := rise_pos ha r
    rw [neg_mul, neg_mul, neg_mul, neg_nonpos]
    positivity
  have h := hd (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [sub_zero, one_rpow, trunc_const, mul_one] at h
  rw [rpow_neg (sub_pos.mpr hy).le, ← one_div,
    le_div_iff₀ (rpow_pos_of_pos (sub_pos.mpr hy) _), mul_comm]
  exact h

end

end

end Papers.arxiv_2611_05981.Witness
