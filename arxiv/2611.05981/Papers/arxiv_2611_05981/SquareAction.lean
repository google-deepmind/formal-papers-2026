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

public import Papers.arxiv_2611_05981.SquareReference

/-!
# Exponential action of the symmetric reference recursion
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField

variable {L : Law}

theorem reference_act (h : Regular L) (R : Form) (β : ℝ) :
    R.eval (update β L) = β / 2 * (reference h).act R.field 0 := by
  have hh := split_clouds (u := (reference h).jump) (y := L.jump)
    (z := fun i ↦ -L.jump i) (reference h).pos (reference h).finite
    h.p_nonneg h.p_finite h.p_nonneg h.p_finite (le_refl (0 : ℝ))
    (fun g hg ↦ by simpa only [zero_mul, zero_add] using reference_split h g hg) R.field_probe
  rw [Kernel.act, reference_offset, applyShifts]
  simp only [zero_add, hh]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [Form.eval_field]
  simp only [Law.pair, update, difference, shift, Finset.sum_neg_distrib,
    sub_eq_add_neg, mul_assoc, tsum_mul_left]
  ring

theorem reference_pos (h : Regular L) (R : Form) (t : ℝ) :
    0 ≤ (reference h).gen R.field t := by
  rw [reference_gen]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ Form.eval_nonneg _ h)

theorem reference_le (h : Regular L) (R : Form) :
    R.value 1 1 ≤ (reference h).act R.field 0 := by
  rw [← R.field_zero, ← Kernel.empty_act R.field 0]
  exact Kernel.mono R.field_probe (fun t ↦ by
    rw [Kernel.empty_gen]
    exact reference_pos h R t) 0

end

end

end Papers.arxiv_2611_05981.Square
