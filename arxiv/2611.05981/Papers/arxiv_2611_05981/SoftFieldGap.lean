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

public import Papers.arxiv_2611_05981.SoftFieldMoment
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A uniform gap for the potential after an update

The pointwise deficit of the ratio controls the product of the two
negative exponential tilts. Their exact values cancel the factor
exp(h) in the mass update.
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

/-- The deficit weighted by the hyperbolic cosine is a square. -/
theorem ratio_gap_eq (z : ℝ) : 4 * cosh z * (1 - ratio z) = ratio z ^ 2 := by
  have hd : ratio z * (1 + √(q z) + √(1 - q z)) = 2 := by
    rw [ratio, div_mul_cancel₀ _ (by positivity)]
  linarith only [congrArg (fun t ↦ 2 * cosh z * t) hd,
    congrArg (fun t ↦ ratio z * t) (ratio_eq z)]

private theorem ratio_sq (z : ℝ) : 4 * (1 - c₀) ≤ ratio z ^ 2 := by
  have he : 4 * (1 - c₀) = c₀ ^ 2 := by
    unfold c₀
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact he.le.trans (pow_le_pow_left₀ c₀_pos.le (ratio_bounds z).1 _)

private theorem gap_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    exp (-x) * exp (-y) * (1 - c₀) ≤ 1 - ratio (x - y) := by
  have hc : cosh (x - y) ≤ exp (x + y) := by
    rw [cosh_eq]
    have ha := Real.exp_le_exp.mpr (show x - y ≤ x + y by linarith)
    have hb := Real.exp_le_exp.mpr (show -(x - y) ≤ x + y by linarith)
    linarith
  have h := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (ratio_bounds (x - y)).2)
  rw [← Real.exp_add, ← neg_add, Real.exp_neg, inv_eq_one_div, one_div_mul_eq_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [ratio_sq (x - y), ratio_gap_eq (x - y), h]

variable {L : Law}

private theorem gap_sum (h : Regular L) {β : ℝ} (hβ : 0 ≤ β) :
    β * exp L.h * (1 - c₀) * (exp (-L.h / 2) * exp (-L.h / 2)) ≤
      (update β L).total - (update β L).h := by
  have hu := update_regular h hβ
  have ht := h.cloud_minus
  have hleft := (ht.mul ht (summable_mul_of_summable_norm ht.summable.norm
    ht.summable.norm)).mul_left (β * exp L.h * (1 - c₀))
  have hright := hu.finite.hasSum.sub hu.h_finite.hasSum
  refine hleft.tsum_eq.symm.trans_le ((hleft.summable.tsum_le_tsum ?_
    hright.summable).trans_eq hright.tsum_eq)
  rintro ⟨x, y⟩
  have hy (t : Cloud L.Sample) : 0 ≤ shift L.jump t :=
    Finset.sum_nonneg fun _ _ ↦ a_nonneg _
  have hg := mul_le_mul_of_nonneg_left (gap_lower (hy x) (hy y)) (hu.nonneg (x, y))
  simp only [update, difference] at hg ⊢
  linarith only [hg]

/-- The deficit of every output is at least the deficit of the
first iterate from the frozen boundary, at the same parameter. -/
theorem update_gap (h : Regular L) {β : ℝ} (hβ : 0 ≤ β) :
    β * (1 - c₀) ≤ (update β L).total - (update β L).h := by
  refine le_trans (le_of_eq ?_) (gap_sum h hβ)
  rw [← exp_add, show -L.h / 2 + -L.h / 2 = -L.h by ring, exp_neg]
  field_simp

end

end

end Papers.arxiv_2611_05981.SoftField
