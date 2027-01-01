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

public import Papers.arxiv_2611_05981.SoftFieldPassage
import Mathlib.Tactic.Linarith

/-!
# Logarithmic control of the multiplicative amplification
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {x y δ γ : ℝ} {r : ℕ}

/-- Cost of the part of the trajectory above the drift cutoff. -/
@[expose] def riseCost := 9 + 360 / driftCap ^ 2

theorem riseCost_ge : 9 ≤ riseCost := le_add_of_nonneg_right (by positivity)

private theorem log_difference (hx : 0 < x) (hy : 0 < y)
    (h : y ^ 2 * (1 - y) / 8 ≤ y - x) :
    y - y ^ 2 ≤ 8 * (log y - log x) := by
  have he := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at he
  have hh := mul_le_mul_of_nonneg_right he hy.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne'] at hh
  apply le_of_mul_le_mul_right _ hy
  linarith only [hh, h]

private theorem large_cost (hy : y ≤ 40) (h : driftCap ^ 2 / 9 ≤ y - x) :
    y ≤ riseCost * (y - x) := by
  have hc := driftCap_pos
  have he : 40 ≤ 360 / driftCap ^ 2 * (y - x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [h]
  have hh : 0 ≤ y - x := (by positivity : 0 ≤ driftCap ^ 2 / 9).trans h
  unfold riseCost
  linarith only [hy, he, hh]

theorem growth_cost (hδ : 0 < δ) (hxy : x ≤ y) (hy : y ≤ 40)
    (hd : ∀ u, 0 ≤ u → u ≤ driftCap → u ≤ y → u ^ 2 / 9 ≤ y - x)
    (ht : 0 ≤ y → y ≤ driftCap → y ^ 2 * (1 - y) / 8 ≤ y - x) :
    max 0 y ≤ δ + 8 * (log (max (δ / 2) y) - log (max (δ / 2) x)) +
      riseCost * (y - x) := by
  have hl := log_le_log (lt_of_lt_of_le (half_pos hδ) (le_max_left _ x))
    (max_le_max_left (δ / 2) hxy)
  have hr := mul_le_mul_of_nonneg_right riseCost_ge (sub_nonneg.mpr hxy)
  rcases le_total y δ with h|h
  · have he := max_le hδ.le h
    linarith only [he, hl, hr, hxy]
  rw [max_eq_right (hδ.le.trans h)]
  rcases le_total driftCap y with hc|hc
  · linarith only [large_cost hy (hd _ driftCap_pos.le le_rfl hc), hl, hδ]
  rcases le_total x (δ / 2) with hx|hx
  · linarith only [hx, h, hδ, hr, hl]
  rw [max_eq_right hx, max_eq_right (hx.trans hxy)]
  have hp := hδ.trans_le h
  have hlog := log_difference ((half_pos hδ).trans_le hx) hp (ht hp.le hc)
  linarith only [hd _ hp.le hc le_rfl, hlog, hr, hδ]

theorem log_mass_le (h : H γ (r + 1) ≤ 13) : H γ (r + 1) - γ ≤ 40 := by
  have hm := (H_bounds γ (r + 1)).1
  rw [M_step] at hm
  linarith only [h, hm, add_one_le_exp (H γ r - γ), H_nonneg γ r]

end

end

end Papers.arxiv_2611_05981.SoftField
