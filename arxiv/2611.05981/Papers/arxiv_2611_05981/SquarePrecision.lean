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

public import Papers.arxiv_2611_05981.SquareMajorize
public import Papers.arxiv_2611_05981.UpdateDecay

/-!
# Charging the ordinary approximation to the reference update
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open SoftField Comparison Ordinary Filter
open scoped Topology

variable {d K : ℕ} {L : ℝ} {U : Law}

/-- Common conditions on the width, density and degree cutoff in the comparison. -/
structure Precision (d : ℕ) (L : ℝ) (K : ℕ) : Prop where
  span : L ∈ Set.Icc (0 : ℝ) (d + 1)
  window : Window d (rate d L)
  tight : Tight d
  small : 2 * tail (rate d L) K ≤ eta d

theorem eventual_precision :
    ∀ᶠ d : ℕ in atTop, ∀ L ∈ Set.Icc (0 : ℝ) (d + 1),
      ∀ᶠ K : ℕ in atTop, Precision d L K := by
  filter_upwards [eventual_window, eventually_tight] with d hw ht L hL
  filter_upwards [(tail_zero (rate d L)).eventually (gt_mem_nhds
    (show 0 < eta d / 2 from half_pos (eta_pos d)))] with K hK
  refine ⟨hL, hw _ (rate_nonneg d hL.1) ?_, ht, by linarith⟩
  rw [rate, mul_comm]
  exact mul_le_mul_of_nonneg_right hL.2 (by positivity)

theorem Precision.width (h : Precision d L K) : 0 < d := lt_of_lt_of_le (by decide) h.window.width

theorem Precision.compare (h : Precision d L K) (X : Signal) (hG : X.envelope ≤ 4)
    (hu : Regular U) (R : Form) :
    |(advance X h.width h.window.rate K).test (fun _ b ↦ R.test b) -
      exp (-L) / 2 * (star X.law X.unit d h.span.1).act R.field 0| ≤
        2 * eta d * (reference hu).act R.field 0 := by
  rw [← star_act]
  refine (h.tight.cut X h.width hG h.span K (R.nonneg zero_le_one zero_le_one)
    R.test_bound).trans ?_
  rw [mul_comm]
  exact mul_le_mul (by linarith only [h.small]) (reference_le hu R)
    (R.nonneg zero_le_one zero_le_one) (by have := eta_pos d; positivity)

theorem Precision.upper (h : Precision d L K) (X : Signal) (hG : X.envelope ≤ 4)
    (hu : Regular U) (hx : Upper X.law X.post (d * L) U)
    {β : ℝ} (hb : d * L * (exp (-L) + 4 * eta d) ≤ β) :
    let Y := advance X h.width h.window.rate K
    Upper Y.law Y.post (d * L) (update β U) := by
  intro Y R
  have ha := (abs_le.mp (h.compare X hG hu R)).2
  have hc := Kernel.mono R.field_probe (hx.gen hu X.unit h.width h.span.1 R) 0
  have hg := mul_le_mul_of_nonneg_left hc (show 0 ≤ exp (-L) / 2 by positivity)
  have hp := (R.nonneg zero_le_one zero_le_one).trans (reference_le hu R)
  have hl := h.span.1
  change d * L * Y.test (fun _ b ↦ R.test b) ≤ R.eval (update β U)
  rw [reference_act hu]
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb
    (by norm_num : (0 : ℝ) ≤ 2)) hp)
  dsimp only [Y]
  rw [mul_div_assoc, mul_assoc (d * L)]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ d * L by positivity)
  linarith only [ha, hg]

end

end

end Papers.arxiv_2611_05981.Square
