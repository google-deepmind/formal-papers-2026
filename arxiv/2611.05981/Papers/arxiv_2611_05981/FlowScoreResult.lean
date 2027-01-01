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

public import Papers.arxiv_2611_05981.FlowScoreTail
public import Papers.arxiv_2611_05981.FlowScoreComparison

/-!
# Comparison and concentration at the local update parameters
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset Augmentation LocalRepair Neighborhood TreeFlow SoftField CoreLaw
open ProbabilityTheory
open scoped Topology NNReal

/-- Lemma 4.11(ii). One threshold on the formula size works for all densities.
For each density the parameters work for all plantings and all larger sizes.
The update radius in the statement is L = r + 1. -/
theorem eventual_concentration :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, ∃ hN : k ≤ N, ∀ α : ℝ≥0,
      rate k α ≤ log k + log (log k) + gammaStar - 1 / log (log k) ^ (1 / 16 : ℝ) +
        1 / log k →
      ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
        (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * log (log k) ^ (1 / 16 : ℝ) ∧
        log k ^ 10 / k ≤ mean (satisfied (k - 1)) k (rate k α) θ r ∧
        log k ^ 10 / k ≤ mean (active (k - 1)) k (rate k α) θ r ∧
        ∀ (n : ℕ) (hn : N ≤ n) (z : Assignment n),
          planted (hN.trans hn) α z (fun S ↦
            if (∑ o, Reveal.score r θ S z o) < log k ^ 10 / k * n / 2 then 1 else 0) ≤
            3 * exp (-exponent k (r + 1) * n) := by
  filter_upwards [eventual_width, eventually_ge_atTop 128, eventual_gain] with k hw hk hg
  obtain ⟨a, h⟩ := hw
  have hl : 4 * (1 / (k : ℝ)) ≤ log k ^ 10 / k := by
    linarith only [h.spare, spare_tolerance h, one_div_pos.mpr h.kpos]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (concentration hk hl)
  refine ⟨max k N, le_max_left _ _, fun α hα ↦ ?_⟩
  obtain ⟨r, θ, ht, hr, hs, ha⟩ := hg _ (rate_nonneg k α) hα
  refine ⟨r, θ, ht, hr, hs, ha, fun n hn z ↦ ?_⟩
  rw [h.root] at hr hα
  have h1 : 1 ≤ log k := by linarith only [h.lge, h.big.one]
  have hi : 1 / log k ≤ 1 := (div_le_one h.lpos).mpr h1
  have he : rate k α ≤ 2 * log k := by
    linarith only [hα, h.scale, h.bound, h.lge, h.big.one, gammaStar_lt_one, hi,
      one_div_pos.mpr h.big.pos]
  exact hN n (le_trans (le_max_right _ _) hn) _ α he r θ ht (h.layers hr).1 ha z

end

end

end Papers.arxiv_2611_05981.FlowScore
