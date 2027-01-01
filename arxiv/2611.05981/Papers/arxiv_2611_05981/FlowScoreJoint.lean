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

public import Papers.arxiv_2611_05981.FlowScoreResult
public import Papers.arxiv_2611_05981.FlowScoreGain

/-!
# The common depth and retention probability in the two planted experiments
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset TreeFlow SoftField Reveal

open scoped NNReal

/-- The parameters from Theorem 4.8(iii) simultaneously satisfy Lemma 4.11(ii).
Both tree averages use the normalized Hamming flow of the actual transition. -/
theorem planted_flow :
    ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, ∃ hN : k ≤ N, ∀ α : ℝ≥0,
      rate k α ≤ log k + log (log k) + gammaStar - 1 / log (log k) ^ (1 / 16 : ℝ) +
        1 / log k →
      ∃ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
        (r : ℝ) + 1 ≤ (2 * (depthConstant + 1) + 3) * log (log k) ^ (1 / 16 : ℝ) ∧
        log k ^ 10 / k ≤ expectedFlow (satisfied (k - 1)) k (rate k α) θ r ∧
        log k ^ 10 / k ≤ expectedFlow (active (k - 1)) k (rate k α) θ r ∧
        ∀ (n : ℕ) (hn : N ≤ n) (z : Assignment n),
          planted (hN.trans hn) α z (fun S ↦
            if (∑ o, Reveal.score r θ S z o) < log k ^ 10 / k * n / 2 then 1 else 0) ≤
            3 * exp (-exponent k (r + 1) * n) := by
  filter_upwards [eventual_concentration] with k hk
  obtain ⟨N, hN, h⟩ := hk
  refine ⟨N, hN, fun α hα ↦ ?_⟩
  obtain ⟨r, θ, ht, hr, hs, ha, hc⟩ := h α hα
  have hμ := rate_nonneg k α
  exact ⟨r, θ, ht, hr, hs.trans (flow_ge (satisfied_admissible _) hμ ht k r),
    ha.trans (flow_ge (active_admissible _) hμ ht k r), hc⟩

end

end

end Papers.arxiv_2611_05981.FlowScore
