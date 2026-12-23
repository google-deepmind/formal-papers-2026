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

public import Papers.arxiv_2611_05981.NeighborhoodPlanted

/-!
# The two probability bounds of Theorem 1.1 at the full endpoint
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Filter Finset Augmentation ConnectEvents LocalRepair

open scoped Classical in
/-- At every density in Theorem 1.1 the same pair of integer parameters
works for all sufficiently large n. The probability over formulas and the
conditional probability in Typical both have failure at most 1/n. The
scan bounds are recorded separately from the full cost of execution. -/
theorem eventual_endpoint :
    ∀ᶠ k : ℕ in atTop, ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d := by
  filter_upwards [eventual_endpoint_of_mean, Neighborhood.eventual_planted_mean] with k h hμ
  obtain ⟨T, b, C, ht, hb, hc, hn⟩ := h
  refine ⟨T, b, C, ht, hb, hc, ?_⟩
  filter_upwards [hn, hμ] with n hw hs
  obtain ⟨hkn, hd⟩ := hw
  exact ⟨hkn, fun m hm ↦ hd m hm (fun _ ↦ hs hkn m hm)⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
