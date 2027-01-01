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

public import Papers.arxiv_2611_05981.ConnectivityReveal
public import Papers.arxiv_2611_05981.PruneResult

/-!
# Reduction at the full endpoint to the planted mean alone
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Finset Filter Augmentation ConnectEvents Escape LocalRepair

/-- The remaining finite mean estimate for Algorithm 1. The hidden cutoff
in `Reveal.score` is k^4. The radius is L+1, including the pinned boundary. -/
@[expose] def PlantedMean {n k : ℕ} (hkn : k ≤ n) (m : ℕ) : Prop :=
  ∃ (L : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
    L + 1 ≤ 2 * k + 4 ∧ L + 1 ≤ ⌈Real.log k ^ 6⌉₊ ∧
    ∀ z, 4 * entropyTolerance k * n ≤
      poissonMass (clauseWeight hkn) (total (Reveal.score L θ) z) m

open scoped Classical in
/-- Only a lower bound on the mean in the gap between the two densities
is required for the two probability guarantees. The same T and b apply
to every clause count in the full range. -/
theorem eventual_endpoint_of_mean :
    ∀ᶠ k : ℕ in atTop, ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
        (entropyDensity k < (m : ℝ) / n → PlantedMean hkn m) →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d := by
  filter_upwards [eventual_endpoint_of_reveal] with k hr
  obtain ⟨T, b, C, ht, hb, hc, hn⟩ := hr
  refine ⟨T, b, C, ht, hb, hc, ?_⟩
  filter_upwards [hn] with n hw
  obtain ⟨hkn, h⟩ := hw
  refine ⟨hkn, fun m hm hi ↦ h m hm ?_⟩
  intro hgt
  obtain ⟨L, θ, hp, hL, he, hmean⟩ := hi hgt
  exact ⟨L, θ, hp, hL, he, Reveal.pruning _ _ _ hp, hmean⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
