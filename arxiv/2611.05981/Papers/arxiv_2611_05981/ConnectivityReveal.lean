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

public import Papers.arxiv_2611_05981.ConnectivityThreshold
public import Papers.arxiv_2611_05981.RevealFlow

/-!
# Two estimates on Algorithm 1 suffice for connectivity at the endpoint
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Finset Filter Augmentation ConnectEvents Escape LocalRepair

open scoped Classical in
/-- Theorem 1.1 at the specified endpoint, conditional on the clause
pruning law and a finite planted mean bound for the explicit local update.
These hypotheses are used only above the unforced-root threshold.
The scan bound and the success probability concern the same path algorithm. -/
theorem eventual_endpoint_of_reveal :
    ∀ᶠ k : ℕ in atTop, ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
        (entropyDensity k < (m : ℝ) / n →
          ∃ (L : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 ∧
            L + 1 ≤ 2 * k + 4 ∧ L + 1 ≤ ⌈Real.log k ^ 6⌉₊ ∧ Reveal.Pruning n k L θ ∧
            ∀ z, 4 * entropyTolerance k * n ≤
              poissonMass (clauseWeight hkn) (total (Reveal.score L θ) z) m) →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d := by
  filter_upwards [eventual_endpoint_of_entropy_flow] with k hr
  obtain ⟨D, T, b, C, ht, hb, hc, hn⟩ := hr.exists
  refine ⟨T, b, C, ht, hb, hc, ?_⟩
  filter_upwards [hn] with n hw
  obtain ⟨hkn, h⟩ := hw
  refine ⟨hkn, fun m hm hi ↦ h m hm ?_⟩
  intro hgt
  obtain ⟨_, _, hp, hL, hr', hc', hmean⟩ := hi hgt
  exact Reveal.flow_at_of_reveal hp hL hr' hc' hmean D

end

end

end Papers.arxiv_2611_05981.Connectivity
