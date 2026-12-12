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

public import Papers.arxiv_2611_05981.ConnectivityAlgorithm
public import Papers.arxiv_2611_05981.ConnectivityComparison
public import Papers.arxiv_2611_05981.SoftFieldCritical

/-!
# Connectivity at the paper's critical parameter
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

open Finset

noncomputable section

open Filter Augmentation ConnectEvents Escape LocalRepair SoftField

/-- The density on the right of the bound in Theorem 1.1. -/
@[expose] def endpoint (k : ℕ) := connectivityDensity k gammaStar

/-- The exact probability that the counted algorithm returns a path
on the original draw and this pair of solutions. -/
@[expose] def success {n k m : ℕ} (hkn : k ≤ n) (b T : ℕ) (d : FormulaDraw n k m)
    (σ τ : Assignment n) : ℝ :=
  ∑ a, drawMass hkn a * scheduleRate (fun us : Schedule n (T * n) ↦
    (ConnectCost.run (rule k) b d a σ τ us).path.isSome)

theorem success_eq {n k m : ℕ} (hkn : k ≤ n) (b T : ℕ) (d : FormulaDraw n k m) :
    success hkn b T d = runProbability hkn (rule k) b (T * n) d := by
  funext σ τ
  simp only [success, ConnectCost.run_eq]
  rfl

open scoped Classical in
/-- The probability guarantees of Theorem 1.1 and a uniform scan bound,
with relative density loss tending to zero. -/
theorem eventual_below_endpoint :
    ∀ᶠ k : ℕ in atTop, ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
      ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
        (m : ℝ) / n ≤ (1 - relativeGap k) * endpoint k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d :=
  eventual_algorithm gammaStar

open scoped Classical in
/-- At the full density endpoint two probabilistic inputs are required.
The comparison uses only the exploration of a single root. -/
theorem eventual_endpoint_of_local_inputs :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop,
      ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
        ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
          (1 ≤ m → FlowInput hkn m D ∧ ForwardComparison hkn m) →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d := by
  filter_upwards [eventual_run_of_comparison gammaStar_bounds.2] with k hk
  filter_upwards [hk] with D hd
  obtain ⟨T, ht, b, hb, hn⟩ := ((eventually_gt_atTop 0).and hd).exists
  obtain ⟨C, hc⟩ := runBounds k T b hb
  refine ⟨T, b, C, ht, hb, hc, ?_⟩
  simpa only [success_eq, endpoint] using hn

end

end

end Papers.arxiv_2611_05981.Connectivity
