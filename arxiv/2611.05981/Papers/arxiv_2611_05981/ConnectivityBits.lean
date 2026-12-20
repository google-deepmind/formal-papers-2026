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

public import Papers.arxiv_2611_05981.BitsBudget
public import Papers.arxiv_2611_05981.ConnectivityRange

/-!
# The full endpoint with a bounded fair-bit tape
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Filter Finset Augmentation ConnectEvents LocalRepair

open FairBits

theorem fair_dominates {n k m : ℕ} (hn : 0 < n) (hk : k ≤ n) (T b : ℕ)
    (d : FormulaDraw n k m) (σ τ : Assignment n) :
    success hk b T d σ τ ≤ chance hn hk (cutoff k) b T d σ τ := by
  rw [chance_eq, success_eq]
  exact probability_ge hn hk _ _ _ _ _

open scoped Classical in
/-- Both probabilities, the giant set and the length bound in Theorem 1.1
for the executable algorithm with two fixed blocks of fair random bits. -/
theorem eventual_fair :
    ∀ᶠ k : ℕ in atTop, ∃ T b : ℕ, 0 < T ∧ 0 < b ∧
      ∀ᶠ n : ℕ in atTop, ∃ (hn : 0 < n) (hk : k ≤ n), ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
        1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
          Typical (drawFormula d) (chance hn hk (cutoff k) b T d) (budget n m T b),
            drawMass hk d := by
  filter_upwards [eventual_endpoint] with k h
  obtain ⟨T, b, _, ht, hb, _, hh⟩ := h
  refine ⟨T, b, ht, hb, ?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with n hw hn
  obtain ⟨hk, he⟩ := hw
  refine ⟨hn, hk, fun m hm ↦ (he m hm).trans ?_⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ ↦ (drawMass_pos hk d).le)
  intro d hd
  obtain ⟨hu, htyp⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hu, htyp.mono (fun σ _ τ _ ↦ fair_dominates hn hk T b d σ τ)⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
