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

public import Papers.arxiv_2611_05981.ConnectivityEndpoint
public import Papers.arxiv_2611_05981.RepairFull

/-!
# Reduction of Theorem 1.1 at the full endpoint to the planted flow estimate
-/

namespace Papers.arxiv_2611_05981.Connectivity

public section

noncomputable section

open Finset Filter Augmentation ConnectEvents Escape LocalRepair SoftField

open scoped Classical in
/-- At the exact density from Theorem 1.1, the only local input needed
for the probability guarantee is the flow estimate on the planted draw.
The packing and repair estimates hold throughout this density range. -/
theorem eventual_endpoint_of_flow :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ D : ℕ in atTop,
      ∃ T b C : ℕ, 0 < T ∧ 0 < b ∧ RunBounds k T b C ∧
        ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ, (m : ℝ) / n ≤ endpoint k →
          (1 ≤ m → FlowInput hkn m D) →
          1 - 1 / (n : ℝ) ≤ ∑ d : FormulaDraw n k m with
            Typical (drawFormula d) (success hkn b T d) (budget n m T b), drawMass hkn d := by
  filter_upwards [eventual_endpoint_of_local_inputs, eventual_forward_comparison,
    eventual_density gammaStar_bounds.2] with k h hf hd
  filter_upwards [h] with D hD
  obtain ⟨T, b, C, ht, hb, hc, hn⟩ := hD
  refine ⟨T, b, C, ht, hb, hc, ?_⟩
  filter_upwards [hn, hf] with n hw hp
  obtain ⟨hkn, hs⟩ := hw
  exact ⟨hkn, fun m hm hi ↦ hs m hm (fun hpos ↦ ⟨hi hpos, hp hkn m (hm.trans hd.2.1)⟩)⟩

end

end

end Papers.arxiv_2611_05981.Connectivity
