/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "Sharp Bounds for the Reduced
   Sigma Index of Trees", arXiv:2612.31391 (v1), https://arxiv.org/abs/2612.31391.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2612_31391.Defs
import Papers.arxiv_2612_31391.Spider
public import Papers.arxiv_2612_31391.SigmaDelta
import Papers.arxiv_2612_31391.Caterpillar

/-!
# Non-vacuity witnesses

* `pathGraph_four_isTree`: the path `P₄` is a tree of order `4 ≥ 3`, so the hypotheses of
  Theorems 3.1, 3.2, 4.2 and 4.3 and of Proposition 4.1 are satisfiable;
* `isTree_spider222`, `theorem_4_3_eq_spider222`, `theorem_4_3_eq_starGraph`: the spider
  `S_{2,2,2}` and the star `S_4` are trees attaining equality in Eq. (13);
* `isSpine_pathGraph_four`, `isCaterpillar_pathGraph_four`, `leaves_pathGraph_four`,
  `corollary_5_2_pathGraph_four`: `P₄` is the caterpillar `T_{2,1}` (spine `v₁ v₂ = 1 2`, one
  pendant leaf at each spine vertex), so the hypotheses of Proposition 5.1 and Corollary 5.2 are
  satisfiable; Corollary 5.2 gives `n = 4`, `σ(P₄) = 2`, `σ_red(P₄) = 4`.
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

/-- `P₄` is a tree of order `4 ≥ 3`. -/
theorem pathGraph_four_isTree : (pathGraph 4).IsTree ∧ 3 ≤ Fintype.card (Fin 4) :=
  ⟨isTree_pathGraph.mpr (by norm_num), by decide⟩

/-- Every vertex of `S_{2,2,2}` is reachable from the centre. -/
theorem reachable_spider222 (x : Option (Σ i : Fin 3, Fin (![2, 2, 2] i))) :
    (spiderGraph ![2, 2, 2]).Reachable none x := by
  rcases x with _ | ⟨i, j⟩
  · rfl
  · have hk : ![2, 2, 2] i = 2 := by fin_cases i <;> rfl
    have hj : (j : ℕ) < 2 := lt_of_lt_of_eq j.isLt hk
    have h0 : (spiderGraph ![2, 2, 2]).Reachable none (some ⟨i, ⟨0, by omega⟩⟩) :=
      Adj.reachable ((spiderGraph_adj_none_some _).mpr rfl)
    rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with h | h
    · rwa [show j = ⟨0, by omega⟩ from Fin.ext h]
    · refine h0.trans (Adj.reachable ?_)
      exact (spiderGraph_adj_some_some _ _).mpr ⟨rfl, Or.inl (by rw [h])⟩

/-- The spider `S_{2,2,2}` is a tree. -/
theorem isTree_spider222 : (spiderGraph ![2, 2, 2]).IsTree := by
  rw [isTree_iff_connected_and_card, connected_iff_exists_forall_reachable,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  exact ⟨⟨none, reachable_spider222⟩, by decide⟩

/-- The spider `S_{2,2,2}` attains equality in Eq. (13): `σ = 6 = 3² · 2² / 6`. -/
theorem theorem_4_3_eq_spider222 :
    (sigma (spiderGraph ![2, 2, 2]) : ℝ) =
      ((spiderGraph ![2, 2, 2]).maxDegree : ℝ) ^ 2 *
          (((spiderGraph ![2, 2, 2]).maxDegree : ℝ) - 1) ^ 2 /
        ((Fintype.card (Option (Σ i : Fin 3, Fin (![2, 2, 2] i))) : ℝ) - 1) := by
  obtain ⟨-, hiff⟩ := theorem_4_3 isTree_spider222 (by rw [card_spider222]; norm_num)
  exact hiff.mpr (Or.inr ⟨Iso.refl⟩)

/-- The star `S_4` attains equality in Eq. (13). -/
theorem theorem_4_3_eq_starGraph :
    (sigma (starGraph (0 : Fin 4)) : ℝ) =
      ((starGraph (0 : Fin 4)).maxDegree : ℝ) ^ 2 *
          (((starGraph (0 : Fin 4)).maxDegree : ℝ) - 1) ^ 2 / ((Fintype.card (Fin 4) : ℝ) - 1) := by
  obtain ⟨-, hiff⟩ := theorem_4_3 (isTree_starGraph (0 : Fin 4)) (by decide)
  exact hiff.mpr (Or.inl ⟨0, rfl⟩)

/-- `1 2` is the spine of `P₄ = 0 1 2 3`. -/
theorem isSpine_pathGraph_four : IsSpine (pathGraph 4) ![(1 : Fin 4), 2] := by
  refine ⟨by decide, fun w => ?_, by decide⟩
  rw [Set.mem_range]
  revert w
  decide

/-- `P₄` is a caterpillar. -/
theorem isCaterpillar_pathGraph_four : IsCaterpillar (pathGraph 4) :=
  isCaterpillar_of_isSpine (isTree_pathGraph.mpr (by norm_num)) isSpine_pathGraph_four

/-- Each spine vertex of `P₄` carries exactly one pendant leaf, so `P₄ = T_{2,1}`. -/
theorem leaves_pathGraph_four (i : Fin 2) :
    #{x ∈ (pathGraph 4).neighborFinset (![(1 : Fin 4), 2] i) | (pathGraph 4).degree x = 1} = 1 := by
  revert i
  decide

/-- Corollary 5.2 for `T_{2,1} = P₄`: `n = 4`, `σ = 2`, `σ_red = 4`. -/
theorem corollary_5_2_pathGraph_four :
    Fintype.card (Fin 4) = 2 * (1 + 1) ∧ sigma (pathGraph 4) = 2 ∧ sigmaRed (pathGraph 4) = 4 := by
  obtain ⟨hn, hσ, hred⟩ := corollary_5_2 isCaterpillar_pathGraph_four le_rfl
    isSpine_pathGraph_four leaves_pathGraph_four
  refine ⟨hn, ?_, ?_⟩
  · rw [hσ, ite_eq_left rfl]
    norm_num
  · rw [hred]
    norm_num

end Papers.arxiv_2612_31391
