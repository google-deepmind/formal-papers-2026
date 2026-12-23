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

public import Papers.arxiv_2611_05981.RandomFormula

/-!
# Upper scores for forcing and multi-true links in Lemma 7.11

Omitted clauses at the planting assignment can be assigned new signs after
the walk. A clause of this kind can only become a multi-true link if its
scope meets the tested set in at least three variables.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

variable {n k : ℕ}

/-- A single marked clause's potential contribution to the link count. -/
@[expose] noncomputable def linkScore (z : Assignment n) (U : Finset (Fin n))
    (c : RandomClause n k) : ℝ :=
  if sat (drawClause c) z ⊆ U then
    if (sat (drawClause c) z).card = 1 then
      if 2 ≤ (U ∩ (drawClause c).vars).card then 1 else 0
    else
      if 3 ≤ (U ∩ (drawClause c).vars).card then 2 else 0
  else 0

theorem linkScore_nonneg (z : Assignment n) (U : Finset (Fin n)) (c : RandomClause n k) :
    0 ≤ linkScore z U c := by
  unfold linkScore
  split_ifs <;> norm_num

end

end Papers.arxiv_2611_05981.LocalRepair
