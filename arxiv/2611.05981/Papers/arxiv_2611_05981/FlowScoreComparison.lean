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

public import Papers.arxiv_2611_05981.PruneResult

/-!
# Comparison for arbitrary tree neighborhoods
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Finset Reveal Escape Spread LocalRepair ConnectEvents

variable {n k r : ℕ} {θ : ℝ}

/-- Lemma 4.11(i). The full update on a tree dominates the score, with equality
when the active neighborhood at the same radius passes the degree and tree tests. -/
theorem comparison (hp : θ ∈ Set.Icc (0 : ℝ) 1) (S : Multiset (RandomClause n k))
    (z : Assignment n) (i : Fin n)
    (hz : Satisfies (drawFormula (indexed S)) univ z)
    (ht : (restrictedFactorGraph (drawFormula (indexed S))
      (factorBall (drawFormula (indexed S)) univ (r + 1) i).2
      (factorBall (drawFormula (indexed S)) univ (r + 1) i).1).leviGraph.IsAcyclic) :
    score r θ S z i ≤ flow r θ S z i ∧
      (LocallyTreeStructured (drawFormula (indexed (S.filter (active z))))
        univ (r + 1) (k ^ 4) i → score r θ S z i = flow r θ S z i) := by
  let d := indexed (S.filter (active z))
  by_cases ha : LocallyTreeStructured (drawFormula d) univ (r + 1) (k ^ 4) i
  · let B := factorBall (drawFormula d) univ (r + 1) i
    have hB : B.1.Nonempty := ⟨i, root_mem_ball _ _ _⟩
    have he : readBall (r + 1) S z i = some (sampleAt d B.2) := by
      change extractBall d (truncatedBall (drawFormula d) univ (r + 1) (k ^ 4) i) = _
      rw [truncatedBall, ite_eq_left ha, extractBall, ite_eq_left hB]
    have h : score r θ S z i = flow r θ S z i := by
      simp only [score, he, Option.map_some, Option.getD_some, flow,
        pruning _ _ _ hp S z i hz ht _ he]
    exact ⟨h.le, fun _ ↦ h⟩
  · have he : readBall (r + 1) S z i = none := by
      change extractBall d (truncatedBall (drawFormula d) univ (r + 1) (k ^ 4) i) = _
      simp [truncatedBall, ha, extractBall]
    refine ⟨?_, fun hh ↦ (ha hh).elim⟩
    simpa only [score, he, Option.map_none, Option.getD_none] using
      (flow_unit (L := r) hp S z i).1

end

end

end Papers.arxiv_2611_05981.FlowScore
