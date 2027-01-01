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

public import Papers.arxiv_2611_05981.PruneMask
public import Papers.arxiv_2611_05981.RevealFlow

/-!
# Applying clause pruning to the marked score
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

open Augmentation ConnectEvents Escape LocalRepair Spread

variable {d : FormulaDraw n k m} {d' : FormulaDraw n k l} {B : Finset (Fin m)}

theorem clause_in_sample (he : sampleAt d B = sampleAt d' J) (h : e ∈ J) :
    ∃ j ∈ B, drawFormula d j = drawFormula d' e := by
  have hm : d' e ∈ sampleAt d' J :=
    Multiset.mem_sum.mpr ⟨e, h, Multiset.mem_singleton_self _⟩
  rw [← he] at hm
  obtain ⟨j, hj, heq⟩ := Multiset.mem_sum.mp hm
  exact ⟨j, hj, congrArg drawClause (Multiset.mem_singleton.mp heq).symm⟩

theorem Trim.reindex (h : Trim F I (drawFormula d) B o H x)
    (he : sampleAt d B = sampleAt d' J) :
    Trim F I (drawFormula d') J o H x := by
  have ht : LocallyTreeStructured (drawFormula d) B H m o :=
    ⟨h.small, fun _ _ ↦ (card_le_univ _).trans_eq (Fintype.card_fin m)⟩
  refine ⟨h.full, (tree_mask_congr he ht).1, h.valid, ?_, ?_, ?_⟩
  · intro e he'
    obtain ⟨j, hj, heq⟩ := clause_in_sample he he'
    rw [← heq]
    exact h.source j hj
  · intro e he'
    obtain ⟨j, hj, heq⟩ := clause_in_sample he he'
    rw [← heq]
    exact h.sparse j hj
  · intro a ha v hv r hr hnear hs
    rw [near, ← sampleAt_coVariables he] at hnear
    obtain ⟨j, hj, hfg⟩ := h.keep a ha v hv r hr hnear hs
    obtain ⟨e, he', heq⟩ := clause_in_sample he.symm hj
    exact ⟨e, he', hfg.trans heq.symm⟩

/-- Turn a successful marked-ball read into the exact correspondence
of the two indexed formulas, including repeated occurrences. -/
theorem trim_read {S A : Multiset (RandomClause n k)}
    (hx : Satisfies (drawFormula (indexed S)) univ x)
    (ht : ForestAt (drawFormula (indexed S)) univ o (L + 1))
    (he : readBall (L + 1) S x o = some A) :
    Trim (drawFormula (indexed S)) univ (drawFormula (indexed A)) univ o (L + 1) x := by
  classical
  let d := indexed S
  let K := univ.filter fun j ↦ active x (d j)
  have hk (j) : j ∈ K ↔ j ∈ univ ∧ (sat (drawFormula d j) x).card ≤ 2 := by
    simp only [K, mem_filter]
    exact and_congr_right fun hj ↦ and_iff_right (card_pos.mpr (hx j hj))
  have ha : alive S x = S := by
    apply Multiset.filter_eq_self.mpr
    intro c hc
    obtain ⟨j, hj, rfl⟩ := (indexed_mem S c).mp hc
    exact hx j hj
  have hread := readBall_eq d univ (L + 1) x o
  rw [show sampleAt d univ = S from bag_indexed S, ha, he] at hread
  change some A = extractBall d (truncatedBall (drawFormula d) K (L + 1) (k ^ 4) o) at hread
  have hball : sampleAt d (factorBall (drawFormula d) K (L + 1) o).2 = A := by
    by_cases hu : LocallyTreeStructured (drawFormula d) K (L + 1) (k ^ 4) o
    · have hn : (factorBall (drawFormula d) K (L + 1) o).1.Nonempty :=
        ⟨o, root_mem_ball _ _ _⟩
      simpa only [truncatedBall, ite_eq_left hu, extractBall, ite_eq_left hn, Option.some.injEq]
        using hread.symm
    · simp [truncatedBall, hu, extractBall] at hread
  exact (trim_mask ht hx hk factorBall_clauses_subset Subset.rfl).reindex
    (hball.trans (bag_indexed A).symm)

theorem pruning (n k L : ℕ) (hp : θ ∈ Set.Icc (0 : ℝ) 1) : Pruning n k L θ := by
  intro S z i hz ht A he y
  exact ((trim_read hz ht he).update_eq (y := y) k hp).symm

/-- Lemma 4.11(i) on the retained formula. Rejected balls have score zero. -/
theorem dominates (hp : θ ∈ Set.Icc (0 : ℝ) 1) (hL : L + 1 ≤ 2 * k + 4) (D : ℕ) :
    Dominates D (kernel D L θ) (score (n := n) (k := k) L θ) :=
  dominates_of_pruning hp hL (pruning _ _ _ hp) D

end

end

end Papers.arxiv_2611_05981.Reveal
