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

public import Papers.arxiv_2611_05981.RepairIndependentData

/-!
# Available roots for arbitrary intermediate formulas
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

variable {d : FormulaDraw n k j} {I : Finset (Fin j)}
  {A : Multiset (RandomClause n k)} {B : Finset (Fin n)}

theorem reduced_accept (z : Assignment n) (B : Finset (Fin n))
    (A : Multiset (RandomClause n k)) : reduced z B (accept z A) = reduced z B A := by
  rw [reduced, accept, Multiset.filter_filter, reduced]
  apply Multiset.filter_congr
  intro c _
  have he : ¬sat (drawClause c) z ⊆ B → (sat (drawClause c) z).Nonempty := by
    intro h
    by_contra h'
    exact h ((not_nonempty_iff_eq_empty.mp h').symm ▸ empty_subset _)
  exact ⟨And.left, fun h ↦ ⟨h, he h⟩⟩

theorem available (he : sampleAt d I = accept z A) (B : Finset (Fin n)) :
    AvailableRoots (drawFormula d) I z k B (unavailable z B A) := by
  classical
  let J := I.filter fun j ↦ ¬sat (drawClause (d j)) z ⊆ B
  have hj : sampleAt d J = bag (indexed (reduced z B A)) := by
    rw [bag_indexed, ← reduced_accept z B A, ← he]
    exact sampleAt_filter d I (fun c ↦ ¬sat (drawClause c) z ⊆ B)
  obtain ⟨e, hi⟩ := Neighborhood.enumerate hj
  let f := e.toEmbedding.trans (Function.Embedding.subtype (fun j ↦ j ∈ J))
  have ha : AvailableRoots (drawFormula (indexed (reduced z B A))) univ z k B
      (unavailable z B A) := by
    intro v hv
    by_contra h
    exact hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have eq (i) : drawFormula (indexed (reduced z B A)) i = drawFormula d (f i) :=
    congrArg drawClause (hi i).symm
  refine ha.transfer f (fun i ↦ (mem_filter.mp (e i).property).1)
    (fun i ↦ congrArg Clause.vars (eq i)) (fun i ↦ congrArg (fun c ↦ sat c z) (eq i)) ?_
  intro j hj hd
  obtain ⟨i, hi⟩ := e.surjective ⟨j, mem_filter.mpr ⟨hj, hd⟩⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem blocked_count (he : sampleAt d I = accept z A)
    {P : Multiset (RandomClause n k)} (hp : bag d ≤ P) (B : Finset (Fin n)) :
    (noTree (drawFormula d) I z k B).card ≤ P.countP (blockedMark z B (unavailable z B A)) := by
  classical
  refine le_trans ?_ (Multiset.countP_le_of_le _ hp)
  rw [countP_bag]
  exact card_le_card fun j hj ↦ mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hj).2.1, noTree_vars (available he B) hj⟩

theorem forcing_count (he : sampleAt d I = accept z A) (B : Finset (Fin n)) :
    (forcedIn (drawFormula d) I z B).card ≤
      (forcedIn (drawFormula (indexed A)) (kept A z) z B).card := by
  rw [card_forcedIn]
  have hp : sampleAt d I ≤ A := he.le.trans (Multiset.filter_le _ _)
  refine le_trans ?_ (Multiset.countP_le_of_le _ hp)
  rw [Multiset.countP_eq_card_filter, ← sampleAt_filter]
  have size (J : Finset (Fin j)) : (sampleAt d J).card = J.card := by
    let F : Multiset (RandomClause n k) →+ ℕ := ⟨⟨Multiset.card, rfl⟩, Multiset.card_add⟩
    change F (∑ i ∈ J, {d i}) = _
    rw [map_sum]
    change (∑ i ∈ J, Multiset.card {d i}) = _
    simp
  rw [size]
  refine card_le_card fun j hj ↦ ?_
  obtain ⟨hf, hs⟩ := mem_filter.mp hj
  obtain ⟨hi, hc⟩ := mem_filter.mp hf
  obtain ⟨v, hv⟩ := card_eq_one.mp hc
  rw [hv] at hs
  exact mem_filter.mpr ⟨hi, v, singleton_subset_iff.mp hs, hv⟩

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
