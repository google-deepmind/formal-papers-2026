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

public import Papers.arxiv_2611_05981.EscapeWitnessTree

/-!
# Local updates under reindexing of the retained clauses

Enumerating the retained multiset or keeping its original occurrence
indices gives the same variable neighborhoods, solutions and local
tree tests. The tree test also passes to smaller radii.
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

open Finset Augmentation ConnectEvents Escape Spread

variable {n k : ℕ}

private theorem alive_exists (S : Multiset (RandomClause n k)) (z : Assignment n)
    (p : RandomClause n k → Prop) :
    (∃ j ∈ univ, p (indexed (alive S z) j)) ↔ ∃ j ∈ kept S z, p (indexed S j) := by
  constructor
  · rintro ⟨j, hj, hp⟩
    have hc := (indexed_mem (alive S z) _).mpr ⟨j, hj, rfl⟩
    obtain ⟨hc, hz⟩ := Multiset.mem_filter.mp hc
    obtain ⟨i, hi, he⟩ := (indexed_mem S _).mp hc
    exact ⟨i, mem_filter.mpr ⟨hi, he.symm ▸ hz⟩, he.symm ▸ hp⟩
  · rintro ⟨j, hj, hp⟩
    obtain ⟨hj, hz⟩ := mem_filter.mp hj
    have hc : indexed S j ∈ alive S z :=
      Multiset.mem_filter.mpr ⟨(indexed_mem S _).mpr ⟨j, hj, rfl⟩, hz⟩
    obtain ⟨i, hi, he⟩ := (indexed_mem _ _).mp hc
    exact ⟨i, hi, he.symm ▸ hp⟩

/-- Reindexing preserves all one-step variable neighborhoods. -/
theorem alive_ball (S : Multiset (RandomClause n k)) (z : Assignment n) :
    coVariables (drawFormula (indexed (alive S z))) univ =
      coVariables (drawFormula (indexed S)) (kept S z) := by
  funext u
  ext v
  simp only [coVariables, incidentClauses, mem_biUnion, mem_filter, and_assoc]
  exact alive_exists S z (fun c ↦ u ∈ (drawClause c).vars ∧ v ∈ (drawClause c).vars)

/-- The solutions of the retained multiset satisfy exactly the retained indices. -/
theorem alive_sat (S : Multiset (RandomClause n k)) (z x : Assignment n) :
    Satisfies (drawFormula (indexed (alive S z))) univ x ↔
      Satisfies (drawFormula (indexed S)) (kept S z) x := by
  simpa only [not_exists, not_and, not_not, Satisfies, drawFormula] using
    not_congr (alive_exists S z (fun c ↦ ¬(sat (drawClause c) x).Nonempty))

/-- The tree and degree conditions also preserve all clause multiplicities. -/
theorem alive_tree (S : Multiset (RandomClause n k)) (z : Assignment n) (r D : ℕ) (i : Fin n) :
    LocallyTreeStructured (drawFormula (indexed (alive S z))) univ r D i ↔
      LocallyTreeStructured (drawFormula (indexed S)) (kept S z) r D i := by
  have he := (bag_indexed (alive S z)).trans (alive_kept S z).symm
  exact ⟨tree_mask_congr he, tree_mask_congr he.symm⟩

/-- A smaller ball inherits acyclicity and the whole-formula degree bounds. -/
theorem tree_antitone {m : ℕ} {F : Formula n m} {I : Finset (Fin m)}
    {r s D : ℕ} {o : Fin n} (hr : r ≤ s) (ht : LocallyTreeStructured F I s D o) :
    LocallyTreeStructured F I r D o := by
  have hv : (factorBall F I r o).1 ⊆ (factorBall F I s o).1 := by
    intro u hu
    obtain ⟨p, hp⟩ := mem_factorBall_variables.mp hu
    exact mem_factorBall_variables.mpr ⟨p, hp.trans (Nat.mul_le_mul_left 2 hr)⟩
  have hc : (factorBall F I r o).2 ⊆ (factorBall F I s o).2 := by
    intro j hj
    obtain ⟨p, hp⟩ := mem_factorBall_clauses.mp hj
    exact mem_factorBall_clauses.mpr ⟨p, hp.trans (Nat.mul_le_mul_left 2 hr)⟩
  refine ⟨SimpleGraph.IsAcyclic.anti ?_ ht.1, fun u hu ↦ ht.2 u (hv hu)⟩
  rintro (u | i) (v | j) ha
  · simp at ha
  · obtain ⟨hj, huj, hu⟩ := restrictedFactorGraph_adj.mp ha
    exact restrictedFactorGraph_adj.mpr ⟨hc hj, huj, hv hu⟩
  · obtain ⟨hi, hvi, hv'⟩ := restrictedFactorGraph_adj.mp ha.symm
    exact (restrictedFactorGraph_adj.mpr ⟨hc hi, hvi, hv hv'⟩).symm
  · simp at ha

end

end Papers.arxiv_2611_05981.Reveal
