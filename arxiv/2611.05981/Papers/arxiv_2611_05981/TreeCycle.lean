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

public import Papers.arxiv_2611_05981.BallSensitivity
public import Papers.arxiv_2611_05981.StarCore

/-!
# Cycles in a factor ball

A ball containing a cycle has at least as many edges as vertices, even though
the restricted Levi graph also has isolated vertices outside the ball. Every
clause reached in an even-radius ball has its whole scope there. Hence a cycle
forces an excess of clauses supported on the ball's variable set.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset SimpleGraph

/-- A connected vertex set in a graph with a cycle has size at most the total
number of edges. A spanning forest connects the set and omits at least one edge. -/
private theorem card_le_edges_of_cycle {V : Type} [Finite V] {G : SimpleGraph V}
    (hc : ¬ G.IsAcyclic) (v : V) (S : Finset V) (h : ∀ u ∈ S, G.Reachable v u) :
    S.card ≤ G.edgeSet.ncard := by
  classical
  obtain ⟨T, ht, ha, hr⟩ := exists_isAcyclic_reachable_eq_le (G := G)
  have hlt : T < G := lt_of_le_of_ne ht fun he ↦ hc (he ▸ ha)
  have hstrict := Set.ncard_lt_ncard (edgeSet_strict_mono hlt)
  let := Fintype.ofFinite V
  let := Fintype.ofFinite T.ConnectedComponent
  have hcover : (insert v Sᶜ).image T.connectedComponentMk = univ := by
    apply eq_univ_of_forall
    refine ConnectedComponent.ind fun u ↦ ?_
    by_cases hu : u ∈ S
    · refine mem_image.mpr ⟨v, mem_insert_self _ _, ConnectedComponent.sound ?_⟩
      rw [hr]
      exact h u hu
    · exact mem_image.mpr ⟨u, mem_insert_of_mem (mem_compl.mpr hu), rfl⟩
  have hcomp : Fintype.card T.ConnectedComponent ≤ Fintype.card V - S.card + 1 := by
    rw [← card_univ, ← hcover, ← card_compl]
    exact card_image_le.trans (card_insert_le _ _)
  have hcount := ha.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcount
  have := S.card_le_univ
  omega

variable {n m k r : ℕ} {F : Formula n m}

private theorem levi_edge_bound (hw : ∀ j, (F j).vars.card = k)
    (J : Finset (Fin m)) (U : Finset (Fin n)) :
    (restrictedFactorGraph F J U).leviGraph.edgeSet.ncard ≤ J.card * k := by
  let E (j : Fin m) : Finset (Sym2 (Fin n ⊕ Fin m)) :=
    (F j).vars.image fun u ↦ s(Sum.inl u, Sum.inr j)
  have hsub : (restrictedFactorGraph F J U).leviGraph.edgeSet ⊆ ↑(J.biUnion E) := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet]
      intro hadj
      cases a <;> cases b
      · simp at hadj
      · obtain ⟨hj, hu, _⟩ := restrictedFactorGraph_adj.mp hadj
        exact mem_biUnion.mpr ⟨_, hj, mem_image.mpr ⟨_, hu, rfl⟩⟩
      · obtain ⟨hj, hu, _⟩ := restrictedFactorGraph_adj.mp hadj.symm
        exact mem_biUnion.mpr ⟨_, hj, mem_image.mpr ⟨_, hu, Sym2.eq_swap⟩⟩
      · simp at hadj
  refine (Set.ncard_le_ncard hsub).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_biUnion_le_card_mul J E k fun j _ ↦ card_image_le.trans (hw j).le

private theorem levi_parity {I : Finset (Fin m)} {a b : Fin n ⊕ Fin m}
    (p : (restrictedFactorGraph F I univ).leviGraph.Walk a b) :
    p.length % 2 = if a.isLeft = b.isLeft then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [Walk.length_cons]
    cases u <;> cases v <;> cases w <;> simp_all <;> omega

/-- The distance to a clause is odd, leaving room in the ball for one more
step to any variable in its scope. -/
theorem factorBall_clauses_retained_in (F : Formula n m) (I : Finset (Fin m)) (r : ℕ) (v : Fin n) :
    (factorBall F I r v).2 ⊆ retained F (factorBall F I r v).1 := by
  intro j hj
  obtain ⟨p, hp⟩ := mem_factorBall_clauses.mp hj
  have hodd : p.length % 2 = 1 := by simpa using levi_parity p
  refine mem_retained.mpr fun u hu ↦ mem_factorBall_variables.mpr
    ⟨p.concat (restrictedFactorGraph_adj.mpr
      ⟨factorBall_clauses_subset hj, hu, mem_univ u⟩).symm, ?_⟩
  rw [Walk.length_concat]
  omega

theorem factorBall_clauses_retained (F : Formula n m) (r : ℕ) (v : Fin n) :
    (factorBall F univ r v).2 ⊆ retained F (factorBall F univ r v).1 := by
  exact factorBall_clauses_retained_in F univ r v

/-- In a formula of width `k`, a cyclic ball contains at most `k - 1` variables
per clause occurrence retained on its variable set. -/
theorem cyclic_ball_dense_in {I : Finset (Fin m)} (hw : ∀ j, (F j).vars.card = k) (v : Fin n)
    (hc : ¬ (restrictedFactorGraph F (factorBall F I r v).2
      (factorBall F I r v).1).leviGraph.IsAcyclic) :
    (factorBall F I r v).1.card ≤ (k - 1) * (retained F (factorBall F I r v).1).card := by
  let B := factorBall F I r v
  have hsize : (B.1.disjSum B.2).card ≤ B.2.card * k := by
    refine (card_le_edges_of_cycle hc (.inl v) _ ?_).trans (levi_edge_bound hw _ _)
    intro a ha
    cases a with
    | inl u =>
      obtain ⟨p, _⟩ := factorBall_variable_walk (Subset.refl _) (Subset.refl _)
        (inl_mem_disjSum.mp ha)
      exact ⟨p⟩
    | inr j =>
      obtain ⟨p, _⟩ := factorBall_clause_walk (Subset.refl _) (Subset.refl _)
        (inr_mem_disjSum.mp ha)
      exact ⟨p⟩
  rw [card_disjSum, Nat.mul_comm] at hsize
  refine le_trans ?_ (Nat.mul_le_mul_left (k - 1) (card_le_card
    (factorBall_clauses_retained_in F I r v)))
  change B.1.card ≤ (k - 1) * B.2.card
  rw [Nat.sub_mul, one_mul]
  omega

theorem cyclic_ball_dense (hw : ∀ j, (F j).vars.card = k) (v : Fin n)
    (hc : ¬ (restrictedFactorGraph F (factorBall F univ r v).2
      (factorBall F univ r v).1).leviGraph.IsAcyclic) :
    (factorBall F univ r v).1.card ≤ (k - 1) * (retained F (factorBall F univ r v).1).card := by
  exact cyclic_ball_dense_in hw v hc

end

end Papers.arxiv_2611_05981
