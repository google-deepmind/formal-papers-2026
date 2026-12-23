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

public import Papers.arxiv_2611_05981.EscapeRoot

/-!
# Reindexing the local tree witness of Lemma 7.9

The active clause occurrences can be enumerated in any order, even in an
ambient draw of a different length. Inactive vertices are isolated, so a
graph map only needs to be injective on the nonisolated vertices.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Augmentation ConnectEvents Spread

variable {n k m l r D : ℕ}

/-- Filtering the indexed occurrence set gives the retained multiset with
all its multiplicities. -/
theorem alive_kept (S : Multiset (RandomClause n k)) (z : Assignment n) :
    (∑ j ∈ kept S z, ({indexed S j} : Multiset (RandomClause n k))) = alive S z := by
  let p := fun c : RandomClause n k ↦ (sat (drawClause c) z).Nonempty
  let f : Multiset (RandomClause n k) →+ Multiset (RandomClause n k) :=
    ⟨⟨Multiset.filter p, rfl⟩, Multiset.filter_add p⟩
  change _ = f S
  refine Eq.trans ?_ (congrArg f (bag_indexed S))
  rw [bag, map_sum, kept, sum_filter]
  exact sum_congr rfl fun j _ ↦ (Multiset.filter_singleton p).symm

private theorem mask_bag {A : Type*} (d : Fin m → A) (I : Finset (Fin m)) :
    bag (fun j : Fin I.card ↦ d (I.equivFin.symm j)) =
      ∑ j ∈ I, ({d j} : Multiset A) := by
  exact (I.equivFin.symm.sum_comp (fun j ↦ ({d j.val} : Multiset A))).trans
    (I.sum_subtype (p := fun j ↦ j ∈ I) (fun _ ↦ Iff.rfl)
      (fun j ↦ ({d j} : Multiset A))).symm

private theorem mask_embedding {A : Type*} {d : Fin m → A} {e : Fin l → A}
    {I : Finset (Fin m)} {J : Finset (Fin l)}
    (he : (∑ j ∈ I, ({d j} : Multiset A)) = ∑ j ∈ J, ({e j} : Multiset A)) :
    ∃ f : ↥J ↪ ↥I, ∀ j : J, e j = d (f j) := by
  obtain ⟨f, hf⟩ := embedding_of_bag_le ((mask_bag e J).trans (he.symm.trans
    (mask_bag d I).symm)).le
  refine ⟨J.equivFin.toEmbedding.trans (f.trans I.equivFin.symm.toEmbedding), fun j ↦ ?_⟩
  have hj := hf (J.equivFin j)
  rw [Equiv.symm_apply_apply] at hj
  exact hj

private theorem acyclic_of_injOn {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (f : G →g H) (hf : Set.InjOn f G.support) (hh : H.IsAcyclic) : G.IsAcyclic := by
  have h : (G.induce G.support).IsAcyclic := by
    refine hh.comap (f.comp (SimpleGraph.Embedding.induce G.support).toHom) ?_
    exact fun x y hxy ↦ Subtype.ext (hf x.property y.property hxy)
  intro v c hc
  have hs : ∀ x ∈ c.support, x ∈ G.support := by
    intro x hx
    by_contra hx'
    exact hc.not_nil (SimpleGraph.Walk.nil_of_isIsolated_of_mem_support
      (G.notMem_support_iff_isIsolated.mp hx') hx)
  exact h (c.induce G.support hs) (SimpleGraph.Walk.isCycle_induce.mpr hc)


private theorem active_of_support {F : Formula n m} {I : Finset (Fin m)} {U : Finset (Fin n)}
    {j : Fin m} (hm : Sum.inr j ∈ (restrictedFactorGraph F I U).leviGraph.support) :
    j ∈ I := by
  obtain ⟨v | k, h⟩ := (SimpleGraph.mem_support _).mp hm
  · exact (restrictedFactorGraph_adj.mp h.symm).1
  · simp at h

private theorem tree_of_embedding {F : Formula n m} {G : Formula n l}
    {I : Finset (Fin m)} {J : Finset (Fin l)} {v : Fin n}
    (f : ↥J ↪ ↥I) (hf : ∀ j : J, (G j).vars = (F (f j)).vars)
    (ht : LocallyTreeStructured F I r D v) : LocallyTreeStructured G J r D v := by
  let φ : Fin n ⊕ Fin l → Fin n ⊕ Fin m := Sum.elim Sum.inl
    (fun j ↦ if h : j ∈ J then Sum.inr (f ⟨j, h⟩).val else Sum.inl v)
  have hφ (j : Fin l) (hj : j ∈ J) : φ (.inr j) = .inr (f ⟨j, hj⟩).val := dite_eq_left hj
  have hmap {P : Finset (Fin l)} {Q : Finset (Fin m)} {U V : Finset (Fin n)}
      (hp : P ⊆ J) (hq : ∀ j : J, j.val ∈ P → (f j).val ∈ Q) (hu : U ⊆ V) :
      ∀ {x y}, (restrictedFactorGraph G P U).leviGraph.Adj x y →
        (restrictedFactorGraph F Q V).leviGraph.Adj (φ x) (φ y) := by
    have h {u : Fin n} {j : Fin l}
        (ha : (restrictedFactorGraph G P U).leviGraph.Adj (.inl u) (.inr j)) :
        (restrictedFactorGraph F Q V).leviGraph.Adj (φ (.inl u)) (φ (.inr j)) := by
      obtain ⟨hj, huj, hU⟩ := restrictedFactorGraph_adj.mp ha
      rw [hφ j (hp hj)]
      exact restrictedFactorGraph_adj.mpr ⟨hq ⟨j, hp hj⟩ hj, hf ⟨j, hp hj⟩ ▸ huj, hu hU⟩
    rintro (u | i) (w | j) ha
    · simp at ha
    · exact h ha
    · exact (h ha.symm).symm
    · simp at ha
  let g : (restrictedFactorGraph G J univ).leviGraph →g
      (restrictedFactorGraph F I univ).leviGraph :=
    ⟨φ, hmap (Subset.refl J) (fun j _ ↦ (f j).property) (Subset.refl univ)⟩
  have hv : (factorBall G J r v).1 ⊆ (factorBall F I r v).1 := by
    intro u hu
    obtain ⟨p, hp⟩ := mem_factorBall_variables.mp hu
    exact mem_factorBall_variables.mpr ⟨p.map g, (SimpleGraph.Walk.length_map g p).le.trans hp⟩
  have hi : ∀ j : J, j.val ∈ (factorBall G J r v).2 → (f j).val ∈ (factorBall F I r v).2 := by
    intro j hj
    obtain ⟨p, hp⟩ := mem_factorBall_clauses.mp hj
    have h : ∃ q : (restrictedFactorGraph F I univ).leviGraph.Walk (.inl v) (g (.inr j.val)),
          q.length ≤ 2 * r :=
      ⟨p.map g, (SimpleGraph.Walk.length_map g p).le.trans hp⟩
    rw [show g (.inr j.val) = .inr (f j).val from hφ j.val j.property] at h
    exact mem_factorBall_clauses.mpr h
  refine ⟨acyclic_of_injOn ⟨φ, hmap factorBall_clauses_subset hi hv⟩ ?_ ht.1, ?_⟩
  · rintro (u | i) hu (w | j) hw he
    · change (Sum.inl u : Fin n ⊕ Fin m) = Sum.inl w at he
      exact congrArg Sum.inl (Sum.inl.inj he)
    · change φ (.inl u) = φ (.inr j) at he
      rw [hφ j (factorBall_clauses_subset (active_of_support hw))] at he
      contradiction
    · change φ (.inr i) = φ (.inl w) at he
      rw [hφ i (factorBall_clauses_subset (active_of_support hu))] at he
      contradiction
    · change φ (.inr i) = φ (.inr j) at he
      rw [hφ i (factorBall_clauses_subset (active_of_support hu)),
        hφ j (factorBall_clauses_subset (active_of_support hw))] at he
      exact congrArg Sum.inr (congrArg Subtype.val (f.injective (Subtype.ext (Sum.inr.inj he))))
  · intro u hu
    refine le_trans ?_ (ht.2 u (hv hu))
    let p (j : incidentClauses G J u) : J := ⟨j.val, (mem_filter.mp j.property).1⟩
    have hp (j : incidentClauses G J u) : (f (p j)).val ∈ incidentClauses F I u := by
      refine mem_filter.mpr ⟨(f (p j)).property, ?_⟩
      rw [← hf]
      exact (mem_filter.mp j.property).2
    refine card_le_card_of_injective (f := fun j ↦ ⟨(f (p j)).val, hp j⟩) ?_
    intro i j h
    have hij := congrArg Subtype.val h
    have hEq : f (p i) = f (p j) := Subtype.ext hij
    have he := congrArg Subtype.val (f.injective hEq)
    exact Subtype.ext he

/-- The local tree test is independent of the indexing of the active occurrences. -/
theorem tree_mask_congr {d : FormulaDraw n k m} {e : FormulaDraw n k l}
    {I : Finset (Fin m)} {J : Finset (Fin l)} {i : Fin n}
    (he : (∑ j ∈ I, ({d j} : Multiset (RandomClause n k))) =
      ∑ j ∈ J, ({e j} : Multiset (RandomClause n k)))
    (ht : LocallyTreeStructured (drawFormula d) I r D i) :
    LocallyTreeStructured (drawFormula e) J r D i := by
  obtain ⟨f, hf⟩ := mask_embedding he
  exact tree_of_embedding (F := drawFormula d) f
    (fun j ↦ congrArg (fun c ↦ (drawClause c).vars) (hf j)) ht

end

end Papers.arxiv_2611_05981.Escape
