module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Papers.arxiv_2607_10119.OuterplanarStructure
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Structural decomposition of outerplanar graphs

The pieces are induced subgraphs on a strictly increasing sequence of vertex sets.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- An isolated-vertex, pendant-edge, or cycle attachment between induced subgraphs.
In the cycle case, `OuterplanarCycleEar` confines the neighbors of all new vertices
and the only retained vertices of the cycle are its two adjacent endpoints. -/
inductive OuterplanarExtension (G : SimpleGraph V) (A B : Set V) : Prop
  | isolated (v : B) (hn : (G.induce B).neighborSet v = ∅)
      (hA : A = B \ {v.val})
  | pendant (v w : B) (hn : (G.induce B).neighborSet v = {w})
      (hA : A = B \ {v.val})
  | cycle (e : OuterplanarCycleEar (G.induce B))
      (hA : A = B \ (Subtype.val '' e.interior))

private theorem ear_interior_nonempty (e : OuterplanarCycleEar (G.induce B)) :
    e.interior.Nonempty := by
  let i : Fin (e.lengthOffset + 3) := ⟨1, by omega⟩
  refine ⟨e.embed i, i, ?_, ?_, rfl⟩
  · intro h
    have he := congrArg Fin.val h
    change 1 = 0 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change 1 = e.lengthOffset + 2 at he
    omega

/-- Every attachment adds at least one vertex. -/
theorem OuterplanarExtension.ssubset (h : OuterplanarExtension G A B) : A ⊂ B := by
  have hs (s : Set V) (v : B) (hv : v.val ∈ s) : B \ s ⊂ B := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, ?_⟩
    intro he
    exact (he.symm ▸ v.property : v.val ∈ B \ s).2 hv
  rcases h with ⟨v, -, rfl⟩ | ⟨v, -, -, rfl⟩ | ⟨e, rfl⟩
  · exact hs _ v (Set.mem_singleton _)
  · exact hs _ v (Set.mem_singleton _)
  · obtain ⟨w, hw⟩ := ear_interior_nonempty e
    exact hs _ w ⟨w, hw, rfl⟩

private theorem induce_sup_of_crossing_edges (D : Set V) (hV : B = A ∪ D)
    (hE : ∀ x ∈ B, x ∉ A → ∀ y ∈ B, G.Adj x y → x ∈ D ∧ y ∈ D) :
    (⊤ : G.Subgraph).induce B = (⊤ : G.Subgraph).induce A ⊔ (⊤ : G.Subgraph).induce D := by
  ext x y
  · change x ∈ B ↔ x ∈ A ∪ D
    rw [hV]
  · simp only [Subgraph.sup_adj, Subgraph.induce_adj, Subgraph.top_adj]
    constructor
    · rintro ⟨hx, hy, hadj⟩
      by_cases hxa : x ∈ A
      · by_cases hya : y ∈ A
        · exact Or.inl ⟨hxa, hya, hadj⟩
        · obtain ⟨hyd, hxd⟩ := hE y hy hya x hx hadj.symm
          exact Or.inr ⟨hxd, hyd, hadj⟩
      · obtain ⟨hxd, hyd⟩ := hE x hx hxa y hy hadj
        exact Or.inr ⟨hxd, hyd, hadj⟩
    · rw [hV]
      rintro (⟨hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩)
      · exact ⟨Or.inl hx, Or.inl hy, hadj⟩
      · exact ⟨Or.inr hx, Or.inr hy, hadj⟩

/-- Each extension is the union with an induced piece, meeting the old graph exactly in
no vertices, a single vertex, or the endpoints of an edge, respectively. -/
theorem OuterplanarExtension.exists_piece (h : OuterplanarExtension G A B) :
    ∃ D : Set V, (⊤ : G.Subgraph).induce B =
      (⊤ : G.Subgraph).induce A ⊔ (⊤ : G.Subgraph).induce D ∧
      ((∃ v, D = {v} ∧ A ∩ D = ∅) ∨
        (∃ v w, G.Adj v w ∧ D = {v, w} ∧ A ∩ D = {w}) ∨
        ∃ n u v, G.Adj u v ∧ Nonempty (cycleGraph (n + 3) ≃g G.induce D) ∧ A ∩ D = {u, v}) := by
  classical
  have hsplit (v : B) : B = (B \ {v.val}) ∪ {v.val} := by
    exact (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr v.property)).symm
  rcases h with ⟨v, hn, rfl⟩ | ⟨v, w, hn, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨{v.val}, induce_sup_of_crossing_edges _ (hsplit v) ?_, Or.inl ⟨v.val, rfl, ?_⟩⟩
    · intro x hx hxA y hy hadj
      have hxv : x = v.val := by simpa [Set.mem_sdiff, hx] using hxA
      have hneighbor : (⟨y, hy⟩ : B) ∈ (G.induce B).neighborSet v := by
        change G.Adj v.val y
        rwa [← hxv]
      rw [hn] at hneighbor
      exact False.elim hneighbor
    · exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.1.2 hx.2
  · have hmem : w ∈ (G.induce B).neighborSet v := hn.symm ▸ Set.mem_singleton w
    have hadj : G.Adj v.val w.val := hmem
    have hwv : w.val ≠ v.val := hadj.ne.symm
    have hsplit' : B = (B \ {v.val}) ∪ {v.val, w.val} := by
      ext x
      by_cases hx : x = v.val
      · simp [hx, v.property]
      · by_cases hy : x = w.val
        · simp [hy, w.property]
        · simp [hx, hy]
    refine ⟨{v.val, w.val}, induce_sup_of_crossing_edges _ hsplit' ?_,
      Or.inr (Or.inl ⟨v.val, w.val, hadj, rfl, ?_⟩)⟩
    · intro x hx hxA y hy hxy
      have hxv : x = v.val := by simpa [Set.mem_sdiff, hx] using hxA
      have hneighbor : (⟨y, hy⟩ : B) ∈ (G.induce B).neighborSet v := by
        change G.Adj v.val y
        rwa [← hxv]
      have hymem : (⟨y, hy⟩ : B) ∈ ({w} : Set B) := by rwa [← hn]
      have hyw : y = w.val := congrArg (fun a : B ↦ a.val) (Set.mem_singleton_iff.mp hymem)
      simp [hxv, hyw]
    · ext x
      by_cases hx : x = w.val
      · simp [hx, hwv, w.property]
      · simp [hx, Set.mem_sdiff]
  · let b : cycleGraph (e.lengthOffset + 3) ↪g G := (Embedding.induce B).comp e.embed
    let D := Set.range b
    have hD : D ⊆ B := fun _ ⟨i, hi⟩ ↦ hi ▸ (e.embed i).property
    have hInt : Subtype.val '' e.interior ⊆ D := by
      rintro x ⟨z, ⟨i, -, -, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    have hV : B = (B \ (Subtype.val '' e.interior)) ∪ D := by
      ext x
      constructor
      · intro hx
        by_cases hxi : x ∈ Subtype.val '' e.interior
        · exact Or.inr (hInt hxi)
        · exact Or.inl ⟨hx, hxi⟩
      · exact fun hx ↦ hx.elim And.left (fun hd ↦ hD hd)
    have hE : ∀ x ∈ B, x ∉ (B \ (Subtype.val '' e.interior)) →
        ∀ y ∈ B, G.Adj x y → x ∈ D ∧ y ∈ D := by
      intro x hx hxA y hy hxy
      have hxi : x ∈ Subtype.val '' e.interior := by simpa [Set.mem_sdiff, hx] using hxA
      refine ⟨hInt hxi, ?_⟩
      obtain ⟨z, ⟨i, h0, hl, rfl⟩, rfl⟩ := hxi
      obtain ⟨j, hj⟩ := e.neighbors_mem h0 hl (v := ⟨y, hy⟩) hxy
      exact ⟨j, congrArg Subtype.val hj⟩
    let u := b 0
    let v := b (Fin.last (e.lengthOffset + 2))
    have hadj : G.Adj u v := b.map_rel_iff.mpr (by simp [cycleGraph_adj])
    refine ⟨D, induce_sup_of_crossing_edges D hV hE,
      Or.inr (Or.inr ⟨e.lengthOffset, u, v, hadj, ⟨b.isoInduceRange⟩, ?_⟩)⟩
    ext x
    constructor
    · rintro ⟨hx, ⟨i, rfl⟩⟩
      by_cases h0 : i = 0
      · exact Or.inl (congrArg b h0)
      · by_cases hl : i = Fin.last (e.lengthOffset + 2)
        · exact Or.inr (congrArg b hl)
        · exact False.elim (hx.2 ⟨e.embed i, ⟨i, h0, hl, rfl⟩, rfl⟩)
    · have hend (i : Fin (e.lengthOffset + 3)) (hi : i = 0 ∨ i = Fin.last (e.lengthOffset + 2)) :
          b i ∈ (B \ (Subtype.val '' e.interior)) ∩ D := by
        refine ⟨⟨(e.embed i).property, ?_⟩, ⟨i, rfl⟩⟩
        rintro ⟨z, ⟨j, h0, hl, rfl⟩, hz⟩
        have hj : j = i := b.injective hz
        exact hi.elim (fun hh ↦ h0 (hj.trans hh)) (fun hh ↦ hl (hj.trans hh))
      rintro (rfl | rfl)
      · exact hend _ (Or.inl rfl)
      · exact hend _ (Or.inr rfl)

private theorem induced_outerplanar_decomposition [Finite V] (hG : G.IsOuterplanar) (B : Set V) :
    Relation.ReflTransGen (OuterplanarExtension G) ∅ B := by
  classical
  suffices aux : ∀ k (S : Set V), S.ncard = k →
      Relation.ReflTransGen (OuterplanarExtension G) ∅ S from aux _ B rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hk
    by_cases hS : S = ∅
    · subst S
      exact .refl
    obtain ⟨root, hr⟩ := Set.nonempty_iff_ne_empty.mpr hS
    let r : S := ⟨root, hr⟩
    have addStep {T : Set V} (h : OuterplanarExtension G T S) :
        Relation.ReflTransGen (OuterplanarExtension G) ∅ S := by
      refine (ih T.ncard ?_ T rfl).tail h
      rw [← hk]
      exact Set.ncard_lt_ncard h.ssubset
    by_cases hcard : 2 ≤ S.ncard
    · have hn : 2 ≤ Nat.card S := by rwa [Nat.card_coe_set_eq]
      rcases exists_vertex_or_cycleEar_of_outerplanar (hG.induce S) hn r with
        ⟨v, -, hv⟩ | ⟨e, -⟩
      · rcases hv.eq_empty_or_singleton with he | ⟨w, hw⟩
        · exact addStep (.isolated v he rfl)
        · exact addStep (.pendant v w hw rfl)
      · exact addStep (.cycle e rfl)
    · have hsub : S.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
      have he : (G.induce S).neighborSet r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        have hwr : w = r := Subtype.ext (hsub w.property r.property)
        exact (G.induce S).irrefl (hwr ▸ hw)
      exact addStep (.isolated r he rfl)

/-- The structural decomposition corollary of Section 2.1, as a finite chain of
induced subgraphs with one certified attachment at each step. -/
theorem outerplanar_structural_decomposition [Finite V] (hG : G.IsOuterplanar) :
    Relation.ReflTransGen (OuterplanarExtension G) ∅ Set.univ :=
  induced_outerplanar_decomposition hG Set.univ

/-- A finite sequence of vertex sets realizing the outerplanar decomposition. -/
theorem outerplanar_structural_decomposition_sequence [Finite V] (hG : G.IsOuterplanar) :
    ∃ (m : ℕ) (S : ℕ → Set V), S 0 = ∅ ∧ S m = Set.univ ∧
      ∀ i < m, S i ⊂ S (i + 1) ∧ OuterplanarExtension G (S i) (S (i + 1)) := by
  have h := outerplanar_structural_decomposition hG
  generalize Set.univ = S at h ⊢
  induction h with
  | refl => exact ⟨0, fun _ ↦ ∅, rfl, rfl, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  | @tail T U _ hTU ih =>
    obtain ⟨m, P, h0, hm, hP⟩ := ih
    refine ⟨m + 1, fun i ↦ if i ≤ m then P i else U, ?_, ?_, ?_⟩
    · simpa only [Nat.zero_le, ite_true] using h0
    · simp
    · intro i hi
      by_cases hlt : i < m
      · simpa only [hlt.le, Nat.succ_le_iff.mpr hlt, ite_true] using hP i hlt
      · have he : i = m := by omega
        subst i
        simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, hm]
        exact ⟨hTU.ssubset, hTU⟩

/-- Corollary 2.4. Successive subgraphs are unions with an induced vertex, edge, or cycle
piece. The intersection subgraph is empty, a singleton, or a single edge, respectively. -/
theorem outerplanar_structural_decomposition_subgraphs [Finite V] (hG : G.IsOuterplanar) :
    ∃ (m : ℕ) (F : ℕ → G.Subgraph), F 0 = ⊥ ∧ F m = ⊤ ∧
      ∀ i < m, F i < F (i + 1) ∧ ∃ D : Set V,
        F (i + 1) = F i ⊔ (⊤ : G.Subgraph).induce D ∧
        ((∃ v, D = {v} ∧ F i ⊓ (⊤ : G.Subgraph).induce D = ⊥) ∨
          (∃ v w, G.Adj v w ∧ D = {v, w} ∧
            F i ⊓ (⊤ : G.Subgraph).induce D = G.singletonSubgraph w) ∨
          ∃ n u v, ∃ huv : G.Adj u v, Nonempty (cycleGraph (n + 3) ≃g G.induce D) ∧
            F i ⊓ (⊤ : G.Subgraph).induce D = G.subgraphOfAdj huv) := by
  obtain ⟨m, S, h0, hm, hS⟩ := outerplanar_structural_decomposition_sequence hG
  let F (i : ℕ) : G.Subgraph := (⊤ : G.Subgraph).induce (S i)
  refine ⟨m, F, by simp [F, h0], ?_, ?_⟩
  · change (⊤ : G.Subgraph).induce (S m) = ⊤
    have hverts : (⊤ : G.Subgraph).verts = Set.univ := rfl
    rw [hm, ← hverts, Subgraph.induce_self_verts]
  intro i hi
  obtain ⟨hstrict, hstep⟩ := hS i hi
  have hsub : F i < F (i + 1) := by
    refine lt_of_le_of_ne (Subgraph.induce_mono_right hstrict.le) ?_
    intro heq
    exact hstrict.ne (by simpa [F] using congrArg SimpleGraph.Subgraph.verts heq)
  obtain ⟨D, hjoin, hshape⟩ := hstep.exists_piece
  refine ⟨hsub, D, hjoin, ?_⟩
  have hmeet : F i ⊓ (⊤ : G.Subgraph).induce D =
      (⊤ : G.Subgraph).induce (S i ∩ D) :=
    (Subgraph.induce_inter ..).symm
  rcases hshape with ⟨v, hv, hA⟩ | ⟨v, w, hvw, hD, hA⟩ | ⟨n, u, v, huv, hcycle, hA⟩
  · exact Or.inl ⟨v, hv, by rw [hmeet, hA, Subgraph.induce_empty]⟩
  · exact Or.inr (Or.inl ⟨v, w, hvw, hD, by
      rw [hmeet, hA, Subgraph.singletonSubgraph_eq_induce]⟩)
  · exact Or.inr (Or.inr ⟨n, u, v, huv, hcycle, by
      rw [hmeet, hA, Subgraph.subgraphOfAdj_eq_induce]⟩)

end

end Papers.arxiv_2607_10119
