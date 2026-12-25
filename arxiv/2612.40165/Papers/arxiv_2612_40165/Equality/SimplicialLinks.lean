/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.Equality.FirstNeighborhood

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Sparsity through simplicial vertex figures

For a sparse simplicial polytope of dimension at least four the
neighbour graph at any vertex contains the graph of its vertex figure.
The lower bound for that figure saturates the induced upper bound on
the neighbours together with the vertex, so the two graphs agree. By
descending through vertex figures we see that every clique on fewer
than `dim` vertices lies in a facet.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Sparsity

variable {n : ℕ} {P : ConvexPolytope n}

theorem IsSimplicial.directed_lower (hs : IsSimplicial P) (hd : 3 ≤ P.dim) :
    2 * P.dim * Fintype.card (VertexType P) ≤
      directed (polytopeGraph P) Finset.univ + (P.dim + 1) * P.dim := by
  have he := hs.edges_ge hd
  have hc := Nat.add_one_mul_choose_eq P.dim 1
  rw [Nat.choose_one_right] at hc
  change _ = (P.dim + 1).choose 2 * 2 at hc
  rw [directed_univ, sum_degrees_eq_two_faceNumber P (by omega), Fintype.card_coe,
    hc, Nat.mul_assoc]
  omega

namespace DatiFetta

variable {v : VertexType P} (D : DatiFetta P v.val)

theorem adj_neighbor (x : VertexType D.politopo) :
    (polytopeGraph P).Adj v (D.neighborEmbedding x) :=
  (D.neighborEquiv.symm x).property

theorem neighborEmbedding_equiv (x : NeighborOf v) :
    D.neighborEmbedding (D.neighborEquiv x) = x.val := by
  change (D.neighborEquiv.symm (D.neighborEquiv x)).val = _
  rw [Equiv.symm_apply_apply]

theorem maps_edge (hs : IsSimplicial P) (hd : 3 ≤ P.dim)
    (x y : VertexType D.politopo) (hxy : (polytopeGraph D.politopo).Adj x y) :
    (polytopeGraph P).Adj (D.neighborEmbedding x) (D.neighborEmbedding y) := by
  have ha : (neighborLinkGraph v).Adj (D.neighborEquiv.symm x) (D.neighborEquiv.symm y) :=
    D.neighborGraphIso.symm.map_rel_iff.mpr hxy
  obtain ⟨_, F, hF, hdF, _, hx, hy⟩ := ha
  obtain ⟨K, hK, hdK, hFK⟩ := face_contained_in_facet P hF (by omega)
  exact simplex_face_adj hK (hs K hK hdK) _ _ (hFK hx) (hFK hy)
    (D.neighborEmbedding.injective.ne hxy.ne)

theorem sparse_figure (hs : IsSimplicial P) (hd : 3 ≤ P.dim)
    (hsp : Sparse (polytopeGraph P) P.dim) :
    Sparse (polytopeGraph D.politopo) D.politopo.dim := by
  have ht := D.politopo_dim_add_one (by omega)
  rw [← ht] at hsp
  exact hsp.link D.adj_neighbor (D.maps_edge hs hd)

theorem reflects_edge (hs : IsSimplicial P) (hd : 4 ≤ P.dim)
    (hsp : Sparse (polytopeGraph P) P.dim)
    (x y : VertexType D.politopo)
    (hxy : (polytopeGraph P).Adj (D.neighborEmbedding x) (D.neighborEmbedding y)) :
    (polytopeGraph D.politopo).Adj x y := by
  have ht := D.politopo_dim_add_one (by omega)
  rw [← ht] at hsp
  exact hsp.reflects D.adj_neighbor (D.maps_edge hs (by omega))
    (by rw [Fintype.card_coe]; have := dim_add_one_le_vertices D.politopo; omega)
    ((D.isSimplicial_of_simplicial hs (by omega)).directed_lower (by omega)) x y hxy

/-- Select the vertices of the slicing polytope labelled by `s`. -/
def directions (s : Finset (VertexType P)) : Finset (VertexType D.politopo) :=
  Finset.univ.filter fun x => D.neighborEmbedding x ∈ s

@[simp] theorem mem_directions (s : Finset (VertexType P)) (x : VertexType D.politopo) :
    x ∈ D.directions s ↔ D.neighborEmbedding x ∈ s := by simp [directions]

theorem map_directions (s : Finset (VertexType P))
    (h : ∀ a ∈ s, (polytopeGraph P).Adj v a) :
    (D.directions s).map D.neighborEmbedding = s := by
  ext a
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (D.mem_directions _ _).mp hx
  · intro ha
    let x : NeighborOf v := ⟨a, h a ha⟩
    refine ⟨D.neighborEquiv x, ?_, D.neighborEmbedding_equiv x⟩
    rw [D.mem_directions, D.neighborEmbedding_equiv]
    exact ha

end DatiFetta

theorem clique_le_two_in_facet (hd : 2 ≤ P.dim) (s : Finset (VertexType P))
    (h : (polytopeGraph P).IsClique (s : Set (VertexType P))) (hk : s.card ≤ 2) :
    ∃ f : FacetType P, s ⊆ faceVertices P f.val.val := by
  rcases Nat.eq_zero_or_pos s.card with he | hp
  · obtain ⟨x, hx⟩ := P.vertices_nonempty
    obtain ⟨f, _⟩ := vertex_in_facet P (by omega) ⟨x, hx⟩
    exact ⟨f, (Finset.card_eq_zero.mp he) ▸ Finset.empty_subset _⟩
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with he | he
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp he
    obtain ⟨f, hx⟩ := vertex_in_facet P (by omega) x
    exact ⟨f, Finset.singleton_subset_iff.mpr ((mem_faceVertices _ _ _).mpr hx)⟩
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he
    have hu : (polytopeGraph P).Adj x y :=
      h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxy
    obtain ⟨F, hF, hdF, hx, hy⟩ := hu.2
    obtain ⟨K, hK, hdK, hFK⟩ := face_contained_in_facet P hF (by omega)
    refine ⟨⟨⟨K, hK⟩, hdK⟩, ?_⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_faceVertices]
    exact ⟨hFK hx, hFK hy⟩

/-- All small cliques span faces. The recursion stops before the
two-dimensional vertex figures where the lower-bound input changes. -/
theorem IsSimplicial.sparse_clique {P : ConvexPolytope n} (hs : IsSimplicial P) (hd : 3 ≤ P.dim)
    (hsp : Sparse (polytopeGraph P) P.dim) (s : Finset (VertexType P))
    (h : (polytopeGraph P).IsClique (s : Set (VertexType P))) (hk : s.card < P.dim) :
    ∃ f : FacetType P, s ⊆ faceVertices P f.val.val := by
  by_cases hsmall : s.card ≤ 2
  · exact clique_le_two_in_facet (by omega) s h hsmall
  have hd4 : 4 ≤ P.dim := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨D⟩ := esiste_datiFetta P v.property (by omega : 1 ≤ P.dim)
  have he := D.politopo_dim_add_one (by omega)
  let t := D.directions (s.erase v)
  have hmap : t.map D.neighborEmbedding = s.erase v := D.map_directions _
    (fun a ha => h hv (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1.symm)
  have hcard : t.card + 1 = s.card := by
    rw [← Finset.card_map D.neighborEmbedding, hmap, Finset.card_erase_add_one hv]
  have hcl : (polytopeGraph D.politopo).IsClique (t : Set (VertexType D.politopo)) := by
    intro x hx y hy hxy
    apply D.reflects_edge hs hd4 hsp
    exact h (Finset.mem_erase.mp ((D.mem_directions _ _).mp hx)).2
      (Finset.mem_erase.mp ((D.mem_directions _ _).mp hy)).2
      (D.neighborEmbedding.injective.ne hxy)
  obtain ⟨g, hg⟩ := IsSimplicial.sparse_clique
    (D.isSimplicial_of_simplicial hs (by omega)) (by omega)
    (D.sparse_figure hs hd hsp) t hcl (by omega)
  obtain ⟨F, hF, hvF, hdF, heF⟩ := D.faccia_dalla_fetta g.val.property
  have hh := D.fetta_faceDim hF hvF hdF
  rw [heF] at hh
  have hdg := g.property
  refine ⟨⟨⟨F, hF⟩, by change faceDim F + 1 = P.dim; omega⟩, ?_⟩
  intro a ha
  apply (mem_faceVertices P F a).mpr
  by_cases hav : a = v
  · exact hav.symm ▸ hvF
  have haa := Finset.mem_erase.mpr ⟨hav, ha⟩
  rw [← hmap] at haa
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp haa
  apply (D.neighborEquiv_mem_slice_iff hF hvF (D.neighborEquiv.symm x)).mp
  rw [Equiv.apply_symm_apply, heF]
  exact (mem_faceVertices _ _ _).mp (hg hx)
termination_by P.dim
decreasing_by omega

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
