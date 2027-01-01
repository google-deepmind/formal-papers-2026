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

public import Papers.arxiv_2612_40165.Equality.SimplicialLinks

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# A cubical face specified by the edges at one vertex

A set of directions consists of actual adjacent vertices. Its clique
condition is adjacency in the geometric vertex figure, so it records
which pairs belong to a common square.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

/-- A clique of directions in the link of `v`, in the original labels. -/
structure CornerClique (v : VertexType P) (s : Finset (VertexType P)) : Prop where
  /-- The proposed directions are all edges at the base vertex. -/
  adj : ∀ x ∈ s, (polytopeGraph P).Adj v x
  /-- Any two distinct directions bound a common square there. -/
  square : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    ∃ F : Set (E n), P.IsFace F ∧ faceDim F = 2 ∧ v.val ∈ F ∧ x.val ∈ F ∧ y.val ∈ F

/-- The face at `v` whose edges at `v` are exactly the directions `s`. -/
structure AtCorner (v : VertexType P) (s : Finset (VertexType P)) (F : Set (E n)) : Prop where
  /-- The filling is an exposed face. -/
  face : P.IsFace F
  /-- The filling contains the base vertex. -/
  mem : v.val ∈ F
  /-- The dimension equals the number of specified directions. -/
  dim : faceDim F = s.card
  /-- The edges of the filling at the base vertex are exactly the specified directions. -/
  directions : ∀ x : VertexType P, x ∈ s ↔ (polytopeGraph P).Adj v x ∧ x.val ∈ F

/-- All cliques on fewer than `k` directions span their corresponding faces. -/
def AllCorners (P : ConvexPolytope n) (k : ℕ) : Prop :=
  ∀ (v : VertexType P) (s : Finset (VertexType P)), CornerClique v s → s.card < k →
    ∃ F, AtCorner v s F

variable {v : VertexType P} {s t : Finset (VertexType P)} {F K : Set (E n)}

theorem CornerClique.mono (h : CornerClique v s) (ht : t ⊆ s) : CornerClique v t :=
  ⟨fun x hx => h.adj x (ht hx), fun x hx y hy => h.square x (ht hx) y (ht hy)⟩

theorem CornerClique.in_figure (h : CornerClique v s) (D : DatiFetta P v.val) :
    (polytopeGraph D.politopo).IsClique (D.directions s : Set (VertexType D.politopo)) := by
  intro x hx y hy hxy
  apply D.neighborGraphIso.symm.map_rel_iff.mp
  have hx' := (D.mem_directions _ _).mp hx
  have hy' := (D.mem_directions _ _).mp hy
  exact ⟨D.neighborEquiv.symm.injective.ne hxy,
    h.square _ hx' _ hy' (D.neighborEmbedding.injective.ne hxy)⟩

theorem AtCorner.empty (v : VertexType P) : AtCorner v ∅ {v.val} := by
  refine ⟨vertex_isFace P v.property, rfl, faceDim_singleton _, ?_⟩
  intro x
  simp only [Finset.notMem_empty, Set.mem_singleton_iff]
  exact ⟨False.elim, fun h => h.1.ne (Subtype.ext h.2.symm)⟩

theorem AtCorner.from_figure (D : DatiFetta P v.val)
    (hadj : ∀ a ∈ s, (polytopeGraph P).Adj v a)
    (hF : D.politopo.IsFace (vertexHull D.politopo (D.directions s)))
    (hd : faceDim (vertexHull D.politopo (D.directions s)) + 1 = (D.directions s).card) :
    ∃ F, AtCorner v s F := by
  obtain ⟨F, hF, hvF, hdF, heF⟩ := D.faccia_dalla_fetta hF
  have hdim := D.fetta_faceDim hF hvF hdF
  rw [heF, hd, ← Finset.card_map D.neighborEmbedding, D.map_directions s hadj] at hdim
  refine ⟨F, hF, hvF, hdim.symm, ?_⟩
  have he (a : NeighborOf v) : a.val.val ∈ F ↔ a.val ∈ s := by
    rw [← D.neighborEquiv_mem_slice_iff hF hvF a, heF,
      ← mem_faceVertices _ _ _, faceVertices_vertexHull, D.mem_directions,
      D.neighborEmbedding_equiv]
  exact fun a => ⟨fun ha => ⟨hadj a ha, (he ⟨a, hadj a ha⟩).mpr ha⟩,
    fun h => (he ⟨a, h.1⟩).mp h.2⟩

theorem SharpEdge.small_corners (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    AllCorners P (P.dim - 1) := by
  intro v s hs hk
  by_cases he : s = ∅
  · subst s
    exact ⟨_, AtCorner.empty v⟩
  obtain ⟨D⟩ := esiste_datiFetta P v.property (by omega : 1 ≤ P.dim)
  have heD := D.politopo_dim_add_one (by omega)
  have hsi := D.isSimplicial_of_cubical hc (by omega)
  have heq : (D.directions s).card = s.card := by
    rw [← Finset.card_map D.neighborEmbedding, D.map_directions s hs.adj]
  obtain ⟨f, hf⟩ := hsi.sparse_clique (by omega) (h.sparse hc hd v D)
    (D.directions s) (hs.in_figure D) (by omega)
  have hne : (D.directions s).Nonempty :=
    Finset.card_pos.mp (heq.symm ▸ Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he))
  have hface := (mem_boundaryFacets D.politopo _).mpr ⟨f, rfl⟩
  exact AtCorner.from_figure D hs.adj
    (boundary_subsimplex_isFace D.politopo hsi hface hf hne)
    (boundary_subsimplex_dimension D.politopo hsi hface hf hne)

private theorem count_intrinsic {X : Type*} {a : Fintype X} {k : ℕ}
    (h : @Fintype.card X a = k) : Nat.card X = k :=
  (@Nat.card_eq_fintype_card X a).trans h

theorem AtCorner.subset_of_edges (h : AtCorner v s F) (hc : IsCubical P)
    (hd : 2 ≤ P.dim) (hs : s.card < P.dim) (hK : P.IsFace K)
    (hvK : v.val ∈ K) (hsub : ∀ a ∈ s, a.val ∈ K) : F ⊆ K := by
  by_contra hn
  let I := F ∩ K
  have hI : P.IsFace I := isFace_inter P h.face hK ⟨v.val, h.mem, hvK⟩
  have hlt : faceDim I < faceDim F :=
    faceDim_lt_of_ssubset P hI h.face ⟨Set.inter_subset_left, fun e => hn
      (e.trans Set.inter_subset_right)⟩
  rw [h.dim] at hlt
  let f (a : s) : {a : VertexType P // a.val ∈ I ∧ (polytopeGraph P).Adj v a} :=
    let ha := (h.directions a.val).mp a.property
    ⟨a.val, ⟨ha.2, hsub a.val a.property⟩, ha.1⟩
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (congrArg (fun x => x.val) he)
  have he := Nat.card_le_card_of_injective f hi
  have he' := count_intrinsic (hc.face_neighbor_card P hd hI (by omega) v ⟨h.mem, hvK⟩)
  rw [he', Nat.card_eq_fintype_card, Fintype.card_coe] at he
  omega

theorem AtCorner.mono (h : AtCorner v s F) (g : AtCorner v t K) (hc : IsCubical P)
    (hd : 2 ≤ P.dim) (hs : s.card < P.dim) (hst : s ⊆ t) : F ⊆ K :=
  h.subset_of_edges hc hd hs g.face g.mem (fun a ha => ((g.directions a).mp (hst ha)).2)

theorem AtCorner.unique (h : AtCorner v s F) (g : AtCorner v s K) (hc : IsCubical P)
    (hd : 2 ≤ P.dim) (hs : s.card < P.dim) : F = K :=
  Set.Subset.antisymm (h.mono g hc hd hs (Finset.Subset.refl _))
    (g.mono h hc hd hs (Finset.Subset.refl _))

/-- The vertex figure at a vertex of degree `d` is a simplex. -/
theorem DatiFetta.simplex_of_degree (D : DatiFetta P v.val)
    (hd : 1 ≤ P.dim) (h : (polytopeGraph P).degree v = P.dim) :
    AffineIndependent ℝ (fun x : VertexType D.politopo => x.val) := by
  rw [vertices_affineIndependent_iff, D.vertices_card_eq_degree, h, D.politopo_dim_add_one hd]

theorem corner_clique_of_degree (v : VertexType P)
    (hd : 1 ≤ P.dim) (h : (polytopeGraph P).degree v = P.dim) :
    CornerClique v ((polytopeGraph P).neighborFinset v) := by
  obtain ⟨D⟩ := esiste_datiFetta P v.property hd
  refine ⟨fun _ ha => ((polytopeGraph P).mem_neighborFinset _ _).mp ha, ?_⟩
  intro x hx y hy hxy
  let a : NeighborOf v := ⟨x, ((polytopeGraph P).mem_neighborFinset _ _).mp hx⟩
  let b : NeighborOf v := ⟨y, ((polytopeGraph P).mem_neighborFinset _ _).mp hy⟩
  have hab : a ≠ b := fun he => hxy (congrArg Subtype.val he)
  have he := simplex_graph_adj _ (D.simplex_of_degree hd h) _ _
    (D.neighborEquiv.injective.ne hab)
  exact ((D.neighborEquiv_adj_iff a b).mp he).2

theorem all_corners_of_simple (hd : 1 ≤ P.dim)
    (h : ∀ v, (polytopeGraph P).degree v = P.dim) : AllCorners P P.dim := by
  intro v s hs _
  by_cases he : s = ∅
  · subst s
    exact ⟨_, AtCorner.empty v⟩
  obtain ⟨D⟩ := esiste_datiFetta P v.property hd
  have hi := D.simplex_of_degree hd (h v)
  let t := D.directions s
  have heq : t.card = s.card := by
    rw [← Finset.card_map D.neighborEmbedding, D.map_directions s hs.adj]
  have hne : t.Nonempty :=
    Finset.card_pos.mp (heq.symm ▸ Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he))
  let a := fun x : VertexType D.politopo => x.val
  have hsub : t.image a ⊆ D.politopo.vertices := Finset.image_subset_iff.mpr (fun x _ => x.property)
  refine AtCorner.from_figure D hs.adj
    (simplex_subset_isFace D.politopo hi (t.image a) hsub (hne.image a)) ?_
  exact (simplex_subset_dimension D.politopo hi (t.image a) hsub (hne.image a)).trans
    (Finset.card_image_of_injective t Subtype.val_injective)

theorem SharpEdge.exists_simple (h : SharpEdge P) (hd : 1 ≤ P.dim) :
    ∃ v, (polytopeGraph P).degree v = P.dim := by
  by_contra! hn
  have hge (v : VertexType P) (_ : v ∈ Finset.univ) :
      P.dim + 1 ≤ (polytopeGraph P).degree v :=
    (dim_le_degree P hd v).lt_of_ne (Ne.symm (hn v))
  have hs := Finset.sum_le_sum hge
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe,
    Nat.mul_comm, sum_degrees_eq_two_faceNumber P hd] at hs
  unfold SharpEdge at h
  have hp := Nat.two_pow_pos P.dim
  omega

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
