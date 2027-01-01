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

public import Papers.arxiv_2612_40165.Equality.SharpSystem
public import Papers.arxiv_2612_40165.Geometry.SimplicialFaceCounts
public import Papers.arxiv_2612_40165.Geometry.SimplicialVertexFigure

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Sharp vertex figures

Sharpness gives the exact number of squares and the dimension of the
first projection. Every four-cycle at the centre is a square. We also
retain sparsity of the vertex figure on each subset of directions.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope Cubical.Bipartite Cubical.Four Cubical.Sparsity

variable {n : ℕ} {P : ConvexPolytope n}

theorem dim_add_one_le_vertices (P : ConvexPolytope n) : P.dim + 1 ≤ P.vertices.card := by
  have hp := Finset.card_pos.mpr P.vertices_nonempty
  have hc : Fintype.card (VertexType P) = (P.vertices.card - 1) + 1 := by
    rw [Fintype.card_coe]
    omega
  have h := finrank_vectorSpan_range_le ℝ (fun v : VertexType P => v.val) hc
  have hr : Set.range (fun v : VertexType P => v.val) = (P.vertices : Set (E n)) :=
    Subtype.range_coe
  rw [hr, ← dim_eq_vertices_span] at h
  omega

theorem dim_le_degree (P : ConvexPolytope n) (hd : 1 ≤ P.dim) (v : VertexType P) :
    P.dim ≤ (polytopeGraph P).degree v := by
  obtain ⟨D⟩ := esiste_datiFetta P v.property hd
  rw [← D.vertices_card_eq_degree, ← D.politopo_dim_add_one hd]
  exact dim_add_one_le_vertices _

theorem IsSimplicial.edges_ge (hs : IsSimplicial P) (hd : 3 ≤ P.dim) :
    P.dim * P.vertices.card ≤ faceNumber P 1 + (P.dim + 1).choose 2 := by
  simpa only [Nat.choose_one_right, one_mul] using hs.face_lower_bound P hd 1 (by omega)

theorem IsCubical.squares_ge (hc : IsCubical P) (hd : 4 ≤ P.dim) (v : VertexType P) :
    (P.dim - 1) * (polytopeGraph P).degree v ≤
      incidentFaceNumber P v 2 + P.dim.choose 2 := by
  obtain ⟨D⟩ := esiste_datiFetta P v.property (by omega : 1 ≤ P.dim)
  have he := D.politopo_dim_add_one (by omega)
  have hl := (D.isSimplicial_of_cubical hc (by omega)).edges_ge (by omega)
  rw [D.vertices_card_eq_degree, D.faceNumber_eq_incidentFaceNumber, he,
    show D.politopo.dim = P.dim - 1 by omega] at hl
  exact hl

/-- All four sharp consequences at a single white vertex. -/
theorem IsCubical.first_neighborhood (hc : IsCubical P) (hd : 4 ≤ P.dim)
    {c : (polytopeGraph P).Coloring Bool} {p : White c → Fin P.dim → ℝ}
    (hs : SharpSystem (cubicalFacetCover P hc (by omega) c) P.dim p) (w : White c) :
    let G := polytopeGraph P
    (P.dim - 1) * G.degree w.val = incidentFaceNumber P w.val 2 + P.dim.choose 2 ∧
    dimOn c p (G.neighborFinset w.val) = 1 + P.dim.choose 2 ∧
    (1 + P.dim.choose 2) + ∑ z, (common G w.val z - 1) = P.dim * G.degree w.val ∧
    ∀ z ≠ w.val, common G w.val z ≤ 2 ∧ (2 ≤ common G w.val z ↔
      ∃ F : IncidentFaceType P w.val 2, (hc.squareCorners (by omega) w.val F).opposite = z) := by
  let G := polytopeGraph P
  have hd3 : 3 ≤ P.dim := by omega
  have hdeg := dim_le_degree P (by omega) w.val
  let opp (F : IncidentFaceType P w.val 2) := (hc.squareCorners hd3 w.val F).opposite
  have hinj : Function.Injective opp :=
    fun _ _ h => squareOpposite_injective hc hd3 c w (Subtype.ext h)
  have hopp (F : IncidentFaceType P w.val 2) : 2 ≤ common G w.val (opp F) := by
    let s := hc.squareCorners hd3 w.val F
    apply Finset.one_lt_card.mpr
    exact ⟨s.left.val, Finset.mem_filter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr s.left.property, s.left_adj.symm⟩,
      s.right.val, Finset.mem_filter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr s.right.property, s.right_adj.symm⟩,
      fun h => s.left_ne_right (Subtype.ext h)⟩
  have hlo := hc.neighborhood_lower hd3 hs w
  have hproj := projection_inequality c p hs.surjective (G.neighborFinset w.val)
    (fun _ ha => color_black_of_adj_white c w ((G.mem_neighborFinset _ _).mp ha))
  rw [G.card_neighborFinset_eq_degree] at hproj
  obtain ⟨he, hD, hsum, hpair⟩ := Cubical.Counting.square_count
    (by omega : 1 ≤ P.dim) (by omega : 1 ≤ (polytopeGraph P).degree w.val)
    w.val (common G w.val) (common_self G w.val) opp hinj
    (fun F => (hc.squareCorners hd3 w.val F).opposite_ne) hopp
    (hc.squares_ge hd w.val) hlo hproj
  rw [hD] at hsum
  exact ⟨he, hD, hsum, hpair⟩

theorem SharpEdge.pair_bound (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    PairBound (polytopeGraph P) := by
  intro w z hwz
  obtain ⟨c, hw⟩ := hc.white_at (by omega) w
  obtain ⟨p, hs⟩ := (h.colour hc hd c).system hc hd
  exact ((hc.first_neighborhood hd hs ⟨w, hw⟩).2.2.2 z hwz.symm).1

theorem SharpEdge.internal_counts (h : SharpEdge P) (hc : IsCubical P) (hd : P.dim = 4) :
    Sharp (polytopeGraph P) := by
  intro w
  obtain ⟨c, hw⟩ := hc.white_at (by omega) w
  obtain ⟨p, hs⟩ := (h.colour hc (by omega) c).system hc (by omega)
  have he := (hc.first_neighborhood (by omega) hs ⟨w, hw⟩).2.2.1
  rw [hd, Nat.add_comm] at he
  exact he

theorem SharpEdge.squares_eq (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (w : VertexType P) :
    (P.dim - 1) * (polytopeGraph P).degree w = incidentFaceNumber P w 2 + P.dim.choose 2 := by
  obtain ⟨c, hw⟩ := hc.white_at (by omega) w
  obtain ⟨p, hs⟩ := (h.colour hc hd c).system hc hd
  exact (hc.first_neighborhood hd hs ⟨w, hw⟩).1

/-- Each pair of vertices with two common neighbours is the opposite
pair of an actual geometric square. -/
theorem SharpEdge.opposite_face (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim)
    {w z : VertexType P} (hne : w ≠ z) (htwo : 2 ≤ common (polytopeGraph P) w z) :
    ∃ F : IncidentFaceType P w 2, (hc.squareCorners (by omega) w F).opposite = z := by
  obtain ⟨c, hw⟩ := hc.white_at (by omega) w
  obtain ⟨p, hs⟩ := (h.colour hc hd c).system hc hd
  exact ((hc.first_neighborhood hd hs ⟨w, hw⟩).2.2.2 z hne.symm).2.mp htwo

theorem SharpEdge.four_cycle (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim)
    {w z a b : VertexType P} (hne : w ≠ z) (hab : a ≠ b)
    (hwa : (polytopeGraph P).Adj w a) (hza : (polytopeGraph P).Adj z a)
    (hwb : (polytopeGraph P).Adj w b) (hzb : (polytopeGraph P).Adj z b) :
    ∃ F : IncidentFaceType P w 2, faceVertices P F.val.val = {w, a, b, z} := by
  let G := polytopeGraph P
  have ht : 2 ≤ common G w z := Finset.one_lt_card.mpr
    ⟨a, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwa, hza⟩,
      b, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwb, hzb⟩, hab⟩
  obtain ⟨F, he⟩ := h.opposite_face hc hd hne ht
  let S := hc.squareCorners (by omega) w F
  have hzm : z.val ∈ F.val.val := he ▸ S.opposite_mem
  have hm (x : VertexType P) (hwx : G.Adj w x) (hzx : G.Adj z x) :
      x.val ∈ F.val.val := by
    have hu := pair_unique G (h.pair_bound hc hd) hne S.left.property
      (show G.Adj z S.left.val from he ▸ S.left_adj.symm) S.right.property
      (show G.Adj z S.right.val from he ▸ S.right_adj.symm)
      (fun he => S.left_ne_right (Subtype.ext he)) hwx hzx
    exact hu.elim (fun h => h.symm ▸ S.left_mem) (fun h => h.symm ▸ S.right_mem)
  refine ⟨F, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_faceVertices]
    exact ⟨F.property.2, hm a hwa hza, hm b hwb hzb, hzm⟩
  · have hf := F.property.1
    rw [faceVertices_card P F.val.property, hc.face_vertices_card P (by omega)
      F.val.property (by omega), hf]
    simp [hne, hab, hwa.ne, hwb.ne, hza.ne.symm, hzb.ne.symm]

/-- At every white vertex of a saturated one-sided system the induced
Maxwell estimate holds on arbitrary sets of at least `d-1` directions. -/
theorem SharpColour.sparse {c : (polytopeGraph P).Coloring Bool}
    (h : SharpColour P c) (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (w : White c) (D : DatiFetta P w.val.val) :
    Sparse (polytopeGraph D.politopo) D.politopo.dim := by
  obtain ⟨p, hs⟩ := h.system hc hd
  have hN := hc.first_neighborhood hd hs w
  have hD := D.politopo_dim_add_one (by omega)
  rw [show D.politopo.dim = P.dim - 1 by omega]
  apply sparse_of_projection (f := D.neighborEmbedding) (by omega : 2 ≤ P.dim) w
    (fun x => (D.neighborEquiv.symm x).property) _
    (fun z hz => (hN.2.2.2 z hz).1) hs.surjective hs.pins hN.2.1.ge
  intro x y hxy
  have ha : (neighborLinkGraph w.val).Adj (D.neighborEquiv.symm x) (D.neighborEquiv.symm y) :=
    D.neighborGraphIso.symm.map_rel_iff.mpr hxy
  obtain ⟨F, hF⟩ := squareCorners_cover_link_edge hc (by omega) w.val _ _ ha
  let S := hc.squareCorners (by omega) w.val F
  refine ⟨S.opposite, S.opposite_ne, ?_⟩
  have hx : D.neighborEmbedding x = (D.neighborEquiv.symm x).val := rfl
  have hy : D.neighborEmbedding y = (D.neighborEquiv.symm y).val := rfl
  rw [hx, hy]
  rcases hF with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁, ← h₂]
    exact ⟨S.left_adj.symm, S.right_adj.symm⟩
  · rw [← h₁, ← h₂]
    exact ⟨S.right_adj.symm, S.left_adj.symm⟩

theorem SharpEdge.sparse (h : SharpEdge P) (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (w : VertexType P) (D : DatiFetta P w.val) :
    Sparse (polytopeGraph D.politopo) D.politopo.dim := by
  obtain ⟨c, hw⟩ := hc.white_at (by omega) w
  exact (h.colour hc hd c).sparse hc hd ⟨w, hw⟩ D

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
