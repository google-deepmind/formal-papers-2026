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

public import Papers.arxiv_2612_40165.Equality.CutCounts

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Lifting a cut and shrinking one side

A missing boundary found in a piece remains missing in the original
polytope. Orient its hyperplane away from a point strictly in the other
piece. A crossing segment in that piece would meet the old separating
facet internally. Extremality rules this out, so the lifted cut has a
strictly smaller side. No topological embedding theorem is needed.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k j : ℕ} {P : ConvexPolytope n}

namespace CubeFrame.Section

variable {B : CubeFrame n k} {R : CubeFrame n j} {H K : CutPlane n}

theorem lift_missing (h : Section P B H) (hm : B.Missing P) (hk : 1 ≤ k)
    (hj : j + 1 = h.piece.dim) (hr : R.Missing h.piece) : R.Missing P := by
  have he : j = k := by
    rw [h.full_dim hm, ← h.codim] at hj
    omega
  refine ⟨⟨fun s => h.vertices_subset (hr.1.vertices s),
    fun i b => h.transfer_lt hm (hr.1.face i b) ?_, hr.1.dim⟩, ?_⟩
  · rw [hr.1.dim]
    omega
  · intro ht
    exact hr.2 ⟨face_in_smaller ht.1 h.subset hr.1.body_subset, ht.2⟩

theorem restrict_cut (h : Section P B H) (hr : R.Missing h.piece)
    (hj : j + 1 = h.piece.dim) (g : Section P R K) : Section h.piece R K :=
  ⟨hr.1, g.dim, hj, fun x hx => g.eq x (h.subset hx)⟩

theorem nested_vertices (h : Section P B H) (hr : R.Missing h.piece) (g : Section P R K)
    {y : E n} (hy : y ∈ h.flip.piece.toSet) (hn : y ∉ B.body) (hyr : K.c < K.f y) :
    g.piece.vertices ⊆ h.piece.vertices := by
  intro x hx
  obtain ⟨hxP, hxl⟩ := (g.mem_vertices _).mp hx
  have hxset : x ∈ P.toSet := subset_convexHull ℝ _ hxP
  apply (h.mem_vertices _).mpr
  refine ⟨hxP, ?_⟩
  rcases h.pieces_cover hxset with hxL | hxR
  · exact h.half hxL
  rcases hxl.eq_or_lt with he | hxl
  · exact h.half (hr.1.body_subset ((g.eq x hxset).mpr he))
  obtain ⟨z, hz, he⟩ := CutPlane.crossing hxl hyr
  have hzR := (convex_convexHull ℝ (h.flip.piece.vertices : Set (E n))).openSegment_subset
    hxR hy hz
  have hzL := hr.1.body_subset ((g.eq z (h.flip.subset hzR)).mpr he)
  have hzB : z ∈ B.body := h.inter_eq ▸ (show z ∈ h.piece.toSet ∩ h.flip.piece.toSet from
    ⟨hzL, hzR⟩)
  exact (hn (h.flip.exposed.1.isExtreme.right_mem_of_mem_openSegment hxR hy hzB hz)).elim

theorem nested_smaller (h : Section P B H) (hr : R.Missing h.piece)
    (hj : j + 1 = h.piece.dim) (g : Section P R K)
    {y : E n} (hy : y ∈ h.flip.piece.toSet) (hn : y ∉ B.body) (hyr : K.c < K.f y) :
    g.piece.vertices.card < h.piece.vertices.card := by
  obtain ⟨x, hx, ht⟩ := (h.restrict_cut hr hj g).not_supporting hr
  exact Finset.card_lt_card ⟨h.nested_vertices hr g hy hn hyr,
    fun he => ht.not_ge ((g.mem_vertices _).mp (he hx)).2⟩

theorem shrink (h : Section P B H) (hm : B.Missing P) (hd : 4 ≤ P.dim)
    (hj : j + 1 = h.piece.dim) (hr : R.Missing h.piece) :
    R.Missing P ∧ ∃ (K : CutPlane n) (g : Section P R K),
      g.piece.vertices.card < h.piece.vertices.card := by
  have hk := h.codim
  have hr' := h.lift_missing hm (by omega) hj hr
  refine ⟨hr', ?_⟩
  have he := hj.trans (h.full_dim hm)
  obtain ⟨K, g⟩ := hr'.1.flat_section (by omega) he
  obtain ⟨y, hy, ht⟩ := h.flip.strict_vertex hm
  have hyR : y ∈ h.flip.piece.toSet := subset_convexHull ℝ _ hy
  have hn : y ∉ B.body := fun hyB => ht.ne (h.flip.on_body hyB)
  have hyK : K.f y ≠ K.c := by
    intro hyk
    have hyL := hr.1.body_subset ((g.eq y (h.flip.subset hyR)).mpr hyk)
    apply hn
    rw [← h.inter_eq]
    exact ⟨hyL, hyR⟩
  rcases lt_or_gt_of_ne hyK with hyl | hyr
  · exact ⟨K.flip, g.flip, h.nested_smaller hr hj g.flip hyR hn (neg_lt_neg hyl)⟩
  · exact ⟨K, g, h.nested_smaller hr hj g hyR hn hyr⟩

end CubeFrame.Section

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
