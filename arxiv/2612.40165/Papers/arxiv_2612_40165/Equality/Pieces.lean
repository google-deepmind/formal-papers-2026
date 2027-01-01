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

public import Papers.arxiv_2612_40165.Equality.NoCrossing

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The two genuine polytopes after a cut

Take just the original vertices on one closed side. There are no new
vertices. A point on that side outside their hull would admit a strict
separator. Its upper level set would contain an original vertex on the
other side, hence also a point of the section, a contradiction.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n} {x : E n}

namespace CubeFrame.Section

variable {B : CubeFrame n k} {H : CutPlane n}

/-- The hull of the original vertices on the negative side, including the section. -/
def piece (h : Section P B H) : ConvexPolytope n :=
  ofVertexSubset P (P.vertices.filter fun y => H.f y ≤ H.c) (Finset.filter_subset _ _)
    ⟨B.x ∅, Finset.mem_filter.mpr ⟨h.boundary.vertices _, (h.on_body (B.mem_body ∅)).le⟩⟩

theorem mem_vertices (h : Section P B H) (x : E n) :
    x ∈ h.piece.vertices ↔ x ∈ P.vertices ∧ H.f x ≤ H.c := Finset.mem_filter

theorem vertices_subset (h : Section P B H) : h.piece.vertices ⊆ P.vertices :=
  fun _ hx => ((h.mem_vertices _).mp hx).1

theorem subset (h : Section P B H) : h.piece.toSet ⊆ P.toSet :=
  convexHull_mono (Finset.coe_subset.mpr h.vertices_subset)

theorem half (h : Section P B H) : h.piece.toSet ⊆ H.half :=
  convexHull_min (fun _ hx => ((h.mem_vertices _).mp hx).2) H.convex_half

theorem body_subset (h : Section P B H) : B.body ⊆ h.piece.toSet := by
  apply convexHull_mono
  intro y hy
  obtain ⟨s, rfl⟩ := (B.mem_points _).mp hy
  exact (h.mem_vertices _).mpr ⟨h.boundary.vertices _, (h.on_body (B.mem_body _)).le⟩

theorem mem_piece (h : Section P B H) (x : E n) :
    x ∈ h.piece.toSet ↔ x ∈ P.toSet ∧ H.f x ≤ H.c := by
  refine ⟨fun hx => ⟨h.subset hx, h.half hx⟩, ?_⟩
  rintro ⟨hx, hle⟩
  rcases hle.eq_or_lt with he | hxl
  · exact h.body_subset ((h.eq _ hx).mpr he)
  by_contra hn
  obtain ⟨g, a, ha, hg⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (h.piece.vertices : Set (E n)))
    ((h.piece.vertices.finite_toSet.isCompact_convexHull ℝ).isClosed) hn
  obtain ⟨y, hy, hgy⟩ : ∃ y ∈ P.vertices, a < g y := by
    by_contra! hmax
    have hu : P.toSet ⊆ {y | g y ≤ a} :=
      convexHull_min (fun _ hv => hmax _ hv) (convex_halfSpace_le g.isLinear a)
    exact hg.not_ge (hu hx)
  have hyr : H.c < H.f y := by
    by_contra! hyl
    exact hgy.not_ge (ha y (subset_convexHull ℝ _ ((h.mem_vertices _).mpr ⟨hy, hyl⟩))).le
  obtain ⟨z, hz, he⟩ := CutPlane.crossing hxl hyr
  have hzP := (convex_convexHull ℝ (P.vertices : Set (E n))).openSegment_subset hx
    (subset_convexHull ℝ _ hy) hz
  have hgz : a ≤ g z := (convex_halfSpace_ge g.isLinear a).openSegment_subset hg.le hgy.le hz
  exact hgz.not_gt (ha z (h.body_subset ((h.eq _ hzP).mpr he)))

theorem inter_eq (h : Section P B H) :
    h.piece.toSet ∩ h.flip.piece.toSet = B.body := by
  ext x
  simp only [Set.mem_inter_iff, mem_piece, CutPlane.flip_f, CutPlane.flip_c, neg_le_neg_iff]
  exact ⟨fun hx => (h.eq _ hx.1.1).mpr (le_antisymm hx.1.2 hx.2.2),
    fun hx => ⟨⟨h.boundary.body_subset hx, (h.on_body hx).le⟩,
      ⟨h.boundary.body_subset hx, (h.on_body hx).ge⟩⟩⟩

theorem pieces_cover (h : Section P B H) (hx : x ∈ P.toSet) :
    x ∈ h.piece.toSet ∨ x ∈ h.flip.piece.toSet := by
  simp only [mem_piece, hx, true_and, CutPlane.flip_f, CutPlane.flip_c, neg_le_neg_iff]
  exact le_total _ _

theorem exposed (h : Section P B H) : h.piece.IsFace B.body := by
  have hv := B.mem_body ∅
  have he := h.on_body hv
  exact face_of_functional hv h.body_subset H.f
    (fun y hy => (show H.f y ≤ H.c from h.half hy).trans_eq he.symm)
    (fun y hy => (h.eq y (h.subset hy)).trans (by rw [he]))

theorem smaller (h : Section P B H) (hm : B.Missing P) :
    h.piece.vertices.card < P.vertices.card := by
  obtain ⟨x, hx, ht⟩ := h.not_supporting hm
  exact Finset.card_lt_card ⟨h.vertices_subset, fun he =>
    ht.not_ge ((h.mem_vertices x).mp (he hx)).2⟩

theorem strict_vertex (h : Section P B H) (hm : B.Missing P) :
    ∃ x ∈ h.piece.vertices, H.f x < H.c := by
  obtain ⟨x, hx, ht⟩ := h.flip.not_supporting hm
  simp only [CutPlane.flip_f, CutPlane.flip_c, neg_lt_neg_iff] at ht
  exact ⟨x, (h.mem_vertices _).mpr ⟨hx, ht.le⟩, ht⟩

theorem full_dim (h : Section P B H) (hm : B.Missing P) : h.piece.dim = P.dim := by
  obtain ⟨x, hx, ht⟩ := h.strict_vertex hm
  have hv := B.mem_body ∅
  have he := h.on_body hv
  have hlt := flat_dim_lt h.body_subset hv H.f (fun _ hw => (h.on_body hw).trans he.symm)
    ⟨x, subset_convexHull ℝ _ hx, (ht.trans_eq he.symm).ne⟩
  refine le_antisymm (Submodule.finrank_mono (vectorSpan_mono ℝ h.subset)) ?_
  rw [h.dim] at hlt
  exact h.codim.ge.trans hlt

end CubeFrame.Section
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
