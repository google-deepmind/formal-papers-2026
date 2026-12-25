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

public import Papers.arxiv_2612_40165.Equality.Support

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Exhaustion of the section by the cube boundary

At a label maximizing a functional over the cube, the supporting
coordinates are nonnegative on the entire polytope. The coordinate
formula therefore proves maximality throughout the section. Strict
separation then identifies the section with the hull of the labels.
The same formula shows that any facet is a prescribed side.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

namespace CubeFrame

variable {n k : ℕ} {P : ConvexPolytope n} {B : CubeFrame n k} {S : Set (E n)}

theorem IsBoundary.max_on_section (h : B.IsBoundary P) (hS : ∀ s, B.x s ∈ S)
    (hsub : S ⊆ P.toSet) (hd : faceDim S = k) (s : Label k)
    (f : E n →L[ℝ] ℝ) (hf : ∀ i, f (B.x (toggle s i)) ≤ f (B.x s)) :
    ∀ y ∈ S, f y ≤ f (B.x s) := by
  obtain ⟨A, hmax, _⟩ := h.axes hS s
  intro y hy
  rw [← sub_nonneg, A.evaluate hd hy]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sub_nonneg.mpr (hf i))
  refine div_nonneg ?_ (A.pos i).le
  rw [map_sub]
  exact sub_nonneg.mpr (hmax i y (hsub hy))

theorem IsBoundary.section_subset (h : B.IsBoundary P) (hS : ∀ s, B.x s ∈ S)
    (hsub : S ⊆ P.toSet) (hd : faceDim S = k) : S ⊆ B.body := by
  intro y hy
  by_contra hn
  obtain ⟨f, u, hu, huy⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (B.points : Set (E n)))
    ((B.points.finite_toSet.isCompact_convexHull ℝ).isClosed) hn
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Label k))
    (fun s => f (B.x s)) ⟨∅, Finset.mem_univ _⟩
  have he := h.max_on_section hS hsub hd s f (fun i => hs _ (Finset.mem_univ _)) y hy
  exact he.not_gt ((hu _ (B.mem_body s)).trans huy)

theorem IsBoundary.eq_body (h : B.IsBoundary P) (hd : P.dim = k) : P.toSet = B.body :=
  Set.Subset.antisymm (h.section_subset h.in_polytope Set.Subset.rfl hd) h.body_subset

theorem IsBoundary.all_vertices (h : B.IsBoundary P) (hd : P.dim = k)
    {x : E n} (hx : x ∈ P.vertices) : ∃ s, B.x s = x := by
  apply (h.vertex_mem_body hx).mp
  rw [← h.eq_body hd]
  exact subset_convexHull ℝ _ hx

theorem IsBoundary.strict_neighbor (h : B.IsBoundary P) (hd : P.dim = k)
    (s : Label k) (f : E n →L[ℝ] ℝ)
    (hstrict : ∃ y ∈ P.toSet, f y < f (B.x s)) :
    ∃ i, f (B.x (toggle s i)) < f (B.x s) := by
  by_contra! hle
  obtain ⟨y, hy, hlt⟩ := hstrict
  have hmin := h.max_on_section h.in_polytope Set.Subset.rfl hd s (-f)
    (fun i => neg_le_neg (hle i)) y hy
  exact hlt.not_ge (neg_le_neg_iff.mp hmin)

theorem IsBoundary.proper_in_side (h : B.IsBoundary P) (hd : P.dim = k)
    {F : Set (E n)} (hf : P.IsFace F) (hp : F ⊂ P.toSet) :
    ∃ i b, F ⊆ B.side i b := by
  obtain ⟨x, hx⟩ := (facePolytope P hf).vertices_nonempty
  obtain ⟨hxP, hxF⟩ := Finset.mem_filter.mp hx
  obtain ⟨s, rfl⟩ := h.all_vertices hd hxP
  obtain ⟨f, hmax, he⟩ := face_functional hf hxF
  have hstrict : ∃ y ∈ P.toSet, f y < f (B.x s) := by
    obtain ⟨y, hy, hn⟩ := Set.exists_of_ssubset hp
    exact ⟨y, hy, (hmax y hy).lt_of_ne (mt (he y hy).mpr hn)⟩
  obtain ⟨i, hi⟩ := h.strict_neighbor hd s f hstrict
  obtain ⟨A, hle, hside⟩ := h.axes h.in_polytope s
  refine ⟨i, bit s i, ?_⟩
  intro y hy
  have hyP := hp.1 hy
  have hvalue := A.evaluate hd hyP f
  rw [(he y hyP).mp hy, sub_self] at hvalue
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (div_nonneg (by rw [map_sub]; exact sub_nonneg.mpr (hle j y hyP))
      (A.pos j).le) (sub_nonneg.mpr (hmax _ (h.in_polytope (toggle s j)))))).mp
    hvalue.symm i (Finset.mem_univ _)
  have heq := (mul_eq_zero.mp hzero).resolve_right (sub_pos.mpr hi).ne'
  have hz := (div_eq_zero_iff.mp heq).resolve_right (A.pos i).ne'
  rw [map_sub, sub_eq_zero] at hz
  exact (hside i _ hyP).mpr hz.symm

theorem IsBoundary.facet_eq_side (h : B.IsBoundary P) (hd : P.dim = k)
    (F : FacetType P) : ∃ i b, F.val.val = B.side i b := by
  obtain ⟨i, b, hi⟩ := h.proper_in_side hd F.val.property (facet_proper P F)
  refine ⟨i, b, ?_⟩
  by_contra hn
  have hlt := faceDim_lt_of_ssubset P F.val.property (h.face i b) (hi.ssubset_of_ne hn)
  have hf := F.property
  have := h.dim i b
  omega

end CubeFrame
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
