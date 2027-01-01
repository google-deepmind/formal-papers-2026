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

public import Papers.arxiv_2612_40165.Equality.GeometricStack

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The boundary of a geometric stacking

A segment between points off the common facet, one in each piece,
must cross that facet by connectedness. Consequently it is not itself
an exposed face of the union. Applying the same argument to a proper
face shows that it cannot meet the exteriors of both pieces.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry.CubeStacking

open ConvexPolytope

variable {n : ℕ} {P Q R : ConvexPolytope n} {G : Set (E n)} {x y : E n}
    (S : CubeStacking P Q R)

include S

theorem left : P.toSet ⊆ R.toSet := S.union ▸ Set.subset_union_left

theorem right : Q.toSet ⊆ R.toSet := S.union ▸ Set.subset_union_right

theorem dim : P.dim = R.dim := S.keep_old.dim S.old S.old_dim

theorem dim_cube : Q.dim = P.dim := S.attached_dim.symm.trans S.old_dim

theorem crosses (hx : x ∈ P.toSet) (hnx : x ∉ S.glued)
    (hy : y ∈ Q.toSet) (hny : y ∉ S.glued) :
    ∃ z ∈ openSegment ℝ x y, z ∈ S.glued := by
  have hu : segment ℝ x y ⊆ P.toSet ∪ Q.toSet := by
    rw [S.union]
    exact (convex_convexHull ℝ _).segment_subset (S.left hx) (S.right hy)
  obtain ⟨z, hz, hm⟩ := isPreconnected_closed_iff.mp
    (convex_segment x y).isPreconnected P.toSet Q.toSet
    (P.vertices.finite_toSet.isCompact_convexHull ℝ).isClosed
    (Q.vertices.finite_toSet.isCompact_convexHull ℝ).isClosed hu
    ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hy⟩
  rw [S.meet] at hm
  exact ⟨z, mem_openSegment_of_ne_left_right (fun he => hnx (he.symm ▸ hm))
    (fun he => hny (he.symm ▸ hm)) hz, hm⟩

theorem glued_not_face : ¬R.IsFace S.glued := by
  intro hf
  obtain ⟨x, hx, hnx⟩ := facet_excludes_vertex S.old S.old_dim
  obtain ⟨y, hy, hny⟩ := facet_excludes_vertex S.attached S.attached_dim
  have hxP := subset_convexHull ℝ (P.vertices : Set (E n)) hx
  have hyQ := subset_convexHull ℝ (Q.vertices : Set (E n)) hy
  obtain ⟨z, hz, hm⟩ := S.crosses hxP hnx hyQ hny
  exact hnx (hf.1.isExtreme.left_mem_of_mem_openSegment (S.left hxP) (S.right hyQ) hm hz)

theorem one_side (hg : R.IsFace G) (hp : G ⊂ R.toSet) :
    G ⊆ P.toSet ∨ G ⊆ Q.toSet := by
  by_contra! h
  obtain ⟨y, hy, hyn⟩ := Set.not_subset.mp h.1
  obtain ⟨x, hx, hxn⟩ := Set.not_subset.mp h.2
  have hxP : x ∈ P.toSet :=
    (show x ∈ P.toSet ∪ Q.toSet by rw [S.union]; exact hp.1 hx).resolve_right hxn
  have hyQ : y ∈ Q.toSet :=
    (show y ∈ P.toSet ∪ Q.toSet by rw [S.union]; exact hp.1 hy).resolve_left hyn
  have hnx : x ∉ S.glued := fun hm => hxn (S.attached.1.isExtreme.subset hm)
  have hny : y ∉ S.glued := fun hm => hyn (S.old.1.isExtreme.subset hm)
  obtain ⟨z, hz, hm⟩ := S.crosses hxP hnx hyQ hny
  have hzG := (hg.1.convex (convex_convexHull ℝ _)).openSegment_subset hx hy hz
  have htr := trace_face hg S.left ⟨x, hx, hxP⟩
  have hu : ¬S.glued ⊆ G := by
    intro hs
    have hlt : S.glued ⊂ G ∩ P.toSet :=
      ⟨Set.subset_inter hs S.old.1.isExtreme.subset, fun hbad => hnx (hbad ⟨hx, hxP⟩)⟩
    have h₁ := faceDim_lt_of_ssubset P S.old htr hlt
    have h₂ : faceDim (G ∩ P.toSet) ≤ faceDim G :=
      Submodule.finrank_mono (vectorSpan_mono ℝ Set.inter_subset_left)
    have h₃ := (proper_iff_smaller_dim hg).mp hp
    have := S.old_dim.trans S.dim
    omega
  have hj := isFace_inter P htr S.old ⟨z, ⟨hzG, S.old.1.isExtreme.subset hm⟩, hm⟩
  have hne : (G ∩ P.toSet) ∩ S.glued ≠ S.glued := fun he =>
    hu fun _ hw => (show _ ∈ (G ∩ P.toSet) ∩ S.glued from he.symm ▸ hw).1.1
  have hjp : (G ∩ P.toSet) ∩ S.glued ⊂ P.toSet :=
    Set.ssubset_of_subset_of_ssubset Set.inter_subset_right
      ((proper_iff_smaller_dim S.old).mpr (by have := S.old_dim; omega))
  have hs := (S.keep_old.proper S.old S.old_dim hj hjp hne).1
  exact hnx (hs.1.isExtreme.left_mem_of_mem_openSegment (hp.1 hx) (hp.1 hy)
    ⟨⟨hzG, S.old.1.isExtreme.subset hm⟩, hm⟩ hz).2

theorem proper_faces :
    R.IsFace G ∧ G ⊂ R.toSet ↔
      ((P.IsFace G ∧ G ⊂ P.toSet) ∨ (Q.IsFace G ∧ G ⊂ Q.toSet)) ∧ G ≠ S.glued := by
  constructor
  · rintro ⟨hg, hp⟩
    have hd := (proper_iff_smaller_dim hg).mp hp
    refine ⟨?_, fun he => S.glued_not_face (he ▸ hg)⟩
    rcases S.one_side hg hp with hl | hr
    · have h := face_in_smaller hg S.left hl
      exact Or.inl ⟨h, (proper_iff_smaller_dim h).mpr (hd.trans_eq S.dim.symm)⟩
    · have h := face_in_smaller hg S.right hr
      exact Or.inr ⟨h, (proper_iff_smaller_dim h).mpr (hd.trans_eq (S.dim_cube.trans S.dim).symm)⟩
  · rintro ⟨⟨hg, hp⟩ | ⟨hg, hp⟩, hn⟩
    · exact S.keep_old.proper S.old S.old_dim hg hp hn
    · exact S.keep_cube.proper S.attached S.attached_dim hg hp hn

end PolytopeGeometry.CubeStacking

end
end Papers.arxiv_2612_40165
