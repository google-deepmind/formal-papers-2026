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

public import Papers.arxiv_2612_40165.Equality.PieceFaces
public import Papers.arxiv_2612_40165.Equality.SharpCounts
public import Papers.arxiv_2612_40165.Cube.Enumerations
public import Papers.arxiv_2612_40165.EdgeBound.HigherDimensions

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Inclusion–exclusion along a missing facet

All ranks below the common facet are counted in the union, with its
faces counted a second time. At ranks zero and one this makes the edge
surplus additive, so equality passes to both pieces.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n k : ℕ} {P : ConvexPolytope n} {F : Set (E n)}

namespace CubeFrame.Section

variable {B : CubeFrame n k} {H : CutPlane n}

theorem old_on_one_side (h : Section P B H) (hf : P.IsFace F) (hp : faceDim F < P.dim) :
    h.piece.IsFace F ∨ h.flip.piece.IsFace F := by
  rcases h.one_side hf hp with hl | hr
  · exact Or.inl (face_in_smaller hf h.subset fun x hx =>
      (h.mem_piece x).mpr ⟨hf.1.isExtreme.subset hx, hl hx⟩)
  · exact Or.inr (face_in_smaller hf h.flip.subset fun x hx =>
      (h.flip.mem_piece x).mpr ⟨hf.1.isExtreme.subset hx, hr hx⟩)

theorem union_faces (h : Section P B H) (hm : B.Missing P) (hd : faceDim F < k) :
    h.piece.IsFace F ∨ h.flip.piece.IsFace F ↔ P.IsFace F :=
  ⟨Or.rec (fun hf => h.transfer_lt hm hf hd) (fun hf => h.flip.transfer_lt hm hf hd),
    fun hf => h.old_on_one_side hf (hd.trans_le (by rw [← h.codim]; omega))⟩

theorem inter_faces (h : Section P B H) (hd : faceDim F < k) :
    h.piece.IsFace F ∧ h.flip.piece.IsFace F ↔ h.middle.IsFace F := by
  constructor
  · rintro ⟨hl, hr⟩
    apply face_in_smaller (Q := h.middle) hl h.body_subset
    change F ⊆ B.body
    rw [← h.inter_eq]
    exact Set.subset_inter hl.1.isExtreme.subset hr.1.isExtreme.subset
  · intro hf
    have hu : F ⊆ B.body := hf.1.isExtreme.subset
    have hp : F ⊂ B.body := hu.ssubset_of_ne (by
      intro he
      rw [he, h.dim] at hd
      exact lt_irrefl _ hd)
    have hF := h.middle_proper hf hp
    exact ⟨face_in_smaller hF h.subset (hu.trans h.body_subset),
      face_in_smaller hF h.flip.subset (hu.trans h.flip.body_subset)⟩

theorem cut_count (h : Section P B H) (hm : B.Missing P) (i : ℕ) (hi : i < k) :
    faceNumber h.piece i + faceNumber h.flip.piece i =
      faceNumber P i + 2 ^ (k - i) * k.choose i := by
  let R (Q : ConvexPolytope n) := (faceSet Q).filter fun F => faceDim F = i
  have hu : R h.piece ∪ R h.flip.piece = R P := by
    ext F
    simp only [R, Finset.mem_union, Finset.mem_filter, mem_faceSet, ← or_and_right]
    exact and_congr_left fun he => h.union_faces hm (he.trans_lt hi)
  have he : R h.piece ∩ R h.flip.piece = R h.middle := by
    ext F
    simp only [R, Finset.mem_inter, Finset.mem_filter, mem_faceSet]
    rw [and_and_and_comm, and_self]
    exact and_congr_left fun he => h.inter_faces (he.trans_lt hi)
  have hs := Finset.card_union_add_card_inter (R h.piece) (R h.flip.piece)
  rw [hu, he] at hs
  obtain ⟨e⟩ := h.middle_cube (by omega)
  rw [← standardCube_faceNumber k (by omega), ← faceNumber_eq_of_faceOrderIso e]
  exact hs.symm

theorem sharp (h : Section P B H) (hc : IsCubical P) (hm : B.Missing P)
    (hd : 4 ≤ P.dim) (hs : SharpEdge P) : SharpEdge h.piece := by
  have hk := h.codim
  have hv := h.cut_count hm 0 (by omega)
  have he := h.cut_count hm 1 (by omega)
  simp only [faceNumber_zero, Nat.sub_zero, Nat.choose_zero_right, mul_one] at hv
  rw [Nat.choose_one_right, mul_comm (2 ^ _)] at he
  have hi := (h.cubical hc hm (by omega)).edge_bound_high_dimension_nat _ (by
    rw [h.full_dim hm]; exact hd)
  have hj := (h.flip.cubical hc hm (by omega)).edge_bound_high_dimension_nat _ (by
    rw [h.flip.full_dim hm]; exact hd)
  rw [h.full_dim hm] at hi
  rw [h.flip.full_dim hm] at hj
  unfold SharpEdge
  rw [h.full_dim hm]
  exact (Cubical.Counting.both_pieces_eq (by omega)
    (by simpa only [show P.dim - 1 = k by omega] using hv)
    (by simpa only [show P.dim - 1 = k by omega, show P.dim - 2 = k - 1 by omega] using he)
    hi hj hs).1

end CubeFrame.Section
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
