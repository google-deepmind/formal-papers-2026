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

public import Papers.arxiv_2612_40165.Equality.Prism
public import Papers.arxiv_2612_40165.Equality.CutFaces

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Attaching a prism along a common facet

The attachment records actual sets of points on both sides. The bottom
copy of the chart agrees pointwise on faces with the old facet interval.
The proper faces are the two collections of proper faces with the glued
facet removed.
-/

open Set
attribute [local instance low] Classical.propDecidable

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P Q R : ConvexPolytope n} {S F : Set (E n)}

theorem common_face (hs : P.IsFace S) (ht : Q.IsFace S) (hf : P.IsFace F)
    (hu : F ⊆ S) : Q.IsFace F := by
  have he : facePolytope P hs = facePolytope Q ht := polytope_eq_of_toSet_eq
    ((facePolytope_toSet P hs).trans (facePolytope_toSet Q ht).symm)
  apply isFace_of_facePolytope Q ht
  rw [← he]
  exact facePolytope_isFace_of P hs hf hu

/-- Identify the lower intervals of the same exposed face in two different polytopes. -/
def commonInterval (A : FaceType P) (D : FaceType Q) (he : A.val = D.val) :
    {G : FaceType P // G ≤ A} ≃o {G : FaceType Q // G ≤ D} := by
  obtain ⟨A, ha⟩ := A
  obtain ⟨D, hd⟩ := D
  change A = D at he
  subst D
  exact {
    toFun x := ⟨⟨x.val.val, common_face ha hd x.val.property x.property⟩, x.property⟩
    invFun y := ⟨⟨y.val.val, common_face hd ha y.val.property y.property⟩, y.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }

theorem commonInterval_val (A : FaceType P) (D : FaceType Q) (he : A.val = D.val)
    (x : {G : FaceType P // G ≤ A}) :
    (commonInterval A D he x).val.val = x.val.val := by
  obtain ⟨A, _⟩ := A
  obtain ⟨D, _⟩ := D
  change A = D at he
  subst D
  rfl

theorem prism_shared (A : FaceType P) (D : FaceType Q) (he : A.val = D.val)
    (hp : PrismOver D) :
    ∃ e : {G : FaceType P // G ≤ A} × StackingLayer ≃o FaceType Q,
      ∀ x, (e (x, .lower)).val = x.val.val := by
  obtain ⟨e, h⟩ := hp
  let r := commonInterval A D he
  refine ⟨(prodOrderIso r (OrderIso.refl _)).trans e, fun x => ?_⟩
  change (e (r x, .lower)).val = x.val.val
  rw [h]
  exact commonInterval_val A D he x

/-- A geometric gluing in a common ambient space. -/
structure PrismAttachment (P Q R : ConvexPolytope n) where
  /-- The facet to which the cube is attached. -/
  base : FacetType P
  /-- Identify the attached cube with the prism over the common facet. -/
  chart : {G : FaceType P // G ≤ base.val} × StackingLayer ≃o FaceType Q
  /-- The lower layer is the original facet, point for point. -/
  lower : ∀ x, (chart (x, .lower)).val = x.val.val
  /-- The two polytopes meet exactly along the chosen facet. -/
  overlap : P.toSet ∩ Q.toSet = base.val.val
  /-- The proper faces of the union are the surviving faces of the two pieces. -/
  boundary : ∀ F : Set (E n), R.IsFace F ∧ F ⊂ R.toSet ↔
    ((P.IsFace F ∧ F ⊂ P.toSet) ∨ (Q.IsFace F ∧ F ⊂ Q.toSet)) ∧ F ≠ base.val.val

namespace PrismAttachment

variable (A : PrismAttachment P Q R)

/-- The nonempty faces of the common facet. -/
abbrev Floor (A : PrismAttachment P Q R) := {G : FaceType P // G ≤ A.base.val}
/-- The proper cells of the abstract stacking. -/
abbrev Cell (A : PrismAttachment P Q R) := StackingCell P A.base

/-- The entire common facet, regarded as the largest face of the floor. -/
def whole (A : PrismAttachment P Q R) : A.Floor := ⟨A.base.val, le_rfl⟩

theorem chart_top : (A.chart (A.whole, .side)).val = Q.toSet := by
  refine Set.Subset.antisymm (A.chart _).property.1.isExtreme.subset ?_
  obtain ⟨⟨G, l⟩, he⟩ := A.chart.surjective ⟨Q.toSet, toSet_isFace Q⟩
  change (⟨Q.toSet, toSet_isFace Q⟩ : FaceType Q) ≤ A.chart (A.whole, .side)
  rw [← he, A.chart.le_iff_le]
  exact ⟨G.property, Or.inr rfl⟩

/-- Realise each stacking cell as a subset of the ambient affine space. -/
def carrier (c : A.Cell) : Set (E n) :=
  if h : c.val.1 ≤ A.base.val then (A.chart (⟨c.val.1, h⟩, c.val.2)).val else c.val.1.val

theorem carrier_chart (c : A.Cell) (h : c.val.1 ≤ A.base.val) :
    A.carrier c = (A.chart (⟨c.val.1, h⟩, c.val.2)).val := dite_eq_left h

theorem carrier_lower (c : A.Cell) (hl : c.val.2 = .lower) :
    A.carrier c = c.val.1.val := by
  unfold carrier
  split
  · rw [hl, A.lower]
  · rfl

theorem lower_of_outside (c : A.Cell) (hn : ¬c.val.1 ≤ A.base.val) :
    c.val.2 = .lower := by
  obtain ⟨⟨G, l⟩, h⟩ := c
  cases l with
  | lower => rfl
  | upper => exact (hn h).elim
  | side => exact (hn h.le).elim

end PrismAttachment
end PolytopeGeometry

end
end Papers.arxiv_2612_40165
