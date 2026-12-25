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

public import Papers.arxiv_2612_40165.ConeSeven.VertexStars

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Vertex figures at newly added vertices

The upper interval at a new vertex consists of the copied faces of the
glued facet and their cones in the vertex figure. Counting the whole
polytope as the missing last cone identifies the interval with the
product of the old facet interval and a two-element chain.
-/

open Set Cubical.ConeSeven.SimplexStacking

noncomputable section

namespace PolytopeGeometry.VertexStars

open ConvexPolytope StackingLayer StackingCell

variable {n : ℕ} {P : ConvexPolytope n} {F : FacetType P} {V : FaceType P}

theorem layer_le {a b c : StackingLayer} (ha : c ≤ a) (hb : c ≤ b) :
    decide (a = side) ≤ decide (b = side) ↔ a ≤ b := by
  simp only [Bool.le_iff_imp, decide_eq_true_eq, StackingLayer.le_iff] at ha hb ⊢
  constructor
  · intro h
    rcases hb with rfl | hb
    · rcases ha with ha | ha
      · exact Or.inl ha.symm
      exact Or.inr (h ha)
    exact Or.inr hb
  · rintro (rfl | h) he
    · exact he
    exact h

/-- The interval from the chosen vertex to the glued facet. -/
abbrev InFacet (h : V ≤ F.val) :=
  Above (⟨V, h⟩ : {G : FaceType P // G ≤ F.val})

/-- Top of the product describing the star of a copied vertex. -/
def last (h : V ≤ F.val) : InFacet h × Bool :=
  (⟨⟨F.val, le_rfl⟩, h⟩, true)

theorem le_last (h : V ≤ F.val) (x : InFacet h × Bool) : x ≤ last h :=
  ⟨x.1.val.property, Bool.le_true _⟩

theorem upper_le_facet {h : V ≤ F.val} (x : Above (upperCell V h)) :
    x.val.val.1 ≤ F.val := by
  obtain ⟨⟨⟨G, l⟩, hg⟩, hx⟩ := x
  have ht : upper = l ∨ l = side := hx.2
  rcases ht with rfl | rfl
  · exact hg
  exact le_of_lt (show G < F.val from hg)

/-- Recover the base face and whether the face extends along the new layer. -/
def upperProj (h : V ≤ F.val) (x : Above (upperCell V h)) : InFacet h × Bool :=
  (⟨⟨x.val.val.1, upper_le_facet x⟩, x.property.1⟩, decide (x.val.val.2 = side))

theorem upperProj_order (h : V ≤ F.val) (x y : Above (upperCell V h)) :
    upperProj h x ≤ upperProj h y ↔ x ≤ y :=
  and_congr Iff.rfl (layer_le x.property.2 y.property.2)

theorem upperProj_lt (h : V ≤ F.val) (x : Above (upperCell V h)) :
    upperProj h x < last h := by
  apply lt_of_le_not_ge (le_last _ _)
  intro he
  have hb : true ≤ decide (x.val.val.2 = side) := he.2
  have hs : x.val.val.2 = side := of_decide_eq_true (Bool.le_iff_imp.mp hb rfl)
  have hl : x.val.val.1 < F.val := by
    have := x.val.property
    unfold stackingCellValid at this
    rw [hs] at this
    exact this
  exact hl.not_ge he.1

theorem upperProj_surj (h : V ≤ F.val) (y : InFacet h × Bool) (hy : y < last h) :
    ∃ x, upperProj h x = y := by
  obtain ⟨⟨⟨G, hg⟩, hv⟩, b⟩ := y
  cases b with
  | false => exact ⟨⟨upperCell G hg, hv, le_rfl⟩, rfl⟩
  | true =>
    have hl : G < F.val := lt_of_le_not_ge hg (fun he => hy.not_ge ⟨he, le_rfl⟩)
    exact ⟨⟨sideCell G hl, hv, Or.inr rfl⟩, rfl⟩

/-- Factor a copied vertex star as the old interval times a two-element chain. -/
def upperStar (h : V ≤ F.val) :
    Above (upperCell V h : StackingPoset P F) ≃o InFacet h × Bool :=
  (aboveWithTop _).symm.trans (topExtend (last h) (le_last h) (upperProj h)
    (upperProj_order h) (upperProj_lt h) (upperProj_surj h))

/-- The vertex figure at a vertex of the copied facet is a simplex. -/
theorem upper_stacked (hc : IsCubical P) (hd : 3 ≤ P.dim) (hV : faceDim V.val = 0)
    (h : V ≤ F.val) : Stacked (Above (upperCell V h : StackingPoset P F)) :=
  .simplex (Nat.succ_pos _) ((upperStar h).trans
    ((prodOrderIso (facetStar hc hd F V hV h) (OrderIso.refl Bool)).trans (addBoolean _)))

end PolytopeGeometry.VertexStars

end
end Papers.arxiv_2612_40165
