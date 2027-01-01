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

public import Papers.arxiv_2612_40165.ConeSeven.NewVertex

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Vertex figures at retained vertices

Outside the glued facet no face of the vertex figure changes. On that
facet, the surviving lower faces and the new side prisms are precisely
the old faces and the cones of one simplicial facet stacking.
-/

open Set Cubical.ConeSeven.SimplexStacking

noncomputable section

namespace PolytopeGeometry.VertexStars

open ConvexPolytope StackingLayer StackingCell

variable {n : ℕ} {P : ConvexPolytope n} {F : FacetType P} {V : FaceType P}

/-- Greatest element of the upper interval. -/
def whole (V : FaceType P) : Above V :=
  ⟨⟨P.toSet, toSet_isFace P⟩, face_subset_toSet P V.property⟩

theorem le_whole (G : Above V) : G ≤ whole V := face_subset_toSet P G.val.property

theorem proper_iff (G : Above V) : Proper G ↔ faceDim G.val.val < P.dim := by
  constructor
  · rintro ⟨H, hl⟩
    exact (faceDim_lt_of_ssubset P G.val.property H.val.property hl).trans_le
      (Submodule.finrank_mono (vectorSpan_mono ℝ (face_subset_toSet P H.val.property)))
  intro h
  refine ⟨whole V, lt_of_le_of_ne (le_whole _) ?_⟩
  intro he
  rw [he] at h
  exact lt_irrefl _ h

theorem proper_lt_whole (G : Above V) (hp : Proper G) : G < whole V := by
  obtain ⟨H, h⟩ := hp
  exact h.trans_le (le_whole _)

variable (hv : faceDim V.val < P.dim ∧ V ≠ F.val)

theorem only_lower (hn : ¬V ≤ F.val) (x : Above (lowerCell V hv)) :
    x.val.val.2 = lower := by
  obtain ⟨⟨⟨G, l⟩, hg⟩, hx⟩ := x
  have ht : lower = l ∨ l = side := hx.2
  rcases ht with rfl | rfl
  · rfl
  exact (hn (le_trans hx.1 (show G < F.val from hg).le)).elim

/-- At a retained vertex off the glued facet the entire star is unchanged. -/
def outsideStar (hn : ¬V ≤ F.val) :
    Above (lowerCell V hv : StackingPoset P F) ≃o Above V := by
  refine (aboveWithTop _).symm.trans ?_
  apply topExtend (whole V) le_whole
    (fun x => ⟨x.val.val.1, x.property.1⟩)
  · intro x y
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    exact le_of_eq ((only_lower hv hn x).trans (only_lower hv hn y).symm)
  · intro x
    apply proper_lt_whole
    rw [proper_iff]
    have hx := x.val.property
    unfold stackingCellValid at hx
    rw [only_lower hv hn x] at hx
    exact hx.1
  · intro G hG
    have hg := (proper_iff G).mp ⟨whole V, hG⟩
    have hn' : G.val ≠ F.val := fun h => hn (G.property.trans_eq h)
    exact ⟨⟨lowerCell G.val ⟨hg, hn'⟩, G.property, le_rfl⟩, rfl⟩

/-- The facet through the chosen vertex on which the stacking is performed. -/
def glued (h : V ≤ F.val) : Above V := ⟨F.val, h⟩

theorem glued_facet (h : V ≤ F.val) : Facet (glued h) := by
  have hF := F.property
  constructor
  · rw [proper_iff]
    change faceDim F.val.val < P.dim
    omega
  intro G hG hp
  have hl := faceDim_lt_of_ssubset P F.val.property G.val.property hG
  have hu := (proper_iff G).mp hp
  omega

/-- Identify each retained or lateral face with a cell in simplicial stacking. -/
def coneProj (h : V ≤ F.val) (x : Above (lowerCell V hv)) : Cell (glued h) :=
  ⟨(⟨x.val.val.1, x.property.1⟩, decide (x.val.val.2 = side)), by
    obtain ⟨⟨⟨G, l⟩, hg⟩, hx⟩ := x
    have ht : lower = l ∨ l = side := hx.2
    rcases ht with rfl | rfl
    · simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false]
      exact ⟨(proper_iff _).mpr hg.1, fun he => hg.2 (congrArg Subtype.val he)⟩
    · simp only [decide_true, ite_true]
      exact hg⟩

theorem coneProj_order (h : V ≤ F.val) (x y : Above (lowerCell V hv)) :
    coneProj hv h x ≤ coneProj hv h y ↔ x ≤ y :=
  and_congr Iff.rfl (layer_le x.property.2 y.property.2)

theorem coneProj_surj (h : V ≤ F.val) : Function.Surjective (coneProj hv h) := by
  rintro ⟨⟨G, b⟩, hg⟩
  cases b with
  | false =>
    change Proper G ∧ G ≠ glued h at hg
    have hn : G.val ≠ F.val := fun he => hg.2 (Subtype.ext he)
    exact ⟨⟨lowerCell G.val ⟨(proper_iff _).mp hg.1, hn⟩, G.property, le_rfl⟩, rfl⟩
  | true =>
    change G < glued h at hg
    exact ⟨⟨sideCell G.val hg, G.property, Or.inr rfl⟩, rfl⟩

/-- Inside the glued facet the star undergoes a single simplex stacking. -/
def insideStar (h : V ≤ F.val) :
    Above (lowerCell V hv : StackingPoset P F) ≃o WithTop (Cell (glued h)) :=
  (aboveWithTop _).symm.trans (iso (coneProj hv h) (coneProj_order hv h)
    (coneProj_surj hv h)).withTopCongr

theorem lower_stacked (hs : Stacked (Above V)) :
    Stacked (Above (lowerCell V hv : StackingPoset P F)) := by
  by_cases h : V ≤ F.val
  · exact .stack hs _ (glued_facet h) (insideStar hv h)
  exact hs.transport (outsideStar hv h)

end PolytopeGeometry.VertexStars

end
end Papers.arxiv_2612_40165
