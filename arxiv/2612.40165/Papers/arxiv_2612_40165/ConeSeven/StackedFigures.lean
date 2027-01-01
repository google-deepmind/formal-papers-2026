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

public import Papers.arxiv_2612_40165.ConeSeven.OldVertex
public import Papers.arxiv_2612_40165.Geometry.VertexSliceSimplicial

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Vertex figures of stacked cubical polytopes

The induction uses the whole face order, with the three cases handled
separately. The conclusion applies to every admissible geometric slice.
-/

open Set Cubical.ConeSeven.SimplexStacking

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope VertexStars

variable {n : ℕ} {P : ConvexPolytope n}

theorem IsStackedCubical.stars (hs : IsStackedCubical P) :
    3 ≤ P.dim → ∀ V : FaceType P, faceDim V.val = 0 → Stacked (Above V) := by
  induction hs with
  | cube Q hpos hcube =>
    intro _ V hv
    obtain ⟨e⟩ := hcube
    exact .simplex hpos (aboveBoolean (e.trans (cubeFacesOrderIso _ hpos)) V (min_of_zero V hv))
  | stack hs S ih =>
    intro hd V hv
    have hd' := S.dimension ▸ hd
    refine Stacked.transport ?_ (aboveCongr S.faceIso V)
    have hr := (S.face_dimension V).trans hv
    generalize S.faceIso V = a at hr ⊢
    induction a using WithTop.recTopCoe with
    | top =>
      rw [StackingPoset.rank_top] at hr
      omega
    | coe x =>
      obtain ⟨⟨G, l⟩, hg⟩ := x
      cases l with
      | lower =>
        have hG : faceDim G.val = 0 := by simpa [StackingCell.rank] using hr
        exact lower_stacked hg (ih hd' G hG)
      | upper =>
        have hG : faceDim G.val = 0 := by simpa [StackingCell.rank] using hr
        exact upper_stacked (hs.isCubical hd') hd' hG hg
      | side => simp [StackingCell.rank] at hr

/-- All vertex figures are stacked simplicial, with no restriction on
which separating hyperplane is chosen to cut the polytope. -/
theorem IsStackedCubical.vertexFigure (hs : IsStackedCubical P) (hd : 3 ≤ P.dim)
    {v : VertexType P} (D : DatiFetta P v.val) : IsStackedSimplicial D.politopo :=
  ⟨D.isSimplicial_of_cubical (hs.isCubical hd) (by omega),
    (hs.stars hd (singletonFace v) (singleton_dim v)).transport (fullSlice D)⟩

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
