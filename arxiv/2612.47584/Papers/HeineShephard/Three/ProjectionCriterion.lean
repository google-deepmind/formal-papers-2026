/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Three.ProjectionBound
public import Papers.HeineShephard.Three.ProjectionPositive
public import Papers.HeineShephard.Three.ZeroProjections

/-!
# The coordinate-area criterion recalled after Proposition 3.5

The square-root version of the triangle test concerns the coordinate
shadows of a single body. In the mixed-area problem for four plane
bodies, the test instead uses the opposite products themselves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials
open scoped Pointwise

namespace Papers.HeineShephard.Planar.Coordinate

/-- The characterization of Huang, Huh, Michałek, Wang and Wang
cited on page 13, with areas in lexicographic order. -/
theorem coordinate_areas_iff {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ K : Body 4, HasAreas K a b c d e f) ↔ RootTriangle a b c d e f := by
  constructor
  · rintro ⟨K, h⟩
    exact necessary h
  · intro h
    by_cases hz : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ e = 0 ∨ f = 0
    · exact zero_case ha hb hc hd he hf hz h
    push Not at hz
    obtain ⟨na, nb, nc, nd, ne, nf⟩ := hz
    exact positive_case (ha.lt_of_ne na.symm) (hb.lt_of_ne nb.symm) (hc.lt_of_ne nc.symm)
      (hd.lt_of_ne nd.symm) (he.lt_of_ne ne.symm) (hf.lt_of_ne nf.symm) h

end Papers.HeineShephard.Planar.Coordinate

end
