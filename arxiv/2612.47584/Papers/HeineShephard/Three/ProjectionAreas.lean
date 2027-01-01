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

public import Papers.HeineShephard.PlanarRealization.Width

/-!
# Coordinate projection areas in dimension four

The comparison after Proposition 3.5 concerns six areas of one body.
The coordinate pairs are listed in lexicographic order, with Lean
indices starting at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials
open scoped Pointwise

namespace Papers.HeineShephard.Planar.Coordinate

/-- The area of the orthogonal projection onto a pair of coordinate axes. -/
def projectionArea (K : Body 4) (i j : Fin 4) : ℝ :=
  volume.real ((fun x : Space 4 => (x i, x j)) '' (K : Set (Space 4)))

/-- The prescribed areas in order 12, 13, 14, 23, 24, 34. -/
def HasAreas (K : Body 4) (a b c d e f : ℝ) : Prop :=
  projectionArea K 0 1 = a ∧ projectionArea K 0 2 = b ∧ projectionArea K 0 3 = c ∧
  projectionArea K 1 2 = d ∧ projectionArea K 1 3 = e ∧ projectionArea K 2 3 = f

/-- The three triangle inequalities on square roots of opposite products. -/
def RootTriangle (a b c d e f : ℝ) : Prop :=
  Real.sqrt (a * f) ≤ Real.sqrt (b * e) + Real.sqrt (c * d) ∧
  Real.sqrt (b * e) ≤ Real.sqrt (a * f) + Real.sqrt (c * d) ∧
  Real.sqrt (c * d) ≤ Real.sqrt (a * f) + Real.sqrt (b * e)

end Papers.HeineShephard.Planar.Coordinate

end
