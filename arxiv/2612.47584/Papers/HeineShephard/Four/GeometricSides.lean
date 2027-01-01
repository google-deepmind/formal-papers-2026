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

public import Papers.HeineShephard.Four.CutWitness
public import Papers.HeineShephard.Four.PolygonSides

/-!
# Number of sides in the geometric construction

The polygons in their coordinate planes have at most `2n+3, n+4, n+4`
sides. Counting exposed directions avoids counting an edge several
times when several pairs produce the same ratio.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open PlanarInteraction PlanarExtrusion PlanarEdges PolytopeGeometry Planar OAI.Paper092

theorem Cut.polygon {ι : Type*} [Fintype ι] {A : ConvexBody Plane} {a : ι → Plane}
    (h : Cut A a) :
    IsFiniteHull (A : Set Plane) ∧
      HasCommonDirections (fun _ : Fin 1 => fromPlane A) (Fintype.card ι + 4) := by
  obtain ⟨_, _, he⟩ := h
  simpa only [Fintype.card_sum, Fintype.card_fin] using represented_polygon he

theorem geometric_sides {R ε : ℝ} (hR : 1 < R) (he : 0 < ε) (hs : ε ≤ 1 / 16) :
    let n := cutLength ε
    ∃ (A B : ConvexBody Plane) (r w b : ℝ), 0 < r ∧ 0 ≤ w ∧ 1 - ε ≤ b ∧
      lowerConstant * ε ^ 2 * Real.log (1 / ε) ≤ w ∧
      Realizes (fun i => r • cubicTuple A B B i) (family R (R + w) b) ∧
      IsFiniteHull (A : Set Plane) ∧ IsFiniteHull (B : Set Plane) ∧
      HasCommonDirections (fun _ : Fin 1 => fromPlane A) (2 * n + 3) ∧
      HasCommonDirections (fun _ : Fin 1 => fromPlane B) (n + 4) := by
  intro n
  obtain ⟨hb, hw, A, B, r, hr, hreal, h, _⟩ := geometric_witness hR he hs false
  obtain ⟨hA, hB⟩ := h rfl
  have hn : 2 ≤ n := (length_bounds he hs).1
  have hcard : Fintype.card (Offsets n) + 4 = 2 * n + 3 := by
    rw [card_offsets (by omega)]
    omega
  have hl := Real.log_pos (one_lt_div he |>.mpr (show ε < 1 by linarith))
  refine ⟨A, B, r, _, _, hr, ?_, hb, hw, hreal, hA.polygon.1, hB.polygon.1, ?_, ?_⟩
  · exact (mul_nonneg (mul_nonneg lowerConstant_pos.le (sq_nonneg _)) hl.le).trans hw
  · rw [← hcard]
    exact hA.polygon.2
  · simpa only [Fintype.card_fin] using hB.polygon.2

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
