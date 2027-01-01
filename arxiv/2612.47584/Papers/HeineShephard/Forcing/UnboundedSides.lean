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

public import Papers.HeineShephard.Forcing.SpatialSides
public import Papers.HeineShephard.Four.GeometricSides
public import Papers.HeineShephard.Four.RationalCuts

/-!
# Unbounded polygon size for three sets in space

The rational examples in §4 have simultaneous polygonal realizations.
Given a prescribed bound, a sufficiently small rational parameter forces
each polygon in any realization to exceed the bound.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Pointwise

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.PlanarInteraction VolumePolynomials.PlanarExtrusion
open VolumePolynomials.PlanarEdges VolumePolynomials.SectionFour VolumePolynomials.PolytopeGeometry

private theorem finite_tuple {A B : ConvexBody Plane} (ha : IsFiniteHull (A : Set Plane))
    (hb : IsFiniteHull (B : Set Plane)) (r : ℝ) (i : Fin 3) :
    IsFiniteHull (r • cubicTuple A B B i : Set (VolumePolynomials.Space 3)) := by
  rw [cubicTuple, coe_mapBody]
  apply IsFiniteHull.smul
  apply IsFiniteHull.linear_image _ coordinateEquiv.symm.toContinuousLinearMap.toLinearMap
  fin_cases i
  · exact ha.linear_image embedXY.toLinearMap
  · exact hb.linear_image embedYZ.toLinearMap
  · exact hb.linear_image embedXZ.toLinearMap

private theorem small_parameter (N : ℕ) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1 / 18 ∧
      N < lowerConstant / 324 * Real.log (1 / (q : ℝ)) := by
  let c := lowerConstant / 324
  have hc : 0 < c := div_pos lowerConstant_pos (by norm_num)
  obtain ⟨q, hq, h⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (1 / 18) (Real.exp (-(N / c))) by positivity)
  have hl := Real.log_lt_log hq (lt_min_iff.mp h).2
  rw [Real.log_exp] at hl
  refine ⟨q, hq, (lt_min_iff.mp h).1.le, ?_⟩
  rw [one_div, Real.log_inv, mul_comm, ← div_lt_iff₀ hc]
  exact lt_neg.mpr hl

/-- §6, opening paragraph. There are rational ternary cubics with polygonal
realizations for which each polygon, in every realization, has more than N
vertices. All three bodies necessarily have affine dimension two. -/
theorem unbounded_sides (N : ℕ) :
    ∃ c : MultiIndex 3 3 → ℚ,
      (∃ K, Realizes K (fun α => (c α : ℝ)) ∧
        ∀ i, IsFiniteHull (K i : Set (VolumePolynomials.Space 3))) ∧
      ∀ L, Realizes L (fun α => (c α : ℝ)) → ∀ i, affineDimension (L i) = 2 ∧
        (IsFiniteHull (L i : Set (VolumePolynomials.Space 3)) →
          N < ((L i : Set (VolumePolynomials.Space 3)).extremePoints ℝ).ncard) := by
  obtain ⟨q, hq, hs, hl⟩ := small_parameter N
  let n := cutLength q
  let m := copies false
  let p := amplitudeSq n q m
  let u := 2 + cutGain n 2 p m
  let b := cutCoefficient n 2 p m
  have hrat (α : MultiIndex 3 3) : ∃ t : ℚ, family 2 u b α = t := by
    simpa only [Rat.cast_ofNat, cutFamily, n, p, m, u, b] using geometric_rational 2 q false α
  choose c hc using hrat
  have he : (fun α => (c α : ℝ)) = family 2 u b := funext fun α => (hc α).symm
  obtain ⟨hb, hw, A, B, r, _, hr, h, _⟩ := geometric_witness
    (by norm_num : (1 : ℝ) < 2) hq (by linarith) false
  obtain ⟨ha, hb'⟩ := h rfl
  have hw' : lowerConstant * (q : ℝ) ^ 2 * Real.log (1 / (q : ℝ)) ≤ u - 2 := by
    rw [show u = 2 + cutGain n 2 p m from rfl, add_sub_cancel_left]
    exact hw
  have hlog := Real.log_pos (one_lt_div hq |>.mpr (show (q : ℝ) < 1 by linarith))
  have hu : 2 ≤ u := sub_nonneg.mp
    ((mul_nonneg (mul_nonneg lowerConstant_pos.le (sq_nonneg _)) hlog.le).trans hw')
  refine ⟨c, ?_⟩
  rw [he]
  refine ⟨⟨_, hr, finite_tuple ha.polygon.1 hb'.polygon.1 r⟩, ?_⟩
  intro L hL i
  obtain ⟨hd, hv⟩ := Comparison.spatial_vertices (by norm_num : (1 : ℝ) < 2)
    hu hb hq (by norm_num; linarith) hw' hL i
  rw [show (4 : ℝ) * (1 + 4 * 2 / (2 - 1) ^ 2) ^ 2 = 324 by norm_num] at hv
  exact ⟨hd, fun hf => Nat.cast_lt.mp (hl.trans_le (hv hf))⟩

end Papers.HeineShephard.Arithmetic.Forcing

end

end
