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

public import Papers.HeineShephard.Forcing.Equivalence
public import Papers.HeineShephard.Forcing.Prescribed

/-!
# Verifying all four shapes in the ambient space
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory Holonomy

/-- An embedded polygon, with cardinality measured directly in three-space. -/
def SpatialPolygon (N : ℕ) (K : K3) : Prop :=
  affineDimension K = 2 ∧ IsFiniteHull (K : Set P3) ∧
  ((K : Set P3).extremePoints ℝ).ncard = N

/-- A nondegenerate closed segment. -/
def ProperSegment (K : K3) : Prop := ∃ x y : P3, x ≠ y ∧ K = segmentBody x y

/-- The order b, c, s, i of the two plane bodies and the two segments. -/
def FourShapes (N : ℕ) (K : Fin 4 → K3) : Prop :=
  SpatialPolygon N (K 0) ∧ SpatialPolygon N (K 1) ∧ ProperSegment (K 2) ∧ ProperSegment (K 3)

private theorem image_extremes {f : P2 →ᵃ[ℝ] P3} (hi : Function.Injective f) (S : Set P2) :
    (f '' S).extremePoints ℝ = f '' S.extremePoints ℝ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro y hy z hz hs
    apply hi
    refine h (Set.mem_image_of_mem f hy) (Set.mem_image_of_mem f hz) ?_
    rw [← image_openSegment]
    exact Set.mem_image_of_mem f hs
  · rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨Set.mem_image_of_mem f hx, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hs
    rw [← image_openSegment, hi.mem_set_image] at hs
    exact congrArg f (h hy hz hs)

private theorem polygon_dimension {Z : K2} (hz : 0 < area Z) : affineDimension Z = 2 := by
  have ha := Z.convex.interior_nonempty_iff_affineSpan_eq_top.mp
    ((Z.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp (ENNReal.toReal_pos_iff.mp hz).1)
  rw [affineDimension_eq_direction_finrank, ha, AffineSubspace.direction_top]
  simp [P2]

theorem spatial_polygon {N : ℕ} {Z : K2} (hz : 0 < area Z) (hp : Polygon N Z)
    {T : P2 →L[ℝ] P3} (hi : Function.Injective T) (v : P3) :
    SpatialPolygon N (translateBody v (mapBody T Z)) := by
  let f : P2 →ᵃ[ℝ] P3 := ⟨fun x => v + T x, T.toLinearMap, by
    intro x u
    simp [add_left_comm]⟩
  have hf : Function.Injective f := f.linear_injective_iff.mp hi
  have he : (translateBody v (mapBody T Z) : Set P3) = f '' (Z : Set P2) := by
    rw [coe_translateBody]
    exact Set.image_image (v + ·) T (Z : Set P2)
  unfold SpatialPolygon affineDimension
  rw [he, image_extremes hf, Set.ncard_image_of_injective _ hf, ← AffineMap.map_vectorSpan]
  refine ⟨?_, hp.1.affine_image f, hp.2⟩
  rw [← (Submodule.equivMapOfInjective f.linear (f.linear_injective_iff.mpr hf) _).finrank_eq]
  exact polygon_dimension hz

private theorem proper_ref {T : P3 →L[ℝ] P3} (hi : Function.Injective T) (v : P3) (a b : ℝ) :
    ProperSegment (translateBody v (mapBody T (ref a b))) := by
  rw [ref, spoke, map_segmentBody, translate_segmentBody]
  refine ⟨_, _, ?_, rfl⟩
  intro he
  have hx := hi (add_left_cancel he)
  have := congrFun hx 2
  norm_num [refVec] at this

theorem Equivalent.shapes {N : ℕ} {Z : K2} {t q : ℝ} {K : Fin 4 → K3}
    (h : Equivalent K (marked Z t q ∘ coordinates)) (hz : 0 < area Z)
    (hp : Polygon N Z) : FourShapes N K := by
  obtain ⟨T, hd, ht⟩ := h.symm
  have hn : LinearMap.det T.toLinearMap ≠ 0 := by
    intro he
    rw [he, abs_zero] at hd
    exact zero_ne_one hd
  have hi : Function.Injective T := (T.toLinearMap.equivOfDetNeZero hn).injective
  obtain ⟨x, hx⟩ := ht 0
  obtain ⟨y, hy⟩ := ht 1
  obtain ⟨v, hv⟩ := ht 2
  obtain ⟨w, hw⟩ := ht 3
  unfold FourShapes
  rw [hx, hy, hv, hw]
  refine ⟨?_, ?_, proper_ref hi v t q, proper_ref hi w 0 1⟩
  · change SpatialPolygon N (translateBody x (mapBody T (mapBody embedXZ Z)))
    rw [mapBody_comp]
    exact spatial_polygon hz hp (hi.comp embedXZ_injective) x
  · change SpatialPolygon N (translateBody y (mapBody T (mapBody embedXY Z)))
    rw [mapBody_comp]
    exact spatial_polygon hz hp (hi.comp embedXY_injective) y

end Papers.HeineShephard.Arithmetic.Forcing
