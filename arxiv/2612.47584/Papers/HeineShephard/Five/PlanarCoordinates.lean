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

public import Papers.HeineShephard.Five.Transversality

/-!
# Reframing a nearby triple in the coordinate planes

The changes of frame contribute one common, positive Jacobian.
The result keeps each of the seven observed coefficients separate.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open VolumePolynomials VolumePolynomials.HigherLift VolumePolynomials.PlanarInteraction
open VolumePolynomials.PlanarExtrusion VolumePolynomials.PlanarCorner

/-- The measured coefficients in a coordinate frame of Jacobian `J`. -/
def entries (A B C : ConvexBody Plane) (J : ℝ) : Fin 7 → ℝ :=
  ![J * volume.real (A : Set Plane) * height B, J * volume.real (A : Set Plane) * height C,
    J * volume.real (B : Set Plane) * width A, J * volume.real (B : Set Plane) * width C,
    J * volume.real (C : Set Plane) * height A, J * volume.real (C : Set Plane) * width B,
    J * (6 * triple A B C)]

theorem coordinate_entries (A B C : ConvexBody Plane) (J : ℝ)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    sevenTermValue (entries A B C J) t = J * coordinateVolume A B C t := by
  rw [coordinate_volume_formula A B C t ht]
  simp [sevenTermValue, entries]
  ring

private theorem map_body_XY (S : VolumePolynomials.Space 3 ≃L[ℝ] PlanarInteraction.Space)
    (A : Body 3) (hA : ∀ x ∈ A, (S x).1 = 0) :
    mapBody S.toContinuousLinearMap A = mapBody embedXY
      (mapBody ((ContinuousLinearMap.snd ℝ ℝ Plane).comp S.toContinuousLinearMap) A) := by
  apply ConvexBody.ext
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(S x).2, ⟨x, hx, rfl⟩, Prod.ext (hA x hx).symm rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, Prod.ext (hA x hx) rfl⟩

theorem Planes.coordinate_maps {K : Fin 3 → Body 3} (hp : Planes K)
    (ht : linearHull (K 0) ⊓ linearHull (K 1) ⊓ linearHull (K 2) = ⊥) :
    ∃ (f g k : VolumePolynomials.Space 3 →L[ℝ] Plane) (J : ℝ), 0 < J ∧
      seven K = entries (mapBody f (K 0)) (mapBody g (K 1)) (mapBody k (K 2)) J := by
  obtain ⟨T, hT⟩ := PlaneCoordinates.exists_plane_coordinates
    (by simp [VolumePolynomials.Space] : finrank ℝ (VolumePolynomials.Space 3) = 3)
    (fun i => linearHull (K i)) hp.dim ht
  let S := T.trans coordinateEquiv
  let A := mapBody ((ContinuousLinearMap.snd ℝ ℝ Plane).comp S.toContinuousLinearMap) (K 0)
  let B := mapBody (extractYZ.comp S.toContinuousLinearMap) (K 1)
  let C := mapBody (extractXZ.comp S.toContinuousLinearMap) (K 2)
  have he (i : Fin 3) : ∀ x ∈ K i, T x i = 0 :=
    fun x hx => (hT i x).mp (mem_linearHull hx)
  have ha : mapBody S.toContinuousLinearMap (K 0) = mapBody embedXY A :=
    map_body_XY S (K 0) (he 0)
  have hb : mapBody S.toContinuousLinearMap (K 1) = mapBody embedYZ B :=
    map_body_YZ S (K 1) (he 1)
  have hc : mapBody S.toContinuousLinearMap (K 2) = mapBody embedXZ C :=
    map_body_XZ S (K 2) (he 2)
  refine ⟨(ContinuousLinearMap.snd ℝ ℝ Plane).comp S.toContinuousLinearMap,
    extractYZ.comp S.toContinuousLinearMap, extractXZ.comp S.toContinuousLinearMap,
    LinearFrame.volumeFactor S, ?_, sevenTermValue_injective ?_⟩
  · exact_mod_cast LinearFrame.volumeFactor_pos S
  change ∀ t, (∀ i, 0 < t i) → sevenTermValue (seven K) t =
    sevenTermValue (entries A B C (LinearFrame.volumeFactor S)) t
  intro t ht
  have hn := fun i => (ht i).le
  rw [← hp.expansion t hn, coordinate_entries A B C _ t hn, volumeFunction,
    bodyVolume, LinearFrame.realVolume_eq_factor_mul_image S]
  have hw : mapBody S.toContinuousLinearMap (weightedSum K t) =
      t 0 • mapBody embedXY A + t 1 • mapBody embedYZ B + t 2 • mapBody embedXZ C := by
    simp only [weightedSum, Fin.sum_univ_three, mapBody_add, mapBody_smul, ha, hb, hc]
  change _ * volume.real (mapBody S.toContinuousLinearMap (weightedSum K t)
    : Set PlanarInteraction.Space) = _
  rw [hw]
  rfl

theorem Planes.coordinates {K : Fin 3 → Body 3} (hp : Planes K)
    (ht : linearHull (K 0) ⊓ linearHull (K 1) ⊓ linearHull (K 2) = ⊥) :
    ∃ (A B C : ConvexBody Plane) (J : ℝ), 0 < J ∧ seven K = entries A B C J := by
  obtain ⟨f, g, k, J, hj, he⟩ := hp.coordinate_maps ht
  exact ⟨_, _, _, J, hj, he⟩

theorem approximate_entries {u b η : ℝ} (hu : 2 ≤ u) (hb : 1 / 2 ≤ b) (hs : η ≤ 1 / 100)
    (h : PlanarApproximation u b η) :
    ∃ (A B C : ConvexBody Plane) (J : ℝ), 0 < J ∧ SevenClose (entries A B C J) u b η := by
  obtain ⟨K, hp, hv⟩ := centered_seven h
  obtain ⟨A, B, C, J, hj, he⟩ := hp.coordinates (hp.transverse hv hu hb hs)
  rw [he] at hv
  exact ⟨A, B, C, J, hj, hv⟩

end Comparison

end

end

end Papers.HeineShephard
