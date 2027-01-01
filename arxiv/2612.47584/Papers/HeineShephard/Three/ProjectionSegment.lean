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

public import Papers.HeineShephard.VolumePolynomial.FirstVariableCoefficient
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients

/-!
# Mixed volumes with a coordinate segment

Extracting the linear coefficient of a coordinate segment removes its
coordinate from every remaining body. This applies to arbitrary tuples,
even if the Minkowski sum has empty interior.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Papers.HeineShephard.VolumePolynomials
open scoped Pointwise

namespace Papers.HeineShephard.Planar.Coordinate

variable {d n : ℕ}

/-- Split off one coordinate as a real factor. -/
def frame (i : Fin (d + 1)) : Space (d + 1) ≃L[ℝ] (ℝ × Space d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).toEquiv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Coordinate projection retaining all coordinates other than `i` in order. -/
def omitAxis (i : Fin (d + 1)) : Space (d + 1) →L[ℝ] Space d :=
  (ContinuousLinearMap.snd ℝ ℝ (Space d)).comp (frame i).toContinuousLinearMap

theorem omitAxis_apply (i : Fin (d + 1)) (x : Space (d + 1)) (j : Fin d) :
    omitAxis i x j = x (i.succAbove j) := rfl

private theorem omit_single (i : Fin (d + 1)) :
    omitAxis i (Pi.single i 1) = 0 := by
  ext j
  simp [omitAxis_apply, Fin.succAbove_ne]

theorem omit_same (i : Fin (d + 1)) :
    mapBody (omitAxis i) (coordinateSegment i) = 0 := by
  rw [coordinateSegment, map_segmentBody, map_zero, omit_single]
  exact ConvexBody.ext (segment_same ℝ 0)

theorem omit_other (i : Fin (d + 1)) (j : Fin d) :
    mapBody (omitAxis i) (coordinateSegment (i.succAbove j)) = coordinateSegment j := by
  rw [coordinateSegment, map_segmentBody, map_zero, coordinateSegment]
  congr 1
  ext k
  simp [omitAxis_apply, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]

private theorem extrude (i : Fin (d + 1)) (L : Body (d + 1)) {s : ℝ} (hs : 0 ≤ s) :
    volume.real ((L : Set (Space (d + 1))) + s • (coordinateSegment i : Set (Space (d + 1)))) =
      volume.real (L : Set (Space (d + 1))) +
        s * volume.real (mapBody (omitAxis i) L : Set (Space d)) := by
  have hp : MeasurePreserving (frame i) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i
  have hv : frame i (Pi.single i 1) = (1, 0) :=
    Prod.ext (by change (Pi.single i 1 : Space (d + 1)) i = 1; simp) (omit_single i)
  rw [coordinateSegment, coe_segmentBody, smul_segment_zero_eq_parameter_image _ hs,
    ProductExtrusion.realVolume_add_origin_segment (frame i) hp L.isCompact L.convex hv hs,
    PlanarExtrusion.projection, image_image]
  rfl

/-- The first-variable coefficient is the entire volume polynomial of the projections. -/
theorem projection_polynomial (i : Fin (d + 1)) (K : Fin n → Body (d + 1)) :
    firstVariableCoefficient (volumePolynomial volume (Fin.cons (coordinateSegment i) K)) =
      volumePolynomial volume (mapBody (omitAxis i) ∘ K) := by
  apply MvPolynomial.funext_set (fun _ => Ioi (0 : ℝ)) (fun _ => Ioi_infinite 0)
  intro t ht
  have h (j) : 0 ≤ t j := (show 0 < t j from ht j (mem_univ j)).le
  let L : Body (d + 1) := ∑ j, t j • K j
  have he : ∑ j, t j • (mapBody (omitAxis i) ∘ K) j = mapBody (omitAxis i) L := by
    change _ = mapBodyHom (omitAxis i) (∑ j, t j • K j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (mapBody_smul _ _ _).symm
  rw [volumePolynomial_eval volume _ t h, he]
  apply eval_firstVariableCoefficient_eq_of_volume_derivative volume _ K t h
  have hd := ((hasDerivAt_id (0 : ℝ)).mul_const
    (volume.real (mapBody (omitAxis i) L : Set (Space d)))).const_add
    (volume.real (L : Set (Space (d + 1))))
  rw [one_mul] at hd
  exact hd.hasDerivWithinAt.congr
    (fun s (hs : s ∈ Ioi (0 : ℝ)) => extrude i L hs.le) (extrude i L le_rfl)

/-- A unit coordinate segment in one slot gives the projected mixed volume
divided by the ambient dimension. -/
theorem mixed_projection (i : Fin (d + 1)) (K : Fin d → Body (d + 1)) :
    (d + 1 : ℝ) * mixedVolume volume (Fin.cons (coordinateSegment i) K) =
      mixedVolume volume (mapBody (omitAxis i) ∘ K) := by
  rw [mixedVolume, ← firstVariableCoefficient_squarefree, projection_polynomial, mixedVolume,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

end Papers.HeineShephard.Planar.Coordinate

end
end
