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

public import Papers.HeineShephard.Five.RationalFrame
public import Papers.HeineShephard.VolumePolynomial.CoordinateMixedProjection

/-!
# Cartesian products in the first two and remaining coordinates

The product frame preserves Lebesgue measure. Its second component may
be zero-dimensional.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Comparison.Sharp

open VolumePolynomials PlanarExtrusion PolytopeGeometry Set MeasureTheory
open scoped Pointwise

variable {m : ℕ}

/-- The coordinate splitting used for the prisms of §5.5. -/
def split (m : ℕ) : Space (m + 2) ≃L[ℝ] Plane × Space m :=
  ((splitAxis 0).trans (((LinearEquiv.refl ℝ ℝ).prodCongr (splitAxis 0)).trans
    (LinearEquiv.prodAssoc ℝ ℝ ℝ (Space m)).symm)).toContinuousLinearEquiv

theorem split_preserving (m : ℕ) : MeasurePreserving (split m) volume volume := by
  have ha : MeasurePreserving
      (MeasurableEquiv.prodAssoc : Plane × Space m ≃ᵐ ℝ × (ℝ × Space m)) :=
    volume_preserving_prodAssoc
  have h₁ := splitAxis_preserving (0 : Fin (m + 2))
  have h₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (splitAxis_preserving (0 : Fin (m + 1)))
  exact ha.symm.comp (h₂.comp h₁)

/-- Projection onto the plane. -/
def front (m : ℕ) : Space (m + 2) →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ Plane (Space m)).comp (split m).toContinuousLinearMap

/-- Projection onto the remaining coordinates. -/
def back (m : ℕ) : Space (m + 2) →L[ℝ] Space m :=
  (ContinuousLinearMap.snd ℝ Plane (Space m)).comp (split m).toContinuousLinearMap

@[simp] theorem front_apply (x : Space (m + 2)) : front m x = (x 0, x 1) := by
  change (x 0, x ((0 : Fin (m + 2)).succAbove 0)) = _
  simp

@[simp] theorem back_apply (x : Space (m + 2)) (i : Fin m) :
    back m x i = x i.succ.succ := by
  change x ((0 : Fin (m + 2)).succAbove ((0 : Fin (m + 1)).succAbove i)) = _
  simp

/-- Assemble a point from both projections. -/
def join (x : Plane) (y : Space m) : Space (m + 2) := (split m).symm (x, y)

theorem front_join (x : Plane) (y : Space m) : front m (join x y) = x :=
  congrArg Prod.fst ((split m).apply_symm_apply (x, y))

@[simp] theorem back_join (x : Plane) (y : Space m) : back m (join x y) = y :=
  congrArg Prod.snd ((split m).apply_symm_apply (x, y))

theorem join_projections (x : Space (m + 2)) : join (front m x) (back m x) = x :=
  (split m).symm_apply_apply _

theorem join_add (x y : Plane) (z w : Space m) :
    join (x + y) (z + w) = join x z + join y w := map_add (split m).symm (x, z) (y, w)

theorem join_smul (t : ℝ) (x : Plane) (z : Space m) :
    join (t • x) (t • z) = t • join x z := map_smul (split m).symm t (x, z)

/-- The Cartesian product of a planar body and a body on the remaining axes. -/
def prism (B : ConvexBody Plane) (C : Body m) : Body (m + 2) where
  carrier := (split m).symm '' ((B : Set Plane) ×ˢ (C : Set (Space m)))
  convex' := (B.convex.prod C.convex).linear_image (split m).symm.toLinearEquiv.toLinearMap
  isCompact' := (B.isCompact.prod C.isCompact).image (split m).symm.continuous
  nonempty' := (B.nonempty.prod C.nonempty).image _

theorem mem_prism {B : ConvexBody Plane} {C : Body m} {x : Space (m + 2)} :
    x ∈ prism B C ↔ front m x ∈ B ∧ back m x ∈ C := by
  constructor
  · rintro ⟨⟨b, c⟩, ⟨hb, hc⟩, rfl⟩
    change front m (join b c) ∈ B ∧ back m (join b c) ∈ C
    rw [front_join, back_join]
    exact ⟨hb, hc⟩
  · intro hx
    exact ⟨(front m x, back m x), hx, join_projections x⟩

theorem prism_interior {B : ConvexBody Plane} {C : Body m} (hb : 0 ∈ interior (B : Set Plane))
    (hc : 0 ∈ interior (C : Set (Space m))) :
    0 ∈ interior (prism B C : Set (Space (m + 2))) := by
  change 0 ∈ interior ((split m).symm.toHomeomorph '' ((B : Set Plane) ×ˢ (C : Set (Space m))))
  rw [← Homeomorph.image_interior, interior_prod_eq]
  exact ⟨0, ⟨hb, hc⟩, map_zero (split m).symm⟩

theorem prism_finite {B : ConvexBody Plane} {C : Body m}
    (hb : IsFiniteHull (B : Set Plane)) (hc : IsFiniteHull (C : Set (Space m))) :
    IsFiniteHull (prism B C : Set (Space (m + 2))) := by
  have he : IsFiniteHull ((B : Set Plane) ×ˢ (C : Set (Space m))) := by
    obtain ⟨V, hv, he⟩ := hb
    obtain ⟨W, hw, hf⟩ := hc
    exact ⟨V ×ˢ W, hv.prod hw, by rw [he, hf, convexHull_prod]⟩
  exact he.linear_image (split m).symm.toLinearEquiv.toLinearMap

theorem prism_volume (B : ConvexBody Plane) (C : Body m) :
    bodyVolume (prism B C) = volume.real (B : Set Plane) * bodyVolume C := by
  change volume.real ((split m).symm '' ((B : Set Plane) ×ˢ (C : Set (Space m)))) = _
  have hs : MeasurePreserving (split m).symm volume volume := by
    exact (show MeasurePreserving (split m).toHomeomorph.toMeasurableEquiv volume volume
      from split_preserving m).symm
  rw [measureReal_image_measurePreserving _ _ _ hs, measureReal_def, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul]
  rfl

theorem prism_smul (t : ℝ) (B : ConvexBody Plane) (C : Body m) :
    t • prism B C = prism (t • B) (t • C) := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hb, hc⟩ := mem_prism.mp hy
    exact mem_prism.mpr ⟨⟨_, hb, (map_smul (front m) t y).symm⟩,
      ⟨_, hc, (map_smul (back m) t y).symm⟩⟩
  · rintro ⟨⟨v, w⟩, ⟨⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, rfl⟩
    exact ⟨join b c, ⟨(b, c), ⟨hb, hc⟩, rfl⟩, (join_smul t b c).symm⟩

theorem prism_add (B D : ConvexBody Plane) (C E : Body m) :
    prism B C + prism D E = prism (B + D) (C + E) := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨hb, hc⟩ := mem_prism.mp hy
    obtain ⟨hd, he⟩ := mem_prism.mp hz
    exact mem_prism.mpr ⟨⟨_, hb, _, hd, (map_add (front m) y z).symm⟩,
      ⟨_, hc, _, he, (map_add (back m) y z).symm⟩⟩
  · rintro ⟨⟨v, w⟩, ⟨⟨b, hb, d, hd, rfl⟩, ⟨c, hc, e, he, rfl⟩⟩, rfl⟩
    exact ⟨join b c, ⟨(b, c), ⟨hb, hc⟩, rfl⟩, join d e, ⟨(d, e), ⟨hd, he⟩, rfl⟩,
      (join_add b d c e).symm⟩

end Papers.HeineShephard.Comparison.Sharp

end
