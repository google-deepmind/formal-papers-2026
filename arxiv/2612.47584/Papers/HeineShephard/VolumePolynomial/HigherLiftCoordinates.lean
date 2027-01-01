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

public import Papers.HeineShephard.VolumePolynomial.BodyNormalization
public import Papers.HeineShephard.VolumePolynomial.CoordinateMixedProjection
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoefficients
public import Papers.HeineShephard.VolumePolynomial.Holonomy
public import Papers.HeineShephard.VolumePolynomial.PlanarNormalization

namespace Papers.HeineShephard

@[expose] public section HolonomyCoordinates
noncomputable section

namespace VolumePolynomials.Holonomy

/-- Real coordinate plane in the three-plane projection cycle. -/
abbrev Plane := ℝ × ℝ

/-- Coordinate form of projection from the xy-plane to the xz-plane along v. -/
def transport01 : Plane ≃L[ℝ] Plane where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

/-- Coordinate form of projection from the xz-plane to the yz-plane along w. -/
def transport12 : Plane ≃L[ℝ] Plane where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd

/-- Coordinate form of projection from the yz-plane to the xy-plane along z. -/
def transport20 : Plane ≃L[ℝ] Plane where
  toFun p := (-p.2, p.1 - (2 / 3 : ℝ) * p.2)
  invFun p := (p.2 - (2 / 3 : ℝ) * p.1, -p.1)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, RingHom.id_apply] <;> ring
  continuous_toFun := continuous_snd.neg.prodMk
    (continuous_fst.sub (continuous_const.mul continuous_snd))
  continuous_invFun := (continuous_snd.sub (continuous_const.mul continuous_fst)).prodMk
    continuous_fst.neg

@[simp] theorem transport01_apply (p : Plane) : transport01 p = (p.1, -p.2) := rfl
@[simp] theorem transport12_apply (p : Plane) : transport12 p = (-p.1, p.2) := rfl
@[simp] theorem transport20_apply (p : Plane) :
    transport20 p = (-p.2, p.1 - (2 / 3 : ℝ) * p.2) := rfl

theorem transport_cycle (p : Plane) :
    transport20 (transport12 (transport01 p)) = returnMap p := by
  ext <;> simp [returnMap]

/-- The unique center that absorbs an affine translation in the return equation.
The determinant is positive for every real parameter, not just the contracting
range used in the cubic lift. -/
def translationCenter (lam : ℝ) (q : Plane) : Plane :=
  (((1 - (2 / 3 : ℝ) * lam) * q.1 + lam * q.2) /
      (1 - (2 / 3 : ℝ) * lam + lam ^ 2),
    (-lam * q.1 + q.2) / (1 - (2 / 3 : ℝ) * lam + lam ^ 2))

theorem translationCenter_equation (lam : ℝ) (q : Plane) :
    translationCenter lam q - lam • returnMap (translationCenter lam q) = q := by
  have hd := ne_of_gt (fixed_translation_determinant_pos lam)
  have hd₃ : (3 - lam * 2 + lam ^ 2 * 3 : ℝ) ≠ 0 := by
    have hpos := fixed_translation_determinant_pos lam
    nlinarith
  ext <;> dsimp [translationCenter, returnMap] <;> field_simp [hd, hd₃] <;>
    ring_nf; field_simp [hd₃]; ring

theorem translationCenter_fixed (lam : ℝ) (q : Plane) :
    translationCenter lam q = q + lam • returnMap (translationCenter lam q) := by
  exact sub_eq_iff_eq_add.mp (translationCenter_equation lam q)

theorem translationCenter_unique (lam : ℝ) (q c : Plane)
    (hc : c - lam • returnMap c = q) : c = translationCenter lam q := by
  have hc₁ := congrArg Prod.fst hc
  have hc₂ := congrArg Prod.snd hc
  have ht := translationCenter_equation lam q
  have ht₁ := congrArg Prod.fst ht
  have ht₂ := congrArg Prod.snd ht
  dsimp [returnMap] at hc₁ hc₂ ht₁ ht₂
  have hd := ne_of_gt (fixed_translation_determinant_pos lam)
  have hx : lam * (c.1 - (translationCenter lam q).1) =
      lam ^ 2 * (c.2 - (translationCenter lam q).2) := by
    calc
      _ = lam * (lam * (c.2 - (translationCenter lam q).2)) := by
        congr 1
        linarith
      _ = _ := by ring
  have hy : (1 - (2 / 3 : ℝ) * lam + lam ^ 2) *
      (c.2 - (translationCenter lam q).2) = 0 := by
    nlinarith
  have hy' := (mul_eq_zero.mp hy).resolve_left hd
  have hcy := sub_eq_zero.mp hy'
  apply Prod.ext
  · rw [hcy] at hc₁
    linarith
  · exact hcy

/-- The final determinant distinguishes the four remaining sign patterns. -/
theorem final_calibration_signs {s t : ℝ} (hs : |s| = 1)
    (ht : |t| = (2 / 3 : ℝ)) (hd : |t - s - 1| = (4 / 3 : ℝ)) :
    s = 1 ∧ t = (2 / 3 : ℝ) := by
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl <;>
    norm_num at hd
  norm_num

/-- Scalar sign calibration at τ = 2/3.

The conclusion supplies two coordinate reflections (the middle coordinate is
fixed) and three independent segment orientations.  The hypotheses are exactly
the absolute coordinates and absolute triple determinant read from the volume
tests.  The finite sign split exhausts all real solutions of those hypotheses.
-/
theorem calibration_signs
    (vy vz wx wy zx zy zz : ℝ)
    (hvy : |vy| = 1) (hvz : |vz| = 1)
    (hwx : |wx| = 1) (hwy : |wy| = 1)
    (hzx : |zx| = 1) (hzy : |zy| = (2 / 3 : ℝ)) (hzz : |zz| = 1)
    (hdet : |-wx * vy * zz + wx * vz * zy - zx * vz * wy| = (4 / 3 : ℝ)) :
    ∃ σ₁ σ₃ rv rw rz : ℝ,
      |σ₁| = 1 ∧ |σ₃| = 1 ∧ |rv| = 1 ∧ |rw| = 1 ∧ |rz| = 1 ∧
      rv * vy = 1 ∧ rv * σ₃ * vz = 1 ∧
      rw * σ₁ * wx = 1 ∧ rw * wy = 1 ∧
      rz * σ₁ * zx = 1 ∧ rz * zy = (2 / 3 : ℝ) ∧ rz * σ₃ * zz = 1 := by
  refine ⟨wx * wy, vy * vz, vy, wy, vy * vz * zz, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hvy with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hvz with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hwx with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hwy with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hzx with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hzy with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hzz with rfl | rfl <;>
    norm_num at hdet
  all_goals norm_num

end VolumePolynomials.Holonomy

end
end HolonomyCoordinates

@[expose] public section ProjectionCoordinates
noncomputable section

open MeasureTheory

namespace VolumePolynomials.Holonomy

/-- Real space with three coordinates for the projection frames. -/
abbrev ThreeSpace := Fin 3 → ℝ

/-- Projection direction (0,1,1) from the xy-plane to the xz-plane. -/
def directionV : ThreeSpace := ![0, 1, 1]
/-- Projection direction (1,1,0) from the xz-plane to the yz-plane. -/
def directionW : ThreeSpace := ![1, 1, 0]
/-- Closing projection direction (1,2/3,1) from the yz-plane to the xy-plane. -/
def directionZ : ThreeSpace := ![1, (2 / 3 : ℝ), 1]

/-- Extract one coordinate, retaining the other two in their original order. -/
def coordinateExtract (i : Fin 3) : ThreeSpace ≃ₗ[ℝ] ℝ × Plane where
  toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).toEquiv.trans
    (Equiv.prodCongr (Equiv.refl ℝ) (finTwoArrowEquiv ℝ))
  map_add' x y := by ext <;> rfl
  map_smul' c x := by ext <;> rfl

@[simp] theorem coordinateExtract_apply (i : Fin 3) (x : ThreeSpace) :
    coordinateExtract i x = (x i, (x (i.succAbove 0), x (i.succAbove 1))) := rfl

theorem coordinateExtract_measurePreserving (i : Fin 3) :
    MeasurePreserving (coordinateExtract i) volume volume := by
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have h₂ : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (@MeasurableEquiv.finTwoArrow ℝ _)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact h₂.comp h₁

/-- A shear that subtracts a fixed multiple of the extracted coordinate. -/
def projectionShear (u : Plane) : (ℝ × Plane) ≃ₗ[ℝ] ℝ × Plane where
  toFun p := (p.1, p.2 - p.1 • u)
  invFun p := (p.1, p.2 + p.1 • u)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

@[simp] theorem projectionShear_apply (u : Plane) (p : ℝ × Plane) :
    projectionShear u p = (p.1, p.2 - p.1 • u) := rfl

/-- Product-measure invariance of the shear follows directly from translation
invariance of each planar fiber.  No determinant convention across different
coordinate types is assumed. -/
theorem projectionShear_measurePreserving (u : Plane) :
    MeasurePreserving (projectionShear u) volume volume := by
  have : Measure.IsAddLeftInvariant (volume : Measure Plane) := by
    change Measure.IsAddLeftInvariant ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  change MeasurePreserving (fun p : ℝ × Plane => (p.1, p.2 - p.1 • u)) volume volume
  simp only [Measure.volume_eq_prod ℝ Plane]
  have hm : Measurable
      (Function.uncurry (fun (t : ℝ) (p : Plane) => -(t • u) + p)) := by
    exact ((continuous_fst.smul continuous_const).neg.add continuous_snd).measurable
  have ht : ∀ᵐ t ∂(volume : Measure ℝ),
      Measure.map (fun p : Plane => -(t • u) + p) volume = volume :=
    Filter.Eventually.of_forall (fun t => map_add_left_eq_self (volume : Measure Plane) (-(t • u)))
  simpa only [id_eq, sub_eq_add_neg, add_comm] using
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product hm ht

/-- Extract the pivot coordinate and shear the two remaining coordinates. -/
def projectionFrame (i : Fin 3) (u : Plane) : ThreeSpace ≃L[ℝ] ℝ × Plane :=
  ((coordinateExtract i).trans (projectionShear u)).toContinuousLinearEquiv

@[simp] theorem projectionFrame_apply (i : Fin 3) (u : Plane) (x : ThreeSpace) :
    projectionFrame i u x =
      (x i, (x (i.succAbove 0), x (i.succAbove 1)) - x i • u) := rfl

theorem projectionFrame_measurePreserving (i : Fin 3) (u : Plane) :
    MeasurePreserving (projectionFrame i u) volume volume :=
  (projectionShear_measurePreserving u).comp (coordinateExtract_measurePreserving i)

theorem transport01_measurePreserving : MeasurePreserving transport01 volume volume := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

theorem transport12_measurePreserving : MeasurePreserving transport12 volume volume := by
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))

@[simp] theorem area_transport01 (A : Set Plane) :
    volume.real (transport01 '' A) = volume.real A := by
  have h := transport01_measurePreserving.measure_preimage_emb
    transport01.toHomeomorph.measurableEmbedding (transport01 '' A)
  rw [Set.preimage_image_eq A transport01.injective] at h
  simpa only [measureReal_def] using congrArg ENNReal.toReal h.symm

@[simp] theorem area_transport12 (A : Set Plane) :
    volume.real (transport12 '' A) = volume.real A := by
  have h := transport12_measurePreserving.measure_preimage_emb
    transport12.toHomeomorph.measurableEmbedding (transport12 '' A)
  rw [Set.preimage_image_eq A transport12.injective] at h
  simpa only [measureReal_def] using congrArg ENNReal.toReal h.symm

/-- Projection frame with pivot coordinate two for direction V. -/
def frameV : ThreeSpace ≃L[ℝ] ℝ × Plane := projectionFrame 2 (0, 1)
/-- Projection frame with pivot coordinate one for direction W. -/
def frameW : ThreeSpace ≃L[ℝ] ℝ × Plane := projectionFrame 1 (1, 0)
/-- Projection frame with pivot coordinate two for direction Z. -/
def frameZ : ThreeSpace ≃L[ℝ] ℝ × Plane := projectionFrame 2 (1, (2 / 3 : ℝ))

@[simp] theorem frameV_apply (x : ThreeSpace) :
    frameV x = (x 2, (x 0, x 1 - x 2)) := by
  simp [frameV, projectionFrame_apply,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide]

@[simp] theorem frameW_apply (x : ThreeSpace) :
    frameW x = (x 1, (x 0 - x 1, x 2)) := by
  simp [frameW, projectionFrame_apply]

@[simp] theorem frameZ_apply (x : ThreeSpace) :
    frameZ x = (x 2, (x 0 - x 2, x 1 - (2 / 3 : ℝ) * x 2)) := by
  simp [frameZ, projectionFrame_apply, mul_comm,
    show (2 : Fin 3).succAbove (1 : Fin 2) = 1 by decide]

theorem frameV_measurePreserving : MeasurePreserving frameV volume volume :=
  projectionFrame_measurePreserving 2 (0, 1)

theorem frameW_measurePreserving : MeasurePreserving frameW volume volume :=
  projectionFrame_measurePreserving 1 (1, 0)

theorem frameZ_measurePreserving : MeasurePreserving frameZ volume volume :=
  projectionFrame_measurePreserving 2 (1, (2 / 3 : ℝ))

theorem frameV_direction : frameV directionV = (1, 0) := by
  norm_num [frameV_apply, directionV]

theorem frameW_direction : frameW directionW = (1, 0) := by
  norm_num [frameW_apply, directionW]

theorem frameZ_direction : frameZ directionZ = (1, 0) := by
  norm_num [frameZ_apply, directionZ]

/-- Planar quotient map along direction V. -/
def projectionV : ThreeSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ Plane).comp frameV.toContinuousLinearMap

/-- Planar quotient map along direction W. -/
def projectionW : ThreeSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ Plane).comp frameW.toContinuousLinearMap

/-- Planar quotient map along direction Z. -/
def projectionZ : ThreeSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ Plane).comp frameZ.toContinuousLinearMap

@[simp] theorem projectionV_apply (x : ThreeSpace) :
    projectionV x = (x 0, x 1 - x 2) := by simp [projectionV]

@[simp] theorem projectionW_apply (x : ThreeSpace) :
    projectionW x = (x 0 - x 1, x 2) := by simp [projectionW]

@[simp] theorem projectionZ_apply (x : ThreeSpace) :
    projectionZ x = (x 0 - x 2, x 1 - (2 / 3 : ℝ) * x 2) := by simp [projectionZ]

/-- Embed planar coordinates in the xy-plane of three-space. -/
def embedXY : Plane →L[ℝ] ThreeSpace where
  toFun p := ![p.1, p.2, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  cont := by apply continuous_pi; intro i; fin_cases i <;> fun_prop

/-- Embed planar coordinates in the xz-plane of three-space. -/
def embedXZ : Plane →L[ℝ] ThreeSpace where
  toFun p := ![p.1, 0, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  cont := by apply continuous_pi; intro i; fin_cases i <;> fun_prop

/-- Embed planar coordinates in the yz-plane of three-space. -/
def embedYZ : Plane →L[ℝ] ThreeSpace where
  toFun p := ![0, p.1, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  cont := by apply continuous_pi; intro i; fin_cases i <;> fun_prop

theorem projectionV_embedXY (p : Plane) : projectionV (embedXY p) = p := by
  simp [embedXY]

theorem projectionV_embedXZ (p : Plane) :
    projectionV (embedXZ p) = transport01 p := by simp [embedXZ]

theorem projectionW_embedXZ (p : Plane) : projectionW (embedXZ p) = p := by
  simp [embedXZ]

theorem projectionW_embedYZ (p : Plane) :
    projectionW (embedYZ p) = transport12 p := by simp [embedYZ]

theorem projectionZ_embedXY (p : Plane) : projectionZ (embedXY p) = p := by
  simp [embedXY]

theorem projectionZ_embedYZ (p : Plane) :
    projectionZ (embedYZ p) = transport20 p := by simp [embedYZ]

theorem embedXY_injective : Function.Injective embedXY := by
  intro p q h
  simpa only [projectionV_embedXY] using congrArg projectionV h

theorem embedXZ_injective : Function.Injective embedXZ := by
  intro p q h
  simpa only [projectionW_embedXZ] using congrArg projectionW h

theorem embedYZ_injective : Function.Injective embedYZ := by
  intro p q h
  apply transport12.injective
  simpa only [projectionW_embedYZ] using congrArg projectionW h

theorem range_embedXY : Set.range embedXY = {x : ThreeSpace | x 2 = 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    simp [embedXY]
  · intro hx
    refine ⟨(x 0, x 1), ?_⟩
    ext i
    fin_cases i <;> simp_all [embedXY]

theorem range_embedXZ : Set.range embedXZ = {x : ThreeSpace | x 1 = 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    simp [embedXZ]
  · intro hx
    refine ⟨(x 0, x 2), ?_⟩
    ext i
    fin_cases i <;> simp_all [embedXZ]

theorem range_embedYZ : Set.range embedYZ = {x : ThreeSpace | x 0 = 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    simp [embedYZ]
  · intro hx
    refine ⟨(x 1, x 2), ?_⟩
    ext i
    fin_cases i <;> simp_all [embedYZ]

end VolumePolynomials.Holonomy

end
end ProjectionCoordinates

@[expose] public section PlanarCubicVolume

noncomputable section

/-! The complete seven-term volume polynomial in the coordinate planes,
and the converse direction for the cubic slice with a common dilation. -/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges

theorem repeated_XY_XY_YZ (A B : ConvexBody Plane) :
    3 * mixed3 (mapBody embedXY A) (mapBody embedXY A) (mapBody embedYZ B) =
      volume.real (A : Set Plane) * height B := by
  let A' := mapBody embedXY A
  let B' := mapBody embedYZ B
  have h := cubic_volume_expansion B' A' (by norm_num : (0 : ℝ) ≤ 1)
  have hv := volume_XY_YZ A B
  have hr := repeated_XY_YZ A B
  rw [show volume.real (A' : Set Space) = 0 from volume_embedXY A,
    show volume.real (B' : Set Space) = 0 from volume_embedYZ B] at h
  simp only [ConvexBody.coe_add, one_smul, one_pow,
    mul_one, mul_zero, add_zero, zero_add] at h
  have hBAA : mixed3 B' A' A' = mixed3 A' A' B' := by
    rw [mixed3_swap_first B' A' A', mixed3_swap_last A' B' A']
  have hBBA : mixed3 B' B' A' = mixed3 A' B' B' := by
    rw [mixed3_swap_last B' B' A', mixed3_swap_first B' A' B']
  rw [hBAA, hBBA] at h
  change volume.real (A' + B' : Set Space) = _ at hv
  change 3 * mixed3 A' B' B' = _ at hr
  change 3 * mixed3 A' A' B' = _
  linarith

theorem repeated_XY_XY_XZ (A C : ConvexBody Plane) :
    3 * mixed3 (mapBody embedXY A) (mapBody embedXY A) (mapBody embedXZ C) =
      volume.real (A : Set Plane) * height C := by
  let A' := mapBody embedXY A
  let C' := mapBody embedXZ C
  have h := cubic_volume_expansion C' A' (by norm_num : (0 : ℝ) ≤ 1)
  have hv := volume_XY_XZ A C
  have hr := repeated_XY_XZ A C
  rw [show volume.real (A' : Set Space) = 0 from volume_embedXY A,
    show volume.real (C' : Set Space) = 0 from volume_embedXZ C] at h
  simp only [ConvexBody.coe_add, one_smul, one_pow,
    mul_one, mul_zero, add_zero, zero_add] at h
  have hCAA : mixed3 C' A' A' = mixed3 A' A' C' := by
    rw [mixed3_swap_first C' A' A', mixed3_swap_last A' C' A']
  have hCCA : mixed3 C' C' A' = mixed3 A' C' C' := by
    rw [mixed3_swap_last C' C' A', mixed3_swap_first C' A' C']
  rw [hCAA, hCCA] at h
  change volume.real (A' + C' : Set Space) = _ at hv
  change 3 * mixed3 A' C' C' = _ at hr
  change 3 * mixed3 A' A' C' = _
  linarith

theorem reframeX_YZ (B : ConvexBody Plane) :
    mapBody reframeX.toContinuousLinearMap (mapBody embedYZ B) = mapBody embedXY B := by
  apply ConvexBody.ext
  simp only [coe_mapBody, Set.image_image]
  rfl

theorem reframeX_XZ (C : ConvexBody Plane) :
    mapBody reframeX.toContinuousLinearMap (mapBody embedXZ C) = mapBody embedYZ (swapBody C) := by
  apply ConvexBody.ext
  simp only [swapBody, coe_mapBody, Set.image_image]
  rfl

theorem swapBody_height (C : ConvexBody Plane) : height (swapBody C) = width C := by
  change volume.real (PlanarExtrusion.projection (swapBody C : Set Plane)) = width C
  rw [swapBody_projection]
  rfl

theorem repeated_YZ_YZ_XZ (B C : ConvexBody Plane) :
    3 * mixed3 (mapBody embedYZ B) (mapBody embedYZ B) (mapBody embedXZ C) =
      volume.real (B : Set Plane) * width C := by
  have h := mixed3_map_measurePreserving reframeX reframeX_measurePreserving
    (mapBody embedYZ B) (mapBody embedYZ B) (mapBody embedXZ C)
  rw [reframeX_YZ, reframeX_XZ] at h
  rw [← h, repeated_XY_XY_YZ, swapBody_height]

theorem repeated_YZ_XZ_XZ (B C : ConvexBody Plane) :
    3 * mixed3 (mapBody embedYZ B) (mapBody embedXZ C) (mapBody embedXZ C) =
      volume.real (C : Set Plane) * width B := by
  have h := mixed3_map_measurePreserving reframeX reframeX_measurePreserving
    (mapBody embedYZ B) (mapBody embedXZ C) (mapBody embedXZ C)
  rw [reframeX_YZ, reframeX_XZ] at h
  rw [← h, repeated_XY_YZ, swapBody_area]

/-- Volume of the weighted sum of the three coordinate-plane images. -/
def coordinateVolume (A B C : ConvexBody Plane) (t : Fin 3 → ℝ) : ℝ :=
  volume.real (t 0 • mapBody embedXY A + t 1 • mapBody embedYZ B +
    t 2 • mapBody embedXZ C : Set Space)

/-- Every coefficient is expressed in literal area, width, or mixed volume. -/
theorem coordinate_volume_formula (A B C : ConvexBody Plane)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    coordinateVolume A B C t =
      t 0 ^ 2 * t 1 * (volume.real (A : Set Plane) * height B) +
      t 0 ^ 2 * t 2 * (volume.real (A : Set Plane) * height C) +
      t 0 * t 1 ^ 2 * (volume.real (B : Set Plane) * width A) +
      t 1 ^ 2 * t 2 * (volume.real (B : Set Plane) * width C) +
      t 0 * t 2 ^ 2 * (volume.real (C : Set Plane) * height A) +
      t 1 * t 2 ^ 2 * (volume.real (C : Set Plane) * width B) +
      t 0 * t 1 * t 2 * (6 * triple A B C) := by
  have h := trivariate_volume_formula_planar volume space_finrank
    (mapBody embedXY A) (mapBody embedYZ B) (mapBody embedXZ C)
    (volume_embedXY A) (volume_embedYZ B) (volume_embedXZ C) (ht 0) (ht 1) (ht 2)
  have hBAA : mixed3 (mapBody embedYZ B) (mapBody embedYZ B) (mapBody embedXY A) =
      mixed3 (mapBody embedXY A) (mapBody embedYZ B) (mapBody embedYZ B) := by
    rw [mixed3_swap_last (mapBody embedYZ B) (mapBody embedYZ B) (mapBody embedXY A),
      mixed3_swap_first (mapBody embedYZ B) (mapBody embedXY A)]
  have hCAA : mixed3 (mapBody embedXZ C) (mapBody embedXZ C) (mapBody embedXY A) =
      mixed3 (mapBody embedXY A) (mapBody embedXZ C) (mapBody embedXZ C) := by
    rw [mixed3_swap_last (mapBody embedXZ C) (mapBody embedXZ C) (mapBody embedXY A),
      mixed3_swap_first (mapBody embedXZ C) (mapBody embedXY A)]
  have hCCB : mixed3 (mapBody embedXZ C) (mapBody embedXZ C) (mapBody embedYZ B) =
      mixed3 (mapBody embedYZ B) (mapBody embedXZ C) (mapBody embedXZ C) := by
    rw [mixed3_swap_last (mapBody embedXZ C) (mapBody embedXZ C) (mapBody embedYZ B),
      mixed3_swap_first (mapBody embedXZ C) (mapBody embedYZ B)]
  change coordinateVolume A B C t = _ at h
  change mixed3 _ _ _ = _ at hBAA hCAA hCCB
  simp only [show mixedVolume3 (volume : Measure Space) = mixed3 from rfl] at h
  rw [hBAA, hCAA, hCCB] at h
  rw [h]
  have h1 := repeated_XY_XY_YZ A B
  have h2 := repeated_XY_XY_XZ A C
  have h3 := repeated_XY_YZ A B
  have h4 := repeated_YZ_YZ_XZ B C
  have h5 := repeated_XY_XZ A C
  have h6 := repeated_YZ_XZ_XZ B C
  dsimp only [triple]
  linear_combination t 0 ^ 2 * t 1 * h1 + t 0 ^ 2 * t 2 * h2 +
    t 0 * t 1 ^ 2 * h3 + t 1 ^ 2 * t 2 * h4 +
    t 0 * t 2 ^ 2 * h5 + t 1 * t 2 ^ 2 * h6

/-- Identify three-coordinate functions with the product model of the interaction space. -/
def coordinateEquiv : VolumePolynomials.Space 3 ≃L[ℝ] Space :=
  (Holonomy.coordinateExtract 0).toContinuousLinearEquiv

theorem coordinateEquiv_measurePreserving : MeasurePreserving coordinateEquiv :=
  Holonomy.coordinateExtract_measurePreserving 0

/-- Three bodies embedded respectively in the xy-, yz- and xz-planes, in standard coordinates. -/
def cubicTuple (A B C : ConvexBody Plane) : Fin 3 → Body 3 :=
  fun i => mapBody coordinateEquiv.symm.toContinuousLinearMap
    (![mapBody embedXY A, mapBody embedYZ B, mapBody embedXZ C] i)

theorem volumeFunction_cubicTuple (A B C : ConvexBody Plane)
    (t : Fin 3 → ℝ) :
    volumeFunction (cubicTuple A B C) t = coordinateVolume A B C t := by
  have hsum : weightedSum (cubicTuple A B C) t =
      mapBody coordinateEquiv.symm.toContinuousLinearMap
        (t 0 • mapBody embedXY A + t 1 • mapBody embedYZ B + t 2 • mapBody embedXZ C) := by
    simp only [weightedSum, cubicTuple, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mapBody_add, mapBody_smul]
  rw [volumeFunction, hsum]
  exact measureReal_image_measurePreserving volume volume coordinateEquiv.symm
    (MeasurePreserving.symm coordinateEquiv.toHomeomorph.toMeasurableEquiv
      coordinateEquiv_measurePreserving) _

theorem normalized_coordinate_volume {α s z : ℝ} (D : NormalizedPlanarData α s z)
    (harea : volume.real (D.A : Set Plane) = α * D.T)
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    coordinateVolume D.A D.B D.C t = D.T / 3 * CubicSlice.value α s z t := by
  rw [coordinate_volume_formula _ _ _ t ht, harea, D.B_area, D.C_area,
    D.A_width, D.A_height, D.B_width, D.B_height, D.C_width, D.C_height, D.triple_value]
  dsimp only [CubicSlice.value]
  ring

theorem normalized_cubic_realizes {α s z : ℝ} (D : NormalizedPlanarData α s z)
    (harea : volume.real (D.A : Set Plane) = α * D.T) :
    Realizes (cubicTuple D.A D.B D.C) ((D.T / 3) • CubicSlice.coefficients α s z) := by
  intro t ht
  rw [evaluate_smul, CubicSlice.evaluate_coefficients, volumeFunction_cubicTuple,
    normalized_coordinate_volume D harea t ht]

/-- Common cubic dilation with third power equal to 3/T. -/
def cubicDilation {α s z : ℝ} (D : NormalizedPlanarData α s z) : ℝ :=
  (3 / D.T) ^ ((3 : ℝ)⁻¹)

theorem normalized_mem_volumeLocus {α s z : ℝ} (D : NormalizedPlanarData α s z)
    (harea : volume.real (D.A : Set Plane) = α * D.T) :
    CubicSlice.coefficients α s z ∈ VolumeLocus 3 3 := by
  have hbase : 0 ≤ 3 / D.T := (div_pos (by norm_num) D.T_pos).le
  have hr : 0 ≤ cubicDilation D := Real.rpow_nonneg hbase _
  have hp : cubicDilation D ^ 3 = 3 / D.T :=
    Real.rpow_inv_natCast_pow hbase (by decide)
  have h := (normalized_cubic_realizes D harea).dilate hr
  rw [hp, smul_smul, show 3 / D.T * (D.T / 3) = 1 by field_simp [D.T_pos.ne'], one_smul] at h
  exact ⟨fun i => cubicDilation D • cubicTuple D.A D.B D.C i, h⟩

end VolumePolynomials.PlanarInteraction

end
end PlanarCubicVolume

@[expose] public section HigherLiftCoordinates

noncomputable section

/-!
# From independent planes to the literal planar integral

The first coordinate of the three-dimensional frame is the `z` coordinate.
Dropping that coordinate on the first body's fibers gives an actual compact
convex total set in `Plane × Space k`. Fubini transports the original
volume identity, retaining the positive Haar factor of the plane frame.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.HigherLift

open ConvexFibers FiberVolume PlanarExtrusion

/-- Read the planar fibre coordinates after the frame change and retain the base coordinates. -/
def planarTotalMap (k : ℕ)
    (S : Space 3 ≃L[ℝ] PlanarInteraction.Space) :
    (Space 3 × Space k) →L[ℝ] (Plane × Space k) :=
  ((ContinuousLinearMap.snd ℝ ℝ Plane).comp S.toContinuousLinearMap).prodMap
    (ContinuousLinearMap.id ℝ (Space k))

@[simp] theorem planarTotalMap_apply (k : ℕ)
    (S : Space 3 ≃L[ℝ] PlanarInteraction.Space) (p : Space 3 × Space k) :
    planarTotalMap k S p = ((S p.1).2, p.2) := rfl

/-- Extract the y and z coordinates in the interaction product frame. -/
def extractYZ : PlanarInteraction.Space →L[ℝ] Plane :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
    (ContinuousLinearMap.fst ℝ ℝ Plane)

/-- Extract the x and z coordinates in the interaction product frame. -/
def extractXZ : PlanarInteraction.Space →L[ℝ] Plane :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
    (ContinuousLinearMap.fst ℝ ℝ Plane)

@[simp] theorem extractYZ_apply (p : PlanarInteraction.Space) : extractYZ p = (p.2.2, p.1) := rfl
@[simp] theorem extractXZ_apply (p : PlanarInteraction.Space) : extractXZ p = (p.2.1, p.1) := rfl

theorem projection_planarTotal {k : ℕ}
    (S : Space 3 ≃L[ℝ] PlanarInteraction.Space) (F : ConvexBody (Space 3 × Space k)) :
    projection (mapBody (planarTotalMap k S) F) = projection F := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpy⟩
    exact ⟨p, hp, hpy⟩
  · rintro ⟨p, hp, hpy⟩
    exact ⟨planarTotalMap k S p, ⟨p, hp, rfl⟩, hpy⟩

theorem map_fiberBody_planarTotal {k : ℕ}
    (S : Space 3 ≃L[ℝ] PlanarInteraction.Space) (F : ConvexBody (Space 3 × Space k))
    (hflat : ∀ p ∈ F, (S p.1).1 = 0) {y : Space k} (hy : y ∈ projection F) :
    mapBody S.toContinuousLinearMap (fiberBody F y) =
      mapBody PlanarInteraction.embedXY (fiberBody (mapBody (planarTotalMap k S) F) y) := by
  have hy' : y ∈ projection (mapBody (planarTotalMap k S) F) := by
    rwa [projection_planarTotal]
  apply ConvexBody.ext
  rw [coe_mapBody, coe_mapBody, coe_fiberBody F hy,
    coe_fiberBody (mapBody (planarTotalMap k S) F) hy']
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(S x).2, ?_, ?_⟩
    · exact ⟨(x, y), hx, rfl⟩
    · apply Prod.ext
      · exact (hflat (x, y) hx).symm
      · rfl
  · rintro ⟨x, ⟨⟨p, u⟩, hpu, hmap⟩, rfl⟩
    have hu : u = y := congrArg Prod.snd hmap
    subst u
    refine ⟨p, hpu, ?_⟩
    apply Prod.ext
    · exact hflat (p, y) hpu
    · exact congrArg Prod.fst hmap

theorem map_body_YZ (S : Space 3 ≃L[ℝ] PlanarInteraction.Space)
    (B : Body 3) (hB : ∀ x ∈ B, (S x).2.1 = 0) :
    mapBody S.toContinuousLinearMap B =
      mapBody PlanarInteraction.embedYZ (mapBody (extractYZ.comp S.toContinuousLinearMap) B) := by
  apply ConvexBody.ext
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨extractYZ (S x), ⟨x, hx, rfl⟩, ?_⟩
    apply Prod.ext
    · rfl
    · exact Prod.ext (hB x hx).symm rfl
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    apply Prod.ext
    · rfl
    · exact Prod.ext (hB x hx) rfl

theorem map_body_XZ (S : Space 3 ≃L[ℝ] PlanarInteraction.Space)
    (C : Body 3) (hC : ∀ x ∈ C, (S x).2.2 = 0) :
    mapBody S.toContinuousLinearMap C =
      mapBody PlanarInteraction.embedXZ (mapBody (extractXZ.comp S.toContinuousLinearMap) C) := by
  apply ConvexBody.ext
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨extractXZ (S x), ⟨x, hx, rfl⟩, ?_⟩
    apply Prod.ext
    · rfl
    · exact Prod.ext rfl (hC x hx).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    apply Prod.ext
    · rfl
    · exact Prod.ext rfl (hC x hx)

/-- Coordinate fibres and fixed planar bodies satisfying the integrated cubic-slice identity. -/
structure CoordinateFiberData (k : ℕ) (α s z : ℝ) where
  /-- Fibred body whose slices supply the first planar argument of the cubic slice. -/
  F : ConvexBody (Plane × Space k)
  /-- Second planar body in the fibre integral for the three-parameter slice. -/
  B : ConvexBody Plane
  /-- Third planar body in the fibre integral for the three-parameter slice. -/
  C : ConvexBody Plane
  /-- Positive factor converting the fibre integral to the cubic-slice value. -/
  J : ℝ
  J_pos : 0 < J
  projection_pos : 0 < volume.real (projection F)
  integral_identity : ∀ t : Fin 3 → ℝ, (∀ i, 0 < t i) →
    J * (∫ y in projection F, PlanarInteraction.coordinateVolume (fiberBody F y) B C t) =
      CubicSlice.value (correction k * α) s z t

theorem FiberFrameData.exists_coordinateFiberData {k : ℕ} {α s z : ℝ}
    (D : FiberFrameData k α s z) (htrans : D.P 0 ⊓ D.P 1 ⊓ D.P 2 = ⊥) :
    Nonempty (CoordinateFiberData k α s z) := by
  classical
  obtain ⟨T, hT⟩ := PlaneCoordinates.exists_plane_coordinates
    (by simp [Space] : finrank ℝ (Space 3) = 3) D.P D.planes htrans
  let S : Space 3 ≃L[ℝ] PlanarInteraction.Space := T.trans PlanarInteraction.coordinateEquiv
  have hS0 (x : Space 3) : x ∈ D.P 0 ↔ (S x).1 = 0 := by
    change x ∈ D.P 0 ↔ T x 0 = 0
    exact hT 0 x
  have hS1 (x : Space 3) : x ∈ D.P 1 ↔ (S x).2.1 = 0 := by
    change x ∈ D.P 1 ↔ T x 1 = 0
    exact hT 1 x
  have hS2 (x : Space 3) : x ∈ D.P 2 ↔ (S x).2.2 = 0 := by
    change x ∈ D.P 2 ↔ T x 2 = 0
    exact hT 2 x
  let F := mapBody (planarTotalMap k S) D.F
  let B := mapBody (extractYZ.comp S.toContinuousLinearMap) D.B
  let C := mapBody (extractXZ.comp S.toContinuousLinearMap) D.C
  let j : ℝ := LinearFrame.volumeFactor S
  have hj : 0 < j := by exact_mod_cast LinearFrame.volumeFactor_pos S
  have hflat (p : Space 3 × Space k) (hp : p ∈ D.F) : (S p.1).1 = 0 :=
    (hS0 p.1).mp (D.fibers_in_plane p.2 hp)
  have hB := map_body_YZ S D.B (fun x hx => (hS1 x).mp (D.B_in_plane hx))
  have hC := map_body_XZ S D.C (fun x hx => (hS2 x).mp (D.C_in_plane hx))
  have hproj : projection F = projection D.F := projection_planarTotal S D.F
  refine ⟨⟨F, B, C, D.J * j, mul_pos D.J_pos hj, ?_, ?_⟩⟩
  · rw [hproj]
    exact D.projection_pos
  · intro t ht
    have hvol := D.volume_identity t (fun i => (ht i).le)
    rw [realVolume_scaled_sum_of_pos D.F (t 1 • D.B + t 2 • D.C) (ht 0),
      evaluate_coefficients] at hvol
    have hkdim : finrank ℝ (Space k) = k := by simp [Space]
    rw [hkdim] at hvol
    have hfiber (y : Space k) (hy : y ∈ projection D.F) :
        volume.real (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C) : Set (Space 3)) =
          j * PlanarInteraction.coordinateVolume (fiberBody F y) B C t := by
      have hm := LinearFrame.realVolume_eq_factor_mul_image S
        (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C) : Set (Space 3))
      have hsum : mapBody S.toContinuousLinearMap
          (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C)) =
          t 0 • mapBody PlanarInteraction.embedXY (fiberBody F y) +
            t 1 • mapBody PlanarInteraction.embedYZ B +
              t 2 • mapBody PlanarInteraction.embedXZ C := by
        rw [mapBody_add, mapBody_add, mapBody_smul, mapBody_smul, mapBody_smul,
          map_fiberBody_planarTotal S D.F hflat hy, hB, hC, ← add_assoc]
      have heq := congrArg (fun Q : ConvexBody PlanarInteraction.Space => volume.real
        (Q : Set PlanarInteraction.Space)) hsum
      exact hm.trans (congrArg (fun x : ℝ => j * x) heq)
    have hint : (∫ y in projection D.F, volume.real
        (t 0 • fiberBody D.F y + (t 1 • D.B + t 2 • D.C) : Set (Space 3))) =
        j * (∫ y in projection F, PlanarInteraction.coordinateVolume (fiberBody F y) B C t) := by
      rw [hproj, ← integral_const_mul]
      apply setIntegral_congr_fun (projection_compact D.F).measurableSet
      exact hfiber
    simp only [ConvexBody.coe_add, ConvexBody.coe_smul] at hvol
    rw [hint] at hvol
    apply mul_left_cancel₀ (pow_ne_zero k (ht 0).ne')
    calc
      t 0 ^ k * (D.J * j * _) = D.J * (t 0 ^ k * (j * _)) := by ring
      _ = _ := hvol

end VolumePolynomials.HigherLift

end
end HigherLiftCoordinates

end Papers.HeineShephard
