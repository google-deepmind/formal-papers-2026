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

public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PolynomialMergeCoefficient
public import Papers.HeineShephard.VolumePolynomial.RightTrianglePrism

namespace Papers.HeineShephard

@[expose] public section PrismFirstVariation

/-! # Actual roof and floor weights of the right-triangle prism

The two weights are recovered from actual vertical extrusion and translation
invariance. This avoids assuming a surface-measure normalization formula.
-/

noncomputable section
open Set MeasureTheory Matrix Filter
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092
open PolytopeFirstVariation

theorem mixed3_zero_first (B C : ConvexBody Space) : mixed3 0 B C = 0 := by
  simpa only [mixed3, Matrix.vecCons, Fin.update_cons_zero] using
    mixedVolume_zero_arg volume ![B, B, C] 0

theorem mixed3_point_first (v : Space) (B C : ConvexBody Space) : mixed3 (pointBody v) B C = 0 := by
  have h := mixed3_translate (0 : ConvexBody Space) B C v 0 0
  simp only [translateBody_zero] at h
  change mixed3 (pointBody v + 0) B C = _ at h
  simpa only [add_zero, mixed3_zero_first] using h

/-- Unit segment on the real axis of the product of a line with a plane. -/
def verticalUnit : ConvexBody Space where
  carrier := horizontal (E := Plane) 1
  convex' := (convex_Icc (0 : ℝ) 1).prod (convex_singleton (0 : Plane))
  isCompact' := horizontal_compact 1
  nonempty' := ⟨0, ⟨by norm_num, rfl⟩⟩

theorem verticalUnit_support (l : Space →L[ℝ] ℝ) :
    SupportGeometry.support (verticalUnit : Set Space) l = max 0 (l (1, 0)) := by
  have h0 : (0 : Space) ∈ verticalUnit := ⟨by norm_num, rfl⟩
  have h1 : ((1, 0) : Space) ∈ verticalUnit := ⟨by norm_num, rfl⟩
  apply le_antisymm
  · apply SupportGeometry.support_le verticalUnit.nonempty l
    rintro p ⟨hp, hp0⟩
    have hp' : p = p.1 • ((1, 0) : Space) := by
      apply Prod.ext
      · simp
      · simpa using hp0
    rw [hp', map_smul, smul_eq_mul]
    rcases le_total 0 (l (1, 0)) with hl | hl
    · rw [max_eq_right hl]
      nlinarith [hp.2]
    · rw [max_eq_left hl]
      exact mul_nonpos_of_nonneg_of_nonpos hp.1 hl
  · apply max_le
    · simpa using SupportGeometry.le_support verticalUnit.isCompact l h0
    · exact SupportGeometry.le_support verticalUnit.isCompact l h1

theorem smul_verticalUnit {t : ℝ} (ht : 0 ≤ t) :
    ((t • verticalUnit : ConvexBody Space) : Set Space) = horizontal t := by
  by_cases ht0 : t = 0
  · subst t
    ext p
    simp [verticalUnit, horizontal, Prod.ext_iff]
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  ext p
  constructor
  · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
    exact ⟨⟨mul_nonneg ht hq.1, by simpa using mul_le_mul_of_nonneg_left hq.2 ht⟩,
      by
        change t • q.2 = (0 : Plane)
        rw [show q.2 = (0 : Plane) from hq0, smul_zero]⟩
  · rintro ⟨hp, hp0⟩
    refine ⟨(p.1 / t, 0), ⟨⟨div_nonneg hp.1 ht, (div_le_one htp).mpr hp.2⟩, rfl⟩, ?_⟩
    apply Prod.ext
    · change t * (p.1 / t) = p.1
      field_simp [ht0]
    · simpa using hp0.symm

theorem mixed3_verticalUnit (S : ConvexBody Space) :
    3 * mixed3 verticalUnit S S = volume.real (PlanarExtrusion.projection (S : Set Space)) := by
  have hp := mixed3_hasDerivWithinAt_volume verticalUnit S
  have he (t : ℝ) (ht : 0 ≤ t) : volume.real ((S +
    t • verticalUnit : ConvexBody Space) : Set Space) =
      volume.real (S : Set Space) + t *
        volume.real (PlanarExtrusion.projection (S : Set Space)) := by
    change volume.real ((S : Set Space) + ((t • verticalUnit : ConvexBody Space) : Set Space)) = _
    rw [smul_verticalUnit ht]
    exact realVolume_add_horizontal S.isCompact S.convex ht
  have hd : HasDerivWithinAt (fun t : ℝ => volume.real ((S +
    t • verticalUnit : ConvexBody Space) : Set Space))
      (volume.real (PlanarExtrusion.projection (S : Set Space))) (Ioi 0) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const
      (volume.real (PlanarExtrusion.projection (S : Set Space)))).const_add
      (volume.real (S : Set Space))
    simpa only [one_mul] using h.hasDerivWithinAt.congr
      (fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) => he t ht.le) (he 0 le_rfl)
  exact tendsto_nhds_unique
    ((hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hp)
    ((hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hd)

theorem trianglePlaneSum_projection (a b c d : ℝ) :
    PlanarExtrusion.projection (trianglePlaneSum a b c d : Set Space) =
      Icc (min 0 c) (max 0 c) ×ˢ Icc (min 0 a) (max 0 a) := by
  ext p
  constructor
  · rintro ⟨q, ⟨u, ⟨u', hu, rfl⟩, v, ⟨v', hv, rfl⟩, he⟩, hqp⟩
    have hx : v'.1 = p.1 := by
      have hh := congrArg (fun z : Space => z.2.1) he
      have hp := congrArg Prod.fst hqp
      simpa [embedYZ, embedXZ, ← hp] using hh
    have hy : u'.1 = p.2 := by
      have hh := congrArg (fun z : Space => z.2.2) he
      have hp := congrArg Prod.snd hqp
      simpa [embedYZ, embedXZ, ← hp] using hh
    exact ⟨hx ▸ (rightTriangle_bounds c d hv).1, hy ▸ (rightTriangle_bounds a b hu).1⟩
  · intro hp
    refine ⟨(0, p), ?_, rfl⟩
    refine ⟨embedYZ (p.2, 0), ⟨(p.2, 0), rightTriangle_axisX hp.2, rfl⟩,
      embedXZ (p.1, 0), ⟨(p.1, 0), rightTriangle_axisX hp.1, rfl⟩, ?_⟩
    ext <;> simp [embedYZ, embedXZ]

theorem trianglePlaneSum_projection_area (a b c d : ℝ) :
    volume.real (PlanarExtrusion.projection (trianglePlaneSum a b c d : Set Space)) = |a| *
      |c| := by
  rw [trianglePlaneSum_projection, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Icc_of_le min_le_max, Real.volume_real_Icc_of_le min_le_max,
    max_sub_min_eq_abs, max_sub_min_eq_abs]
  ring

/-- Chosen transverse vectors for the six prism supporting functionals. -/
def prismRightInverse (a b c d : ℝ) : Fin 6 → Space :=
  ![(0, (-c / 3, 0)), (0, (2 * c / 3, 0)),
    (0, (0, -a / 3)), (0, (0, 2 * a / 3)),
    (prismHalfHeight b d, 0), (-prismHalfHeight b d, 0)]

theorem prism_normal_unit {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (i : Fin 6) :
    prismNormals a b c d i (prismRightInverse a b c d i) = 1 := by
  have hH := prismHalfHeight_positive (d := d) hb
  fin_cases i <;>
    simp [prismNormals, prismRightInverse, upperPrismNormal, lowerPrismNormal,
      zCoord, xCoord, yCoord, ha, hc, hH.ne'] <;> field_simp [ha, hc, hH.ne']

theorem prismNormals_injective {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : Function.Injective (prismNormals a b c d) := by
  intro i j hij
  have hH := prismHalfHeight_positive (d := d) hb
  have hz := congrArg (fun l : Space →L[ℝ] ℝ => l (1, 0)) hij
  have hx := congrArg (fun l : Space →L[ℝ] ℝ => l (0, (1, 0))) hij
  have hy := congrArg (fun l : Space →L[ℝ] ℝ => l (0, (0, 1))) hij
  fin_cases i <;> fin_cases j
  all_goals first
  | rfl
  | exfalso
    simp [prismNormals, upperPrismNormal, lowerPrismNormal, zCoord, xCoord, yCoord] at hz hx hy
    try field_simp [ha, hc, hH.ne'] at hz
    try field_simp [ha, hc, hH.ne'] at hx
    try field_simp [ha, hc, hH.ne'] at hy
    nlinarith

/-- Canonical facet weight for the indicated prism normal and transverse vector. -/
def prismWeight (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (i : Fin 6) : ℝ :=
  canonicalFacetWeight (prismNormals a b c d) i (prismRightInverse a b c d i)
    (prism_normal_unit ha hb hc i)

theorem prism_first_variation {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (A : ConvexBody Space) :
    3 * mixed3 A (trianglePlaneSum a b c d) (trianglePlaneSum a b c d) =
      ∑ i, prismWeight a b c d ha hb hc i *
        SupportGeometry.support (A : Set Space) (prismNormals a b c d i) := by
  let S := translateBody (-prismCenter a b c d) (trianglePlaneSum a b c d)
  have hbody := prism_halfspace_body ha hb hc hd
  have hcompact : IsCompact (HalfspacePyramids.body (prismNormals a b c d)) := by
    rw [hbody]
    exact S.isCompact
  have hf := PolytopeFirstVariation.first_variation (prismNormals a b c d)
    (prismNormals_injective ha hb hc) hcompact (prismRightInverse a b c d)
    (prism_normal_unit ha hb hc) A.isCompact A.convex A.nonempty
  have hp := mixed3_hasDerivWithinAt_volume A S
  rw [hbody] at hf
  have he := tendsto_nhds_unique
    ((hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hp)
    ((hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hf)
  have ht := mixed3_translate A (trianglePlaneSum a b c d) (trianglePlaneSum a b c d)
    0 (-prismCenter a b c d) (-prismCenter a b c d)
  simp only [translateBody_zero] at ht
  change 3 * mixed3 A S S = _ at he
  rw [ht] at he
  exact he

theorem prism_roof_weights {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    prismWeight a b c d ha hb hc 4 / prismHalfHeight b d = |a| * |c| ∧
      prismWeight a b c d ha hb hc 5 / prismHalfHeight b d = |a| * |c| := by
  have hH := prismHalfHeight_positive (d := d) hb
  have hsegment := prism_first_variation ha hb hc hd verticalUnit
  rw [mixed3_verticalUnit, trianglePlaneSum_projection_area] at hsegment
  have hpoint := prism_first_variation ha hb hc hd (pointBody (1, 0))
  rw [mixed3_point_first, mul_zero] at hpoint
  have hs (l : Space →L[ℝ] ℝ) : SupportGeometry.support (pointBody ((1,
    0) : Space) : Set Space) l = l (1, 0) := by
    simp [SupportGeometry.support, coe_pointBody]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, verticalUnit_support, hs,
    prismNormals, Matrix.cons_val_zero, Matrix.cons_val_succ, upperPrismNormal,
    lowerPrismNormal, smul_apply, add_apply,
    sub_apply, neg_apply, smul_eq_mul,
    zCoord, xCoord, yCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.fst_zero, Prod.snd_zero,
    mul_zero, mul_one, add_zero, sub_zero,
    zero_add, mul_neg_one, max_self, max_eq_right (inv_nonneg.mpr hH.le),
    max_eq_left (neg_nonpos.mpr (inv_nonneg.mpr hH.le))] at hsegment hpoint
  change |a| * |c| = prismWeight a b c d ha hb hc 4 * (prismHalfHeight b d)⁻¹ at hsegment
  change (0 : ℝ) = prismWeight a b c d ha hb hc 4 * (prismHalfHeight b d)⁻¹ +
    prismWeight a b c d ha hb hc 5 * -(prismHalfHeight b d)⁻¹ at hpoint
  constructor <;> simp only [div_eq_mul_inv] <;> linarith

end VolumePolynomials.PlanarInteraction

end
end PrismFirstVariation

@[expose] public section MixedVolumeTransport

/-! # Exact transport of actual mixed volume through measure-preserving frames -/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators NNReal

namespace VolumePolynomials

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  (ν : Measure F) [Measure.IsAddHaarMeasure ν]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
theorem measureReal_image_measurePreserving (T : E ≃L[ℝ] F)
    (hT : MeasurePreserving T μ ν) (S : Set E) : ν.real (T '' S) = μ.real S := by
  have h := hT.measure_preimage_emb T.toHomeomorph.measurableEmbedding (T '' S)
  rw [Set.preimage_image_eq S T.injective] at h
  exact congrArg ENNReal.toReal h.symm

theorem volumePolynomial_map_measurePreserving {n : ℕ}
    (T : E ≃L[ℝ] F) (hT : MeasurePreserving T μ ν) (K : Fin n → ConvexBody E) :
    volumePolynomial ν (fun i => mapBody T.toContinuousLinearMap (K i)) = volumePolynomial μ K := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [volumePolynomial_eval μ K t ht]
  have hsum : (∑ i, t i • mapBody T.toContinuousLinearMap (K i)) =
      mapBody T.toContinuousLinearMap (∑ i, t i • K i) := by
    calc
      _ = ∑ i, mapBody T.toContinuousLinearMap (t i • K i) := by
        exact Finset.sum_congr rfl (fun i _ => (mapBody_smul T.toContinuousLinearMap (t i)
          (K i)).symm)
      _ = _ := (map_sum (mapBodyHom T.toContinuousLinearMap) (fun i => t i • K i) Finset.univ).symm
  rw [hsum]
  exact (measureReal_image_measurePreserving μ ν T hT _).symm

theorem mixedVolume_map_measurePreserving {n : ℕ}
    (T : E ≃L[ℝ] F) (hT : MeasurePreserving T μ ν) (K : Fin n → ConvexBody E) :
    mixedVolume ν (fun i => mapBody T.toContinuousLinearMap (K i)) = mixedVolume μ K := by
  simp only [mixedVolume, volumePolynomial_map_measurePreserving μ ν T hT K]

/-- The actual Haar conversion factor; it is positive and is not supplied as
an unverified Jacobian hypothesis. -/
def mixedVolumeFrameFactor (T : E ≃L[ℝ] F) : ℝ≥0 :=
  Measure.addHaarScalarFactor (μ.map T) ν

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem mixedVolumeFrameFactor_pos (T : E ≃L[ℝ] F) :
    0 < mixedVolumeFrameFactor μ ν T :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

omit [FiniteDimensional ℝ E] in
theorem measureReal_eq_frameFactor_mul_image (T : E ≃L[ℝ] F) (S : Set E) :
    μ.real S = (mixedVolumeFrameFactor μ ν T : ℝ) * ν.real (T '' S) := by
  have hm : (μ.map T) (T '' S) = μ S := by
    change (μ.map T.toHomeomorph) (T.toHomeomorph '' S) = μ S
    rw [T.toHomeomorph.measurableEmbedding.map_apply,
      Set.preimage_image_eq S T.toHomeomorph.injective]
  have hs : μ.map T = mixedVolumeFrameFactor μ ν T • ν :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have he := congrArg ENNReal.toReal hm.symm
  rw [hs, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul] at he
  simpa only [ENNReal.coe_toReal, measureReal_def] using he

theorem volumePolynomial_eq_frameFactor_mul {n : ℕ}
    (T : E ≃L[ℝ] F) (K : Fin n → ConvexBody E) :
    volumePolynomial μ K = MvPolynomial.C (mixedVolumeFrameFactor μ ν T : ℝ) *
      volumePolynomial ν (fun i => mapBody T.toContinuousLinearMap (K i)) := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [map_mul, MvPolynomial.eval_C, volumePolynomial_eval ν _ t ht]
  have hsum : (∑ i, t i • mapBody T.toContinuousLinearMap (K i)) =
      mapBody T.toContinuousLinearMap (∑ i, t i • K i) := by
    calc
      _ = ∑ i, mapBody T.toContinuousLinearMap (t i • K i) := by
        exact Finset.sum_congr rfl (fun i _ => (mapBody_smul T.toContinuousLinearMap (t i)
          (K i)).symm)
      _ = _ := (map_sum (mapBodyHom T.toContinuousLinearMap) (fun i => t i • K i) Finset.univ).symm
  rw [hsum]
  exact (measureReal_eq_frameFactor_mul_image μ ν T _).symm

theorem mixedVolume_eq_frameFactor_mul {n : ℕ}
    (T : E ≃L[ℝ] F) (K : Fin n → ConvexBody E) :
    mixedVolume μ K = (mixedVolumeFrameFactor μ ν T : ℝ) *
      mixedVolume ν (fun i => mapBody T.toContinuousLinearMap (K i)) := by
  rw [mixedVolume, volumePolynomial_eq_frameFactor_mul μ ν T K, MvPolynomial.coeff_C_mul,
    mixedVolume]
  ring

theorem volumePolynomial_map_linear {n : ℕ} (L : E →L[ℝ] E) (K : Fin n → ConvexBody E) :
    volumePolynomial μ (fun i => mapBody L (K i)) =
      MvPolynomial.C |LinearMap.det L.toLinearMap| * volumePolynomial μ K := by
  apply volumePolynomial_eq_of_eval
  intro t ht
  rw [map_mul, MvPolynomial.eval_C, volumePolynomial_eval μ K t ht]
  have hsum : (∑ i, t i • mapBody L (K i)) = mapBody L (∑ i, t i • K i) := by
    calc
      _ = ∑ i, mapBody L (t i • K i) := by
        exact Finset.sum_congr rfl (fun i _ => (mapBody_smul L (t i) (K i)).symm)
      _ = _ := (map_sum (mapBodyHom L) (fun i => t i • K i) Finset.univ).symm
  rw [hsum]
  have h := congrArg ENNReal.toReal (Measure.addHaar_image_linearMap μ L.toLinearMap
    ((∑ i, t i • K i : ConvexBody E) : Set E))
  simpa only [coe_mapBody, ContinuousLinearMap.coe_coe, measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] using h.symm

/-- Full determinant transport, including singular linear maps. -/
theorem mixedVolume_map_linear {n : ℕ} (L : E →L[ℝ] E) (K : Fin n → ConvexBody E) :
    mixedVolume μ (fun i => mapBody L (K i)) =
      |LinearMap.det L.toLinearMap| * mixedVolume μ K := by
  rw [mixedVolume, volumePolynomial_map_linear μ L K, MvPolynomial.coeff_C_mul, mixedVolume]
  ring

end VolumePolynomials

end
end MixedVolumeTransport

@[expose] public section CoordinateMixedProjection

/-! # The exact mixed-area formula for a coordinate-segment argument -/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

/-- Linear projection from the prism space to its planar base. -/
def projectBase : Space →L[ℝ] Plane := ContinuousLinearMap.snd ℝ ℝ Plane

/-- Image of the three-dimensional body under projection onto the base. -/
def baseBody (S : ConvexBody Space) : ConvexBody Plane := mapBody projectBase S

theorem mixed3_vertical_projection (B C : ConvexBody Space) :
    6 * mixed3 verticalUnit B C = 2 * mixedArea volume (baseBody B) (baseBody C) := by
  have h := mixed3_verticalUnit (B + C)
  have hB := mixed3_verticalUnit B
  have hC := mixed3_verticalUnit C
  have he (S : ConvexBody Space) : PlanarExtrusion.projection (S : Set Space) =
      (baseBody S : Set Plane) := rfl
  simp only [he] at h hB hC
  have hsum : baseBody (B + C) = baseBody B + baseBody C := mapBody_add projectBase B C
  rw [mixed3_add_middle, mixed3_add_last, mixed3_add_last,
    mixed3_swap_last verticalUnit C B, hsum, area_add volume plane_finrank] at h
  linarith

theorem mixed3_map_measurePreserving (T : Space ≃L[ℝ] Space) (hT : MeasurePreserving T)
    (A B C : ConvexBody Space) :
    mixed3 (mapBody T.toContinuousLinearMap A) (mapBody T.toContinuousLinearMap B)
      (mapBody T.toContinuousLinearMap C) = mixed3 A B C := by
  have he : (fun i : Fin 3 => mapBody T.toContinuousLinearMap (![A, B, C] i)) =
      ![mapBody T.toContinuousLinearMap A, mapBody T.toContinuousLinearMap B,
        mapBody T.toContinuousLinearMap C] := by funext i; fin_cases i <;> rfl
  simpa only [he, mixed3] using mixedVolume_map_measurePreserving volume volume T hT ![A, B, C]

/-- Collapse the horizontal coordinate of the planar body to zero. -/
def verticalProjection (P : ConvexBody Plane) : ConvexBody Plane :=
  mapBody (diagonalLinear 0 1) P

/-- Collapse the vertical coordinate of the planar body to zero. -/
def horizontalProjection (P : ConvexBody Plane) : ConvexBody Plane :=
  mapBody (diagonalLinear 1 0) P

theorem verticalProjection_eq_translate (P : ConvexBody Plane) :
    ∃ v : Plane, verticalProjection P = translateBody v (rightTriangle 0 (height P)) := by
  let J := Prod.snd '' (P : Set Plane)
  have hJ : IsCompact J := P.isCompact.image continuous_snd
  have hJc : Convex ℝ J := P.convex.linear_image (LinearMap.snd ℝ ℝ ℝ)
  have hJn : J.Nonempty := P.nonempty.image Prod.snd
  have hI : J = Icc (sInf J) (sSup J) :=
    eq_Icc_of_connected_compact ⟨hJn, Real.convex_iff_isPreconnected.mp hJc⟩ hJ
  have hle : sInf J ≤ sSup J := csInf_le_csSup hJn hJ.bddBelow hJ.bddAbove
  have hheight : height P = sSup J - sInf J := by
    change volume.real J = _
    calc
      volume.real J = volume.real (Icc (sInf J) (sSup J)) := congrArg volume.real hI
      _ = _ := Real.volume_real_Icc_of_le hle
  refine ⟨(0, sInf J), ConvexBody.ext ?_⟩
  rw [coe_translateBody, rightTriangle_vertical (show 0 ≤ height P from measureReal_nonneg)]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqJ : q.2 ∈ J := ⟨q, hq, rfl⟩
    rw [hI] at hqJ
    refine ⟨(0, q.2 - sInf J), ⟨rfl, ?_⟩, ?_⟩
    · rw [hheight]
      exact ⟨by linarith [hqJ.1], by linarith [hqJ.2]⟩
    · ext <;> simp [diagonalLinear_apply]
  · rintro ⟨q, ⟨hq0, hq⟩, rfl⟩
    change q.1 = 0 at hq0
    have hj : sInf J + q.2 ∈ J := by
      apply (congrArg (fun S : Set ℝ => sInf J + q.2 ∈ S) hI).mpr
      rw [hheight] at hq
      constructor <;> linarith [hq.1, hq.2]
    obtain ⟨r, hr, hre⟩ := hj
    refine ⟨r, hr, ?_⟩
    ext <;> simp [diagonalLinear_apply, hq0, hre]

theorem horizontalProjection_eq_translate (P : ConvexBody Plane) :
    ∃ v : Plane, horizontalProjection P = translateBody v (rightTriangle (width P) 0) := by
  let J := Prod.fst '' (P : Set Plane)
  have hJ : IsCompact J := P.isCompact.image continuous_fst
  have hJc : Convex ℝ J := P.convex.linear_image (LinearMap.fst ℝ ℝ ℝ)
  have hJn : J.Nonempty := P.nonempty.image Prod.fst
  have hI : J = Icc (sInf J) (sSup J) :=
    eq_Icc_of_connected_compact ⟨hJn, Real.convex_iff_isPreconnected.mp hJc⟩ hJ
  have hle : sInf J ≤ sSup J := csInf_le_csSup hJn hJ.bddBelow hJ.bddAbove
  have hwidth : width P = sSup J - sInf J := by
    change volume.real J = _
    calc
      volume.real J = volume.real (Icc (sInf J) (sSup J)) := congrArg volume.real hI
      _ = _ := Real.volume_real_Icc_of_le hle
  refine ⟨(sInf J, 0), ConvexBody.ext ?_⟩
  rw [coe_translateBody, rightTriangle_horizontal (show 0 ≤ width P from measureReal_nonneg)]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqJ : q.1 ∈ J := ⟨q, hq, rfl⟩
    rw [hI] at hqJ
    refine ⟨(q.1 - sInf J, 0), ⟨?_, rfl⟩, ?_⟩
    · rw [hwidth]
      exact ⟨by linarith [hqJ.1], by linarith [hqJ.2]⟩
    · ext <;> simp [diagonalLinear_apply]
  · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
    change q.2 = 0 at hq0
    have hj : sInf J + q.1 ∈ J := by
      apply (congrArg (fun S : Set ℝ => sInf J + q.1 ∈ S) hI).mpr
      rw [hwidth] at hq
      constructor <;> linarith [hq.1, hq.2]
    obtain ⟨r, hr, hre⟩ := hj
    refine ⟨r, hr, ?_⟩
    ext <;> simp [diagonalLinear_apply, hq0, hre]

theorem mixedArea_verticalProjection (A P : ConvexBody Plane) :
    2 * mixedArea volume A (verticalProjection P) = height P * width A := by
  obtain ⟨v, hv⟩ := verticalProjection_eq_translate P
  rw [hv, mixedArea_translate_right]
  exact rightTriangle_axisY_mixedArea A measureReal_nonneg

theorem mixedArea_horizontalProjection (A P : ConvexBody Plane) :
    2 * mixedArea volume A (horizontalProjection P) = width P * height A := by
  obtain ⟨v, hv⟩ := horizontalProjection_eq_translate P
  rw [hv, mixedArea_translate_right]
  exact rightTriangle_axisX_mixedArea A measureReal_nonneg

/-- Lift the first planar coordinate into the line factor with zero base coordinates. -/
def liftVertical : Plane →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : Plane →L[ℝ] Plane)

theorem liftVertical_rightTriangle : mapBody liftVertical (rightTriangle 1 0) = verticalUnit := by
  apply ConvexBody.ext
  rw [coe_mapBody, rightTriangle_horizontal (by norm_num : (0 : ℝ) ≤ 1)]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, rfl⟩
  · intro hp
    refine ⟨(p.1, 0), ⟨hp.1, rfl⟩, ?_⟩
    apply Prod.ext
    · rfl
    · exact hp.2.symm

theorem liftVertical_unitX :
    mapBody liftVertical unitX = translateBody (-(1 / 2), 0) verticalUnit := by
  have h := congrArg (mapBody liftVertical) (rightTriangle_zero_right 1)
  rw [liftVertical_rightTriangle, mapBody_translate] at h
  have hc : liftVertical ((1 / 2 : ℝ) • ((1, 0) : Plane)) = (1 / 2, 0) := by
    ext <;> simp [liftVertical]
  rw [hc] at h
  have h' := congrArg (translateBody (-(1 / 2), 0)) h
  simpa only [translateBody_translate, show ((-(1 / 2), 0) : Space) + (1 / 2, 0) =
    0 by ext <;> norm_num,
    translateBody_zero, show PlanarCorner.segmentBody (1, 0) = unitX from rfl] using h'.symm

theorem mixed3_vertical_centered (B C : ConvexBody Space) :
    6 * mixed3 (mapBody liftVertical unitX) B C =
      2 * mixedArea volume (baseBody B) (baseBody C) := by
  rw [liftVertical_unitX]
  have h := mixed3_translate verticalUnit B C (-(1 / 2), 0) 0 0
  simp only [translateBody_zero] at h
  rw [h]
  exact mixed3_vertical_projection B C

theorem reframeX_unitX : mapBody reframeX.toContinuousLinearMap (mapBody embedXY unitX) =
    mapBody liftVertical unitX := by
  apply ConvexBody.ext
  simp only [coe_mapBody, Set.image_image]
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t • (1, 0), ⟨t, ht, rfl⟩, by ext <;> simp [reframeX, embedXY, liftVertical]⟩
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t • (1, 0), ⟨t, ht, rfl⟩, by ext <;> simp [reframeX, embedXY, liftVertical]⟩

theorem reframeY_unitY : mapBody reframeY.toContinuousLinearMap (mapBody embedXY unitY) =
    mapBody liftVertical unitX := by
  apply ConvexBody.ext
  simp only [coe_mapBody, Set.image_image]
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t • ((1, 0) : Plane), ⟨t, ht, rfl⟩, ?_⟩
    ext <;> simp [reframeY, embedXY, liftVertical]
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t • ((0, 1) : Plane), ⟨t, ht, rfl⟩, ?_⟩
    ext <;> simp [reframeY, embedXY, liftVertical]

theorem base_reframeX_YZ (B : ConvexBody Plane) :
    baseBody (mapBody reframeX.toContinuousLinearMap (mapBody embedYZ B)) = B := by
  apply ConvexBody.ext
  simp only [baseBody, coe_mapBody, Set.image_image]
  change id '' (B : Set Plane) = (B : Set Plane)
  exact Set.image_id _

theorem base_reframeX_XZ (C : ConvexBody Plane) :
    baseBody (mapBody reframeX.toContinuousLinearMap (mapBody embedXZ C)) =
      verticalProjection C := by
  apply ConvexBody.ext
  simp only [baseBody, verticalProjection, coe_mapBody, Set.image_image]
  congr 1
  funext p
  ext <;> simp [projectBase, reframeX, embedXZ, diagonalLinear_apply]

theorem base_reframeY_YZ (B : ConvexBody Plane) :
    baseBody (mapBody reframeY.toContinuousLinearMap (mapBody embedYZ B)) =
      verticalProjection B := by
  apply ConvexBody.ext
  simp only [baseBody, verticalProjection, coe_mapBody, Set.image_image]
  congr 1
  funext p
  ext <;> simp [projectBase, reframeY, embedYZ, diagonalLinear_apply]

theorem base_reframeY_XZ (C : ConvexBody Plane) :
    baseBody (mapBody reframeY.toContinuousLinearMap (mapBody embedXZ C)) = C := by
  apply ConvexBody.ext
  simp only [baseBody, coe_mapBody, Set.image_image]
  change id '' (C : Set Plane) = (C : Set Plane)
  exact Set.image_id _

theorem triple_unitX (B C : ConvexBody Plane) :
    6 * triple unitX B C = width B * height C := by
  have h := mixed3_map_measurePreserving reframeX reframeX_measurePreserving
    (mapBody embedXY unitX) (mapBody embedYZ B) (mapBody embedXZ C)
  rw [reframeX_unitX] at h
  change _ = triple unitX B C at h
  rw [← h, mixed3_vertical_centered, base_reframeX_YZ, base_reframeX_XZ,
    mixedArea_verticalProjection]
  ring

theorem triple_unitY (B C : ConvexBody Plane) :
    6 * triple unitY B C = height B * width C := by
  have h := mixed3_map_measurePreserving reframeY reframeY_measurePreserving
    (mapBody embedXY unitY) (mapBody embedYZ B) (mapBody embedXZ C)
  rw [reframeY_unitY] at h
  change _ = triple unitY B C at h
  rw [← h, mixed3_vertical_centered, base_reframeY_YZ, base_reframeY_XZ,
    mixedArea_symm, mixedArea_verticalProjection]

theorem base_XY (A : ConvexBody Plane) : baseBody (mapBody embedXY A) = A := by
  apply ConvexBody.ext
  simp only [baseBody, coe_mapBody, Set.image_image]
  change id '' (A : Set Plane) = (A : Set Plane)
  exact Set.image_id _

theorem base_YZ (B : ConvexBody Plane) :
    baseBody (mapBody embedYZ B) = verticalProjection (swapBody B) := by
  apply ConvexBody.ext
  simp only [baseBody, verticalProjection, swapBody, coe_mapBody, Set.image_image]
  congr 1
  funext p
  ext <;> simp [projectBase, embedYZ, diagonalLinear_apply]

theorem base_XZ (C : ConvexBody Plane) : baseBody (mapBody embedXZ C) = horizontalProjection C := by
  apply ConvexBody.ext
  simp only [baseBody, horizontalProjection, coe_mapBody, Set.image_image]
  congr 1
  funext p
  ext <;> simp [projectBase, embedXZ, diagonalLinear_apply]

theorem embedYZ_unitY : mapBody embedYZ unitY = mapBody liftVertical unitX := by
  apply ConvexBody.ext
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t • (1, 0), ⟨t, ht, rfl⟩, by ext <;> simp [embedYZ, liftVertical]⟩
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t • (0, 1), ⟨t, ht, rfl⟩, by ext <;> simp [embedYZ, liftVertical]⟩

theorem embedXZ_unitY : mapBody embedXZ unitY = mapBody liftVertical unitX := by
  apply ConvexBody.ext
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t • (1, 0), ⟨t, ht, rfl⟩, by ext <;> simp [embedXZ, liftVertical]⟩
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t • (0, 1), ⟨t, ht, rfl⟩, by ext <;> simp [embedXZ, liftVertical]⟩

theorem triple_middle_unitY (A C : ConvexBody Plane) :
    6 * triple A unitY C = height A * width C := by
  rw [triple, embedYZ_unitY, mixed3_swap_first, mixed3_vertical_centered,
    base_XY, base_XZ, mixedArea_horizontalProjection]
  ring

theorem triple_last_unitY (A B : ConvexBody Plane) :
    6 * triple A B unitY = width A * width B := by
  have hheight : height (swapBody B) = width B := by
    unfold height width swapBody
    simp only [coe_mapBody, Set.image_image]
    rfl
  rw [triple, embedXZ_unitY, mixed3_swap_last, mixed3_swap_first,
    mixed3_vertical_centered, base_XY, base_YZ, mixedArea_verticalProjection, hheight]
  ring

theorem triple_middle_unitX (A C : ConvexBody Plane) :
    6 * triple A unitX C = width A * height C := by
  have hB : mapBody embedYZ unitX = mapBody embedXY unitY := by
    apply ConvexBody.ext
    ext p
    constructor
    · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t • (0, 1), ⟨t, ht, rfl⟩, by ext <;> simp [embedYZ, embedXY]⟩
    · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t • (1, 0), ⟨t, ht, rfl⟩, by ext <;> simp [embedYZ, embedXY]⟩
  have hbase : baseBody (mapBody reframeY.toContinuousLinearMap (mapBody embedXY A)) =
      horizontalProjection A := by
    apply ConvexBody.ext
    simp only [baseBody, horizontalProjection, coe_mapBody, Set.image_image]
    congr 1
    funext p
    ext <;> simp [projectBase, reframeY, embedXY, diagonalLinear_apply]
  have ht := mixed3_map_measurePreserving reframeY reframeY_measurePreserving
    (mapBody embedXY unitY) (mapBody embedXY A) (mapBody embedXZ C)
  rw [reframeY_unitY] at ht
  rw [triple, hB, mixed3_swap_first, ← ht, mixed3_vertical_centered, hbase,
    base_reframeY_XZ, mixedArea_symm, mixedArea_horizontalProjection]

theorem triple_last_unitX (A B : ConvexBody Plane) :
    6 * triple A B unitX = height A * height B := by
  have hC : mapBody embedXZ unitX = mapBody embedXY unitX := by
    apply ConvexBody.ext
    ext p
    constructor
    · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t • (1, 0), ⟨t, ht, rfl⟩, by ext <;> simp [embedXZ, embedXY]⟩
    · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t • (1, 0), ⟨t, ht, rfl⟩, by ext <;> simp [embedXZ, embedXY]⟩
  have hbase' : baseBody (mapBody reframeX.toContinuousLinearMap (mapBody embedXY A)) =
      horizontalProjection (swapBody A) := by
    apply ConvexBody.ext
    simp only [baseBody, horizontalProjection, swapBody, coe_mapBody, Set.image_image]
    congr 1
    funext p
    ext <;> simp [projectBase, reframeX, embedXY, diagonalLinear_apply]
  have hw : width (swapBody A) = height A := by
    unfold width height swapBody
    simp only [coe_mapBody, Set.image_image]
    rfl
  have ht := mixed3_map_measurePreserving reframeX reframeX_measurePreserving
    (mapBody embedXY unitX) (mapBody embedXY A) (mapBody embedYZ B)
  rw [reframeX_unitX] at ht
  rw [triple, hC, mixed3_swap_last, mixed3_swap_first, ← ht,
    mixed3_vertical_centered, hbase', base_reframeX_YZ, mixedArea_symm,
    mixedArea_horizontalProjection, hw]

end VolumePolynomials.PlanarInteraction

end
end CoordinateMixedProjection

end Papers.HeineShephard
