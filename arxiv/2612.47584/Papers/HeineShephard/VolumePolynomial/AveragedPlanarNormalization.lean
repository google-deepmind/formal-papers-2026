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

public import Papers.HeineShephard.VolumePolynomial.CoordinateMixedProjection
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.HigherLiftCoordinates
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.TripleMinkowskiFunctional

namespace Papers.HeineShephard

@[expose] public section PlanarFiberAverage

noncomputable section

/-! # Minkowski averaging in the literal product coordinates

`Plane` and `Space k` have the sup norm. We transport both factors through
the actual measure-preserving `WithLp 2` equivalences before applying the
inner-product averaging theorem. Thus all areas and uniform averages below
retain their original product-Lebesgue meaning. The zero-dimensional base
is treated separately by its actual Dirac volume.
-/

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials

namespace MinkowskiFunctional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull a Minkowski functional back along the linear image map on convex bodies. -/
def compMapBody (φ : MinkowskiFunctional F) (L : E →L[ℝ] F) :
    MinkowskiFunctional E where
  toFun K := φ (mapBody L K)
  continuous_toFun := φ.continuous_toFun.comp (continuous_mapBody L)
  monotone h := φ.monotone (Set.image_mono h)
  map_add K M := by rw [mapBody_add, φ.map_add]
  map_nonneg_smul r hr K := by rw [mapBody_smul, φ.map_nonneg_smul r hr]

@[simp] theorem comp_mapBody_apply (φ : MinkowskiFunctional F) (L : E →L[ℝ] F)
    (K : ConvexBody E) : φ.compMapBody L K = φ (mapBody L K) := rfl

end MinkowskiFunctional

theorem mapBody_equiv_symm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E ≃L[ℝ] F) (K : ConvexBody E) :
    mapBody T.symm.toContinuousLinearMap (mapBody T.toContinuousLinearMap K) = K := by
  apply ConvexBody.ext
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    have hyx : y = x := by
      change T.symm (T y) = x at hxy
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hxy
    exact hyx ▸ hy
  · intro hx
    exact ⟨T x, ⟨x, hx, rfl⟩, T.symm_apply_apply x⟩

theorem uniformAverage_image_measurePreserving {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
    (T : E ≃L[ℝ] F) (hT : MeasurePreserving T) (Z : Set E) (f : F → ℝ) :
    uniformAverage (T '' Z) f = uniformAverage Z (fun x => f (T x)) := by
  have hmeasure := hT.measure_preimage_emb T.toHomeomorph.measurableEmbedding (T '' Z)
  rw [Set.preimage_image_eq Z T.injective] at hmeasure
  have hreal : volume.real (T '' Z) = volume.real Z :=
    congrArg ENNReal.toReal hmeasure.symm
  rw [uniformAverage, uniformAverage,
    hT.setIntegral_image_emb T.toHomeomorph.measurableEmbedding f Z, hreal]

namespace ConvexFibers

section Equivalences

variable {E E' U U' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup U'] [NormedSpace ℝ U']

theorem projection_map_prodEquiv (T : E ≃L[ℝ] E') (S : U ≃L[ℝ] U')
    (F : ConvexBody (E × U)) :
    projection (mapBody (T.prodCongr S).toContinuousLinearMap F) = S '' projection F := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpy⟩
    exact ⟨p.2, ⟨p, hp, rfl⟩, hpy⟩
  · rintro ⟨u, ⟨p, hp, hpu⟩, huy⟩
    exact ⟨(T p.1, S p.2), ⟨p, hp, rfl⟩, (congrArg S hpu).trans huy⟩

theorem fiberBody_map_prodEquiv (T : E ≃L[ℝ] E') (S : U ≃L[ℝ] U')
    (F : ConvexBody (E × U)) {y : U} (hy : y ∈ projection F) :
    fiberBody (mapBody (T.prodCongr S).toContinuousLinearMap F) (S y) =
      mapBody T.toContinuousLinearMap (fiberBody F y) := by
  have hy' : S y ∈ projection (mapBody (T.prodCongr S).toContinuousLinearMap F) := by
    rw [projection_map_prodEquiv]
    exact Set.mem_image_of_mem S hy
  apply ConvexBody.ext
  rw [coe_fiberBody _ hy', coe_mapBody, coe_fiberBody _ hy]
  ext x
  constructor
  · rintro ⟨⟨u, z⟩, huz, h⟩
    have hzy : z = y := S.injective (congrArg Prod.snd h)
    subst z
    exact ⟨u, huz, congrArg Prod.fst h⟩
  · rintro ⟨u, huy, hux⟩
    exact ⟨(u, y), huy, Prod.ext hux rfl⟩

end Equivalences

end ConvexFibers

namespace PlanarInteraction

open PlanarExtrusion ConvexFibers MinkowskiAverages

/-- The coordinate plane equipped with its Euclidean product norm. -/
abbrev InnerPlane := WithLp 2 Plane
/-- Euclidean realization of the k-dimensional fibre base. -/
abbrev InnerBase (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Continuous linear identification of the coordinate plane with its Euclidean model. -/
def planeToInner : Plane ≃L[ℝ] InnerPlane :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm

/-- Continuous linear identification of the base coordinates with their Euclidean model. -/
def baseToInner (k : ℕ) : VolumePolynomials.Space k ≃L[ℝ] InnerBase k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm

theorem planeToInner_preserving : MeasurePreserving planeToInner :=
  WithLp.volume_preserving_toLp ℝ ℝ

theorem baseToInner_preserving (k : ℕ) : MeasurePreserving (baseToInner k) :=
  PiLp.volume_preserving_toLp (Fin k)

/-- Image of the total fibred body under the Euclidean coordinate identifications. -/
def innerTotal {k : ℕ} (F : ConvexBody (Plane × VolumePolynomials.Space k)) :
    ConvexBody (InnerPlane × InnerBase k) :=
  mapBody (planeToInner.prodCongr (baseToInner k)).toContinuousLinearMap F

theorem innerTotal_projection {k : ℕ} (F : ConvexBody (Plane × VolumePolynomials.Space k)) :
    projection (innerTotal F) = baseToInner k '' projection F :=
  projection_map_prodEquiv planeToInner (baseToInner k) F

theorem innerTotal_fiber {k : ℕ} (F : ConvexBody (Plane × VolumePolynomials.Space k))
    {y : VolumePolynomials.Space k} (hy : y ∈ projection F) :
    fiberBody (innerTotal F) (baseToInner k y) =
      mapBody planeToInner.toContinuousLinearMap (fiberBody F y) :=
  fiberBody_map_prodEquiv planeToInner (baseToInner k) F hy

theorem innerTotal_area {k : ℕ} (F : ConvexBody (Plane × VolumePolynomials.Space k))
    {y : VolumePolynomials.Space k} (hy : y ∈ projection F) :
    volume.real (fiberBody (innerTotal F) (baseToInner k y) : Set InnerPlane) =
      volume.real (fiberBody F y : Set Plane) := by
  rw [innerTotal_fiber F hy]
  exact measureReal_image_measurePreserving volume volume planeToInner
    planeToInner_preserving _

theorem fiber_functional_integrable {k : ℕ}
    (F : ConvexBody (Plane × VolumePolynomials.Space k)) (φ : MinkowskiFunctional Plane) :
    IntegrableOn (fun y => φ (fiberBody F y)) (projection F) := by
  obtain ⟨R, hR⟩ := fibers_uniformly_bounded (innerTotal F)
  let ψ := φ.compMapBody planeToInner.symm.toContinuousLinearMap
  have h := functional_fiber_integrable (projection_compact (innerTotal F))
    (fiberBody_concave (innerTotal F)) hR ψ
  rw [innerTotal_projection] at h
  have hi := ((baseToInner_preserving k).integrableOn_image
    (baseToInner k).toHomeomorph.measurableEmbedding).mp h
  apply hi.congr_fun _ (projection_compact F).measurableSet
  intro y hy
  change φ (mapBody planeToInner.symm.toContinuousLinearMap
    (fiberBody (innerTotal F) (baseToInner k y))) = φ (fiberBody F y)
  rw [innerTotal_fiber F hy, mapBody_equiv_symm]

theorem projection_zero_base (F : ConvexBody (Plane × VolumePolynomials.Space 0)) :
    projection F = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨p, hp⟩ := F.nonempty
  refine ⟨p, hp, ?_⟩
  funext i
  exact Fin.elim0 i

theorem uniformAverage_zero_base (F : ConvexBody (Plane × VolumePolynomials.Space 0))
    (f : VolumePolynomials.Space 0 → ℝ) : uniformAverage (projection F) f = f 0 := by
  rw [projection_zero_base, uniformAverage, Measure.restrict_univ,
    Measure.volume_pi_eq_dirac (0 : VolumePolynomials.Space 0)]
  simp only [integral_dirac, measureReal_def, Measure.dirac_apply_of_mem (Set.mem_univ _),
    ENNReal.toReal_one, div_one]

/-- Averaging in the literal coordinate spaces, including the exact
zero-dimensional case. The base dimension is unrestricted. -/
theorem planar_average_coordinates (k : ℕ)
    (F : ConvexBody (Plane × VolumePolynomials.Space k))
    (hvol : 0 < volume.real (projection F)) :
    ∃ A : ConvexBody Plane,
      (∀ φ : MinkowskiFunctional Plane,
        φ A = uniformAverage (projection F) (fun y => φ (fiberBody F y))) ∧
      uniformAverage (projection F) (fun y => volume.real (fiberBody F y : Set Plane)) /
        berwaldConstant k ≤ volume.real (A : Set Plane) ∧
      (k = 0 → volume.real (A : Set Plane) =
        uniformAverage (projection F) (fun y => volume.real (fiberBody F y : Set Plane))) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨fiberBody F 0, ?_, ?_, ?_⟩
    · intro φ
      rw [uniformAverage_zero_base]
    · rw [uniformAverage_zero_base]
      norm_num [berwaldConstant]
    · intro _
      rw [uniformAverage_zero_base]
  have hbase : 0 < finrank ℝ (InnerBase k) := by
    simpa only [InnerBase, finrank_euclideanSpace, Fintype.card_fin] using Nat.pos_of_ne_zero hk
  have hdim : finrank ℝ InnerPlane = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ Plane).finrank_eq]
    exact PlanarCorner.plane_finrank
  have hvol' : 0 < volume.real (projection (innerTotal F)) := by
    rw [innerTotal_projection,
      measureReal_image_measurePreserving volume volume (baseToInner k) (baseToInner_preserving k)]
    exact hvol
  obtain ⟨A', hA', harea⟩ := planar_average_area hdim hbase (innerTotal F) hvol'
  let A := mapBody planeToInner.symm.toContinuousLinearMap A'
  have hAreaA : volume.real (A : Set Plane) = volume.real (A' : Set InnerPlane) :=
    measureReal_image_measurePreserving volume volume planeToInner.symm
      (MeasurePreserving.symm planeToInner.toHomeomorph.toMeasurableEquiv planeToInner_preserving) _
  have hmean : uniformAverage (projection (innerTotal F))
      (fun y => volume.real (fiberBody (innerTotal F) y : Set InnerPlane)) =
      uniformAverage (projection F) (fun y => volume.real (fiberBody F y : Set Plane)) := by
    rw [innerTotal_projection, uniformAverage_image_measurePreserving
      (baseToInner k) (baseToInner_preserving k)]
    unfold uniformAverage
    congr 1
    apply setIntegral_congr_fun (projection_compact F).measurableSet
    exact fun y hy => innerTotal_area F hy
  refine ⟨A, ?_, ?_, fun he => (hk he).elim⟩
  · intro φ
    have h := hA' (φ.compMapBody planeToInner.symm.toContinuousLinearMap)
    change φ A = uniformAverage (projection (innerTotal F))
      (fun y => φ (mapBody planeToInner.symm.toContinuousLinearMap (fiberBody
        (innerTotal F) y))) at h
    rw [innerTotal_projection, uniformAverage_image_measurePreserving
      (baseToInner k) (baseToInner_preserving k)] at h
    refine h.trans ?_
    unfold uniformAverage
    congr 1
    apply setIntegral_congr_fun (projection_compact F).measurableSet
    intro y hy
    change φ (mapBody planeToInner.symm.toContinuousLinearMap
      (fiberBody (innerTotal F) (baseToInner k y))) = φ (fiberBody F y)
    rw [innerTotal_fiber F hy, mapBody_equiv_symm]
  · rw [hAreaA]
    rw [hmean] at harea
    simpa only [InnerBase, finrank_euclideanSpace, Fintype.card_fin,
      div_eq_mul_inv, mul_comm] using harea

end PlanarInteraction
end VolumePolynomials

end
end PlanarFiberAverage

@[expose] public section AveragedPlanarNormalization

noncomputable section

/-! # Extracting the seven coefficients after actual fiber averaging

The input is the literal Fubini identity furnished by `CoordinateFiberData`.
Every fiber integral is justified. The mean body preserves widths and the
actual triple mixed-volume functional, while Berwald supplies its area
bound. Exact polynomial interpolation then recovers all six repeated
coefficients and the triple coefficient, retaining the common positive
Jacobian times projection-volume factor.
-/

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarCorner PlanarEdges ConvexFibers

/-- Horizontal breadth as a Minkowski functional. -/
def horizontalWidthFunctional : MinkowskiFunctional Plane :=
  MinkowskiFunctional.width (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Vertical breadth as a Minkowski functional. -/
def verticalWidthFunctional : MinkowskiFunctional Plane :=
  MinkowskiFunctional.width (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem horizontalWidthFunctional_apply (A : ConvexBody Plane) :
    horizontalWidthFunctional A = width A := by
  exact (image_length_eq_support A (ContinuousLinearMap.fst ℝ ℝ ℝ)).symm

@[simp] theorem verticalWidthFunctional_apply (A : ConvexBody Plane) :
    verticalWidthFunctional A = height A := by
  exact (image_length_eq_support A (ContinuousLinearMap.snd ℝ ℝ ℝ)).symm

/-- Value of the ternary cubic assembled from its seven mixed monomials. -/
def sevenTermValue (a : Fin 7 → ℝ) (t : Fin 3 → ℝ) : ℝ :=
  t 0 ^ 2 * t 1 * a 0 + t 0 ^ 2 * t 2 * a 1 +
  t 0 * t 1 ^ 2 * a 2 + t 1 ^ 2 * t 2 * a 3 +
  t 0 * t 2 ^ 2 * a 4 + t 1 * t 2 ^ 2 * a 5 + t 0 * t 1 * t 2 * a 6

/-- Exact linear independence of all seven monomials, for arbitrary real
coefficients. The rational interpolation identities are proved in the
kernel; this is a polynomial identity theorem, not a numerical test of a
geometric statement. -/
theorem sevenTermValue_injective {a b : Fin 7 → ℝ}
    (h : ∀ t : Fin 3 → ℝ, (∀ i, 0 < t i) → sevenTermValue a t = sevenTermValue b t) :
    a = b := by
  have h111 := h ![1, 1, 1] (by intro i; fin_cases i <;> norm_num)
  have h112 := h ![1, 1, 2] (by intro i; fin_cases i <;> norm_num)
  have h113 := h ![1, 1, 3] (by intro i; fin_cases i <;> norm_num)
  have h121 := h ![1, 2, 1] (by intro i; fin_cases i <;> norm_num)
  have h122 := h ![1, 2, 2] (by intro i; fin_cases i <;> norm_num)
  have h123 := h ![1, 2, 3] (by intro i; fin_cases i <;> norm_num)
  have h131 := h ![1, 3, 1] (by intro i; fin_cases i <;> norm_num)
  norm_num [sevenTermValue] at h111 h112 h113 h121 h122 h123 h131
  funext i
  fin_cases i
  · change a 0 = b 0
    linear_combination 6 * h111 - 6 * h112 + 2 * h113 -
      (3 / 2) * h121 + (3 / 2) * h122 - (1 / 2) * h123
  · change a 1 = b 1
    linear_combination 2 * h111 + 2 * h112 - h113 -
      (5 / 2) * h121 - h122 + (1 / 2) * h123 + h131
  · change a 2 = b 2
    linear_combination -3 * h111 + 3 * h112 - h113 +
      (3 / 2) * h121 - (3 / 2) * h122 + (1 / 2) * h123
  · change a 3 = b 3
    linear_combination (7 / 2) * h111 - 3 * h112 + h113 -
      (5 / 2) * h121 + (3 / 2) * h122 - (1 / 2) * h123 + (1 / 2) * h131
  · change a 4 = b 4
    linear_combination h111 - 2 * h112 + h113 - (1 / 2) * h121 + h122 - (1 / 2) * h123
  · change a 5 = b 5
    linear_combination -(1 / 2) * h111 + h112 - (1 / 2) * h113 +
      (1 / 2) * h121 - h122 + (1 / 2) * h123
  · change a 6 = b 6
    linear_combination -8 * h111 + 5 * h112 - (3 / 2) * h113 +
      5 * h121 - (1 / 2) * h122 - (3 / 2) * h131

/-- Seven coefficients expressed in terms of planar widths, areas and the averaged fibre data. -/
def averagedCoefficients (A B C : ConvexBody Plane) (τ : ℝ) : Fin 7 → ℝ :=
  ![τ * height B, τ * height C,
    volume.real (B : Set Plane) * width A, volume.real (B : Set Plane) * width C,
    volume.real (C : Set Plane) * height A, volume.real (C : Set Plane) * width B,
    6 * triple A B C]

theorem fiber_area_integrable {k : ℕ}
    (F : ConvexBody (Plane × VolumePolynomials.Space k)) :
    IntegrableOn (fun y => volume.real (fiberBody F y : Set Plane)) (projection F) := by
  apply (FiberVolume.integrable_fiber_realVolume F).integrableOn.congr_fun
    (hs := (projection_compact F).measurableSet)
  intro y hy
  change volume.real (fiberSet F y) = volume.real (fiberBody F y : Set Plane)
  rw [coe_fiberBody F hy]

theorem mean_fiber_area_nonnegative {k : ℕ}
    (F : ConvexBody (Plane × VolumePolynomials.Space k)) :
    0 ≤ uniformAverage (projection F) (fun y => volume.real (fiberBody F y : Set Plane)) := by
  unfold uniformAverage
  exact div_nonneg (integral_nonneg (fun _ => measureReal_nonneg)) measureReal_nonneg

/-- The complete integrated cubic, with its actual mean area. Neither
fiber measurability nor integrability is an extra hypothesis. -/
theorem averaged_coordinate_volume {k : ℕ}
    (F : ConvexBody (Plane × VolumePolynomials.Space k)) (A B C : ConvexBody Plane)
    (hvol : 0 < volume.real (projection F))
    (hA : ∀ φ : MinkowskiFunctional Plane,
      φ A = uniformAverage (projection F) (fun y => φ (fiberBody F y)))
    (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∫ y in projection F, coordinateVolume (fiberBody F y) B C t) =
      volume.real (projection F) * sevenTermValue
        (averagedCoefficients A B C
          (uniformAverage (projection F) (fun y => volume.real
            (fiberBody F y : Set Plane)))) t := by
  let τ := uniformAverage (projection F) (fun y => volume.real (fiberBody F y : Set Plane))
  let a₂ := t 0 ^ 2 * t 1 * height B + t 0 ^ 2 * t 2 * height C
  let aw := t 0 * t 1 ^ 2 * volume.real (B : Set Plane)
  let ah := t 0 * t 2 ^ 2 * volume.real (C : Set Plane)
  let a₀ := t 1 ^ 2 * t 2 * (volume.real (B : Set Plane) * width C) +
    t 1 * t 2 ^ 2 * (volume.real (C : Set Plane) * width B)
  let a₃ := t 0 * t 1 * t 2
  have heval (y : VolumePolynomials.Space k) :
      coordinateVolume (fiberBody F y) B C t =
        a₂ * volume.real (fiberBody F y : Set Plane) +
          aw * width (fiberBody F y) + ah * height (fiberBody F y) +
          a₀ + a₃ * (6 * triple (fiberBody F y) B C) := by
    rw [coordinate_volume_formula _ _ _ t ht]
    dsimp only [a₂, aw, ah, a₀, a₃]
    ring
  have ha := fiber_area_integrable F
  have hw : IntegrableOn (fun y => width (fiberBody F y)) (projection F) := by
    simpa only [horizontalWidthFunctional_apply] using
      fiber_functional_integrable F horizontalWidthFunctional
  have hh : IntegrableOn (fun y => height (fiberBody F y)) (projection F) := by
    simpa only [verticalWidthFunctional_apply] using
      fiber_functional_integrable F verticalWidthFunctional
  have hv : IntegrableOn (fun y => 6 * triple (fiberBody F y) B C) (projection F) :=
    fiber_functional_integrable F (tripleFunctional B C)
  have hc : IntegrableOn (fun _ : VolumePolynomials.Space k => a₀) (projection F) :=
    integrableOn_const (projection_compact F).measure_ne_top
  have hmean (φ : MinkowskiFunctional Plane) :
      (∫ y in projection F, φ (fiberBody F y)) = volume.real (projection F) * φ A := by
    have h := hA φ
    rw [uniformAverage, eq_div_iff hvol.ne'] at h
    exact h.symm.trans (mul_comm _ _)
  have harea : (∫ y in projection F, volume.real (fiberBody F y : Set Plane)) =
      volume.real (projection F) * τ := by
    dsimp only [τ, uniformAverage]
    field_simp [hvol.ne']
  have hwidth : (∫ y in projection F, width (fiberBody F y)) =
      volume.real (projection F) * width A := by
    simpa only [horizontalWidthFunctional_apply] using hmean horizontalWidthFunctional
  have hheight : (∫ y in projection F, height (fiberBody F y)) =
      volume.real (projection F) * height A := by
    simpa only [verticalWidthFunctional_apply] using hmean verticalWidthFunctional
  have htriple : (∫ y in projection F, 6 * triple (fiberBody F y) B C) =
      volume.real (projection F) * (6 * triple A B C) := hmean (tripleFunctional B C)
  calc
    _ = ∫ y in projection F,
        a₂ * volume.real (fiberBody F y : Set Plane) +
          aw * width (fiberBody F y) + ah * height (fiberBody F y) +
          a₀ + a₃ * (6 * triple (fiberBody F y) B C) := by
      apply setIntegral_congr_fun (projection_compact F).measurableSet
      exact fun y _ => heval y
    _ = a₂ * (∫ y in projection F, volume.real (fiberBody F y : Set Plane)) +
        aw * (∫ y in projection F, width (fiberBody F y)) +
        ah * (∫ y in projection F, height (fiberBody F y)) +
        volume.real (projection F) * a₀ +
        a₃ * (∫ y in projection F, 6 * triple (fiberBody F y) B C) := by
      have h12 : IntegrableOn (fun y => a₂ * volume.real (fiberBody F y : Set Plane) +
          aw * width (fiberBody F y)) (projection F) := by
        exact Integrable.fun_add (ha.const_mul a₂) (hw.const_mul aw)
      have h123 : IntegrableOn (fun y => a₂ * volume.real (fiberBody F y : Set Plane) +
          aw * width (fiberBody F y) + ah * height (fiberBody F y)) (projection F) := by
        exact Integrable.fun_add h12 (hh.const_mul ah)
      have h1234 : IntegrableOn (fun y => a₂ * volume.real (fiberBody F y : Set Plane) +
          aw * width (fiberBody F y) + ah * height (fiberBody F y) + a₀) (projection F) := by
        exact Integrable.fun_add h123 hc
      rw [integral_add h1234 (hv.const_mul a₃), integral_add h123 hc,
        integral_add h12 (hh.const_mul ah), integral_add (ha.const_mul a₂) (hw.const_mul aw),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, setIntegral_const]
      rfl
    _ = _ := by
      rw [harea, hwidth, hheight, htriple]
      dsimp only [a₂, aw, ah, a₀, a₃, τ, sevenTermValue, averagedCoefficients, Matrix.cons_val]
      ring

end VolumePolynomials.PlanarInteraction

namespace VolumePolynomials.HigherLift

open PlanarExtrusion PlanarInteraction ConvexFibers

theorem CoordinateFiberData.exists_repeatedCoefficientData {k : ℕ} {α s z : ℝ}
    (D : CoordinateFiberData k α s z) :
    ∃ R : RepeatedCoefficientData α s z (correction k),
      (∀ φ : MinkowskiFunctional Plane,
        φ R.A = uniformAverage (projection D.F) (fun y => φ (fiberBody D.F y))) ∧
      (k = 0 → volume.real (R.A : Set Plane) = R.τ / correction k) := by
  obtain ⟨A, hA, harea, hzero⟩ := planar_average_coordinates k D.F D.projection_pos
  let τ := uniformAverage (projection D.F) (fun y => volume.real (fiberBody D.F y : Set Plane))
  let M := D.J * volume.real (projection D.F)
  have heq : (fun j : Fin 7 => M * averagedCoefficients A D.B D.C τ j) =
      ![3 * (correction k * α), 3 * (correction k * α), 3, 3, 3 * s, 3, 6 * z] := by
    apply sevenTermValue_injective
    intro t ht
    have h := D.integral_identity t ht
    rw [averaged_coordinate_volume D.F A D.B D.C D.projection_pos hA t
      (fun i => (ht i).le)] at h
    calc
      _ = D.J * (volume.real (projection D.F) *
          sevenTermValue (averagedCoefficients A D.B D.C τ) t) := by
        dsimp only [sevenTermValue, M]
        ring
      _ = CubicSlice.value (correction k * α) s z t := h
      _ = _ := by
        dsimp only [CubicSlice.value, sevenTermValue, Matrix.cons_val]
        ring
  have hcoeff (j : Fin 7) := congrFun heq j
  let R : RepeatedCoefficientData α s z (correction k) := {
    A := A
    B := D.B
    C := D.C
    M := M
    τ := τ
    M_pos := mul_pos D.J_pos D.projection_pos
    τ_nonneg := mean_fiber_area_nonnegative D.F
    AAB := by simpa [averagedCoefficients, mul_assoc] using hcoeff 0
    AAC := by simpa [averagedCoefficients, mul_assoc] using hcoeff 1
    BBA := by simpa [averagedCoefficients, mul_assoc] using hcoeff 2
    BBC := by simpa [averagedCoefficients, mul_assoc] using hcoeff 3
    CCA := by simpa [averagedCoefficients, mul_assoc] using hcoeff 4
    CCB := by simpa [averagedCoefficients, mul_assoc] using hcoeff 5
    area_lower := by simpa only [correction, berwaldConstant] using harea
    ABC := by simpa only [averagedCoefficients, Matrix.cons_val] using hcoeff 6 }
  refine ⟨R, hA, ?_⟩
  intro hk
  change volume.real (A : Set Plane) = τ / correction k
  rw [hzero hk]
  subst k
  norm_num [correction, τ]

/-- Repeated-monomial data obtained from averaging the coordinate fibre identities. -/
def CoordinateFiberData.repeatedCoefficientData {k : ℕ} {α s z : ℝ}
    (D : CoordinateFiberData k α s z) : RepeatedCoefficientData α s z (correction k) :=
  Classical.choose D.exists_repeatedCoefficientData

theorem CoordinateFiberData.repeatedCoefficientData_average {k : ℕ} {α s z : ℝ}
    (D : CoordinateFiberData k α s z) (φ : MinkowskiFunctional Plane) :
    φ D.repeatedCoefficientData.A =
      uniformAverage (projection D.F) (fun y => φ (fiberBody D.F y)) :=
  (Classical.choose_spec D.exists_repeatedCoefficientData).1 φ

theorem CoordinateFiberData.repeatedCoefficientData_area_zero {k : ℕ} {α s z : ℝ}
    (D : CoordinateFiberData k α s z) (hk : k = 0) :
    volume.real (D.repeatedCoefficientData.A : Set Plane) =
      D.repeatedCoefficientData.τ / correction k :=
  (Classical.choose_spec D.exists_repeatedCoefficientData).2 hk

/-- Normalized planar data obtained using the positivity of the correction factor. -/
def CoordinateFiberData.normalize {k : ℕ} {α s z : ℝ}
    (D : CoordinateFiberData k α s z) (hα : 0 < α) : NormalizedPlanarData α s z :=
  D.repeatedCoefficientData.normalize hα (by unfold correction; positivity)

theorem CoordinateFiberData.normalize_area_zero {k : ℕ} {α s z : ℝ}
    (D : CoordinateFiberData k α s z) (hα : 0 < α) (hk : k = 0) :
    volume.real ((D.normalize hα).A : Set Plane) = α * (D.normalize hα).T :=
  D.repeatedCoefficientData.normalize_area_eq hα (by unfold correction; positivity)
    (D.repeatedCoefficientData_area_zero hk)

end VolumePolynomials.HigherLift

end
end AveragedPlanarNormalization

end Papers.HeineShephard
