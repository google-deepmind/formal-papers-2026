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
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.InteractionGeometryBounds
public import Papers.HeineShephard.VolumePolynomial.SlopeAtomKernel

namespace Papers.HeineShephard

@[expose] public section ThreeDimensionalMixedVolume

/-! # Literal mixed volume in the three coordinate planes

The coordinate order is `(z,(x,y))`; its measure is the actual product Lebesgue
measure. The trilinear laws and first derivative are obtained from the proved
volume polynomial and its normalized coefficients.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators Topology

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

/-- Product model of three-space with the vertical coordinate listed first. -/
abbrev Space := ℝ × Plane

/-- Embed a planar body coordinate in the horizontal xy-plane. -/
def embedXY : Plane →L[ℝ] Space where
  toFun p := (0, p)
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

/-- Embed two planar coordinates as y and z with x zero. -/
def embedYZ : Plane →L[ℝ] Space where
  toFun p := (p.2, (0, p.1))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

/-- Embed two planar coordinates as x and z with y zero. -/
def embedXZ : Plane →L[ℝ] Space where
  toFun p := (p.2, (p.1, 0))
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  cont := by fun_prop

theorem space_finrank : finrank ℝ Space = 3 := by
  simp [Space, Plane, Module.finrank_prod, Module.finrank_self]

/-- Three-dimensional mixed volume for the product Lebesgue measure. -/
def mixed3 (A B C : ConvexBody Space) : ℝ := mixedVolume volume ![A, B, C]

theorem mixed3_swap_first (A B C : ConvexBody Space) : mixed3 A B C = mixed3 B A C := by
  have h := mixedVolume_reindex volume ![A, B, C] (Equiv.swap (0 : Fin 3) 1)
  have he : (fun i => (![A, B, C] : Fin 3 → ConvexBody Space) (Equiv.swap 0 1 i)) =
      ![B, A, C] := by funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [he, mixed3] using h.symm

theorem mixed3_swap_last (A B C : ConvexBody Space) : mixed3 A B C = mixed3 A C B := by
  have h := mixedVolume_reindex volume ![A, B, C] (Equiv.swap (1 : Fin 3) 2)
  have he : (fun i => (![A, B, C] : Fin 3 → ConvexBody Space) (Equiv.swap 1 2 i)) =
      ![A, C, B] := by funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [he, mixed3] using h.symm

theorem mixed3_add_first (A D B C : ConvexBody Space) :
    mixed3 (A + D) B C = mixed3 A B C + mixed3 D B C := by
  simpa only [mixed3, Matrix.vecCons, Fin.update_cons_zero] using
    mixedVolume_add volume ![A, B, C] 0 A D

theorem mixed3_add_middle (A B D C : ConvexBody Space) :
    mixed3 A (B + D) C = mixed3 A B C + mixed3 A D C := by
  rw [mixed3_swap_first A, mixed3_add_first, mixed3_swap_first B A, mixed3_swap_first D A]

theorem mixed3_add_last (A B C D : ConvexBody Space) :
    mixed3 A B (C + D) = mixed3 A B C + mixed3 A B D := by
  rw [mixed3_swap_last A B, mixed3_add_middle, mixed3_swap_last A C B, mixed3_swap_last A D B]

theorem mixed3_smul_first (A B C : ConvexBody Space) {r : ℝ} (hr : 0 ≤ r) :
    mixed3 (r • A) B C = r * mixed3 A B C := by
  simpa only [mixed3, Matrix.vecCons, Fin.update_cons_zero] using
    mixedVolume_smul volume ![A, B, C] 0 A hr

theorem mixed3_smul_middle (A B C : ConvexBody Space) {r : ℝ} (hr : 0 ≤ r) :
    mixed3 A (r • B) C = r * mixed3 A B C := by
  rw [mixed3_swap_first A, mixed3_smul_first B A C hr, mixed3_swap_first B A]

theorem mixed3_smul_last (A B C : ConvexBody Space) {r : ℝ} (hr : 0 ≤ r) :
    mixed3 A B (r • C) = r * mixed3 A B C := by
  rw [mixed3_swap_last A B, mixed3_smul_middle A C B hr, mixed3_swap_last A C B]

theorem mixed3_diagonal (A : ConvexBody Space) : mixed3 A A A = volume.real (A : Set Space) := by
  have he : (![A, A, A] : Fin 3 → ConvexBody Space) = fun _ => A := by
    funext i; fin_cases i <;> rfl
  simpa only [mixed3, he] using mixedVolume_diagonal volume space_finrank A

theorem mixed3_translate (A B C : ConvexBody Space) (a b c : Space) :
    mixed3 (translateBody a A) (translateBody b B) (translateBody c C) = mixed3 A B C := by
  have he : (fun i : Fin 3 => translateBody (![a, b, c] i) (![A, B, C] i)) =
      ![translateBody a A, translateBody b B, translateBody c C] := by
    funext i; fin_cases i <;> rfl
  simpa only [mixed3, he] using mixedVolume_translate volume ![A, B, C] ![a, b, c]

theorem cubic_volume_expansion (A S : ConvexBody Space) {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((S + t • A : ConvexBody Space) : Set Space) =
      volume.real (S : Set Space) + 3 * t * mixed3 A S S +
        3 * t ^ 2 * mixed3 A A S + t ^ 3 * volume.real (A : Set Space) := by
  rw [← mixed3_diagonal]
  simp only [mixed3_add_first, mixed3_add_middle, mixed3_add_last,
    mixed3_smul_first _ _ _ ht, mixed3_smul_middle _ _ _ ht,
    mixed3_smul_last _ _ _ ht]
  rw [mixed3_diagonal S, mixed3_diagonal A,
    mixed3_swap_first S A S, mixed3_swap_last S S A,
    mixed3_swap_first S A S, mixed3_swap_last A S A,
    mixed3_swap_first S A A, mixed3_swap_last A S A]
  ring

theorem mixed3_hasDerivWithinAt_volume (A S : ConvexBody Space) :
    HasDerivWithinAt (fun t : ℝ => volume.real ((S + t • A : ConvexBody Space) : Set Space))
      (3 * mixed3 A S S) (Ioi 0) 0 := by
  have hd : HasDerivAt (fun t : ℝ => volume.real (S : Set Space) +
      3 * t * mixed3 A S S + 3 * t ^ 2 * mixed3 A A S +
      t ^ 3 * volume.real (A : Set Space)) (3 * mixed3 A S S) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (volume.real (S : Set Space))).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 3).mul_const (mixed3 A S S))).add
      ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 3).mul_const (mixed3 A A S))).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const (volume.real (A : Set Space))) using 1 <;>
        norm_num; rfl
  exact hd.hasDerivWithinAt.congr (fun t ht => cubic_volume_expansion A S ht.le)
    (cubic_volume_expansion A S le_rfl)

/-- Mixed volume of the three bodies placed in the xy-, yz- and xz-planes. -/
def triple (A B C : ConvexBody Plane) : ℝ :=
  mixed3 (mapBody embedXY A) (mapBody embedYZ B) (mapBody embedXZ C)

end VolumePolynomials.PlanarInteraction

end
end ThreeDimensionalMixedVolume

@[expose] public section CrossPlaneMixedVolume

/-! # Repeated mixed volumes in the coordinate planes

The coefficients are recovered from the literal two-plane Fubini formula at
two positive dilation values. Coordinate permutations preserve the actual
product measures; no proportionality factor is suppressed.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

/-- Permute the coordinates to place y in the distinguished line factor. -/
def reframeY : Space ≃L[ℝ] Space where
  toFun p := (p.2.2, (p.2.1, p.1))
  invFun p := (p.2.2, (p.2.1, p.1))
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Permute the coordinates to place x in the distinguished line factor. -/
def reframeX : Space ≃L[ℝ] Space where
  toFun p := (p.2.1, (p.2.2, p.1))
  invFun p := (p.2.2, (p.1, p.2.1))
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  map_add' p q := by ext <;> simp
  map_smul' r p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem reframeX_measurePreserving : MeasurePreserving reframeX := by
  have hswap : MeasurePreserving (Prod.swap : Space → Plane × ℝ) :=
    Measure.measurePreserving_swap
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ Space) :=
    volume_preserving_prodAssoc
  exact hassoc.comp hswap

theorem reframeY_measurePreserving : MeasurePreserving reframeY := by
  have hswap : MeasurePreserving (Prod.swap : Plane → Plane) :=
    Measure.measurePreserving_swap
  have hinner : MeasurePreserving (Prod.map id Prod.swap : Space → Space) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod hswap
  exact reframeX_measurePreserving.comp hinner

theorem realVolume_image_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
    (T : E ≃L[ℝ] F) (hT : MeasurePreserving T) (S : Set E) :
    volume.real (T '' S) = volume.real S := by
  have hm := hT.measure_preimage_emb T.toHomeomorph.measurableEmbedding (T '' S)
  rw [Set.preimage_image_eq S T.injective] at hm
  exact congrArg ENNReal.toReal hm.symm

/-- Image of the planar body under exchange of its two coordinates. -/
def swapBody (P : ConvexBody Plane) : ConvexBody Plane :=
  mapBody (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap P

theorem swapBody_area (P : ConvexBody Plane) :
    volume.real (swapBody P : Set Plane) = volume.real (P : Set Plane) :=
  realVolume_image_equiv (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    Measure.measurePreserving_swap _

theorem swapBody_projection (P : ConvexBody Plane) :
    PlanarExtrusion.projection (swapBody P : Set Plane) = Prod.fst '' (P : Set Plane) := by
  simp only [PlanarExtrusion.projection, swapBody, coe_mapBody, Set.image_image]
  rfl

theorem reframeY_planeSum (A B : ConvexBody Plane) :
    reframeY '' (mapBody embedXY A + mapBody embedYZ B : ConvexBody Space) =
      CrossPlaneVolume.planeSum (swapBody A : Set Plane) (B : Set Plane) := by
  change reframeY.toLinearEquiv '' (embedXY '' (A : Set Plane) + embedYZ '' (B : Set Plane)) = _
  rw [Set.image_add reframeY.toLinearEquiv]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, Set.image_image,
    CrossPlaneVolume.planeSum, swapBody, coe_mapBody]
  congr 1

theorem reframeX_planeSum (A C : ConvexBody Plane) :
    reframeX '' (mapBody embedXY A + mapBody embedXZ C : ConvexBody Space) =
      CrossPlaneVolume.planeSum (A : Set Plane) (C : Set Plane) := by
  change reframeX.toLinearEquiv '' (embedXY '' (A : Set Plane) + embedXZ '' (C : Set Plane)) = _
  rw [Set.image_add reframeX.toLinearEquiv]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, Set.image_image, CrossPlaneVolume.planeSum]
  rfl

theorem volume_XY_YZ (A B : ConvexBody Plane) :
    volume.real ((mapBody embedXY A + mapBody embedYZ B : ConvexBody Space) : Set Space) =
      volume.real (A : Set Plane) * height B + width A * volume.real (B : Set Plane) := by
  rw [← realVolume_image_equiv reframeY reframeY_measurePreserving,
    reframeY_planeSum, CrossPlaneVolume.realVolume_planeSum
      (swapBody A).isCompact B.isCompact (swapBody A).convex B.convex,
    swapBody_area, swapBody_projection]
  rfl

theorem volume_XY_XZ (A C : ConvexBody Plane) :
    volume.real ((mapBody embedXY A + mapBody embedXZ C : ConvexBody Space) : Set Space) =
      volume.real (A : Set Plane) * height C + height A * volume.real (C : Set Plane) := by
  rw [← realVolume_image_equiv reframeX reframeX_measurePreserving,
    reframeX_planeSum, CrossPlaneVolume.realVolume_planeSum
      A.isCompact C.isCompact A.convex C.convex]
  rfl

theorem area_zeroBody : volume.real ((0 : ConvexBody Plane) : Set Plane) = 0 := by
  change (volume ({0} : Set Plane)).toReal = 0
  simp

theorem width_zeroBody : width (0 : ConvexBody Plane) = 0 := by
  simp [width, measureReal_def]

theorem height_zeroBody : height (0 : ConvexBody Plane) = 0 := by
  simp [height, measureReal_def]

@[simp] theorem mapBody_zero (f : Plane →L[ℝ] Space) : mapBody f 0 = 0 :=
  (mapBodyHom f).map_zero

theorem volume_embedXY (A : ConvexBody Plane) : volume.real (mapBody embedXY A : Set Space) =
    0 := by
  have h := volume_XY_YZ A 0
  simpa only [mapBody_zero, add_zero, height_zeroBody, area_zeroBody, mul_zero, add_zero] using h

theorem volume_embedYZ (B : ConvexBody Plane) : volume.real (mapBody embedYZ B : Set Space) =
    0 := by
  have h := volume_XY_YZ 0 B
  simpa only [mapBody_zero, zero_add, width_zeroBody, area_zeroBody, zero_mul, zero_add] using h

theorem volume_embedXZ (C : ConvexBody Plane) : volume.real (mapBody embedXZ C : Set Space) =
    0 := by
  have h := volume_XY_XZ 0 C
  simpa only [mapBody_zero, zero_add, height_zeroBody, area_zeroBody, zero_mul, zero_add] using h

theorem repeated_XY_YZ (A B : ConvexBody Plane) :
    3 * mixed3 (mapBody embedXY A) (mapBody embedYZ B) (mapBody embedYZ B) =
      volume.real (B : Set Plane) * width A := by
  let A' := mapBody embedXY A
  let B' := mapBody embedYZ B
  have h1 := cubic_volume_expansion B' A' (by norm_num : (0 : ℝ) ≤ 1)
  have h2 := cubic_volume_expansion B' A' (by norm_num : (0 : ℝ) ≤ 2)
  have hp1 := volume_XY_YZ A B
  have hp2 := volume_XY_YZ A ((2 : ℝ) • B)
  rw [mapBody_smul] at hp2
  rw [height_smul B (by norm_num : (0 : ℝ) ≤ 2),
    haar_real_smul_body volume B (by norm_num : (0 : ℝ) ≤ 2), plane_finrank] at hp2
  have hA : volume.real (A' : Set Space) = 0 := volume_embedXY A
  have hB : volume.real (B' : Set Space) = 0 := volume_embedYZ B
  rw [hA, hB] at h1 h2
  have hB1 : (1 : ℝ) • B' = B' := one_smul ℝ B'
  rw [hB1] at h1
  simp only [one_pow, mul_zero, add_zero, zero_add] at h1
  have hsym : mixed3 B' B' A' = mixed3 A' B' B' := by
    rw [mixed3_swap_last B' B' A', mixed3_swap_first B' A' B']
  rw [hsym] at h1 h2
  change volume.real ((A' + B' : ConvexBody Space) : Set Space) = _ at hp1
  change volume.real ((A' + (2 : ℝ) • B' : ConvexBody Space) : Set Space) = _ at hp2
  dsimp only [A', B'] at h1 h2 hp1 hp2
  nlinarith

theorem repeated_XY_XZ (A C : ConvexBody Plane) :
    3 * mixed3 (mapBody embedXY A) (mapBody embedXZ C) (mapBody embedXZ C) =
      volume.real (C : Set Plane) * height A := by
  let A' := mapBody embedXY A
  let C' := mapBody embedXZ C
  have h1 := cubic_volume_expansion C' A' (by norm_num : (0 : ℝ) ≤ 1)
  have h2 := cubic_volume_expansion C' A' (by norm_num : (0 : ℝ) ≤ 2)
  have hp1 := volume_XY_XZ A C
  have hp2 := volume_XY_XZ A ((2 : ℝ) • C)
  rw [mapBody_smul] at hp2
  rw [height_smul C (by norm_num : (0 : ℝ) ≤ 2),
    haar_real_smul_body volume C (by norm_num : (0 : ℝ) ≤ 2), plane_finrank] at hp2
  have hA : volume.real (A' : Set Space) = 0 := volume_embedXY A
  have hC : volume.real (C' : Set Space) = 0 := volume_embedXZ C
  rw [hA, hC] at h1 h2
  have hC1 : (1 : ℝ) • C' = C' := one_smul ℝ C'
  rw [hC1] at h1
  simp only [one_pow, mul_zero, add_zero, zero_add] at h1
  have hsym : mixed3 C' C' A' = mixed3 A' C' C' := by
    rw [mixed3_swap_last C' C' A', mixed3_swap_first C' A' C']
  rw [hsym] at h1 h2
  change volume.real ((A' + C' : ConvexBody Space) : Set Space) = _ at hp1
  change volume.real ((A' + (2 : ℝ) • C' : ConvexBody Space) : Set Space) = _ at hp2
  dsimp only [A', C'] at h1 h2 hp1 hp2
  nlinarith

theorem derivative_planeSum (A B C : ConvexBody Plane) :
    HasDerivWithinAt (fun t : ℝ => volume.real
      (((mapBody embedYZ B + mapBody embedXZ C) +
        t • mapBody embedXY A : ConvexBody Space) : Set Space))
      (6 * triple A B C + volume.real (B : Set Plane) * width A +
        volume.real (C : Set Plane) * height A) (Ioi 0) 0 := by
  have hd := mixed3_hasDerivWithinAt_volume (mapBody embedXY A)
    (mapBody embedYZ B + mapBody embedXZ C)
  have he : 3 * mixed3 (mapBody embedXY A)
      (mapBody embedYZ B + mapBody embedXZ C) (mapBody embedYZ B + mapBody embedXZ C) =
      6 * triple A B C + volume.real (B : Set Plane) * width A +
        volume.real (C : Set Plane) * height A := by
    rw [mixed3_add_middle, mixed3_add_last, mixed3_add_last,
      mixed3_swap_last (mapBody embedXY A) (mapBody embedXZ C) (mapBody embedYZ B)]
    have hb := repeated_XY_YZ A B
    have hc := repeated_XY_XZ A C
    dsimp only [triple]
    linarith
  rwa [he] at hd

end VolumePolynomials.PlanarInteraction

end
end CrossPlaneMixedVolume

@[expose] public section AxisFunctionals

/-! # Rigidity of the four coordinate support terms -/

noncomputable section
open Set MeasureTheory Matrix
open scoped BigOperators Pointwise

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

/-- Four linear functionals in the positive and negative coordinate directions. -/
def axisNormals : Fin 4 → Plane →L[ℝ] ℝ :=
  ![normal (0, 1), normal (0, -1), normal (1, 0), normal (-1, 0)]

/-- Linear combination of the four axial support values,
with coefficients independent of the body. -/
def AxisFunctional (F : ConvexBody Plane → ℝ) : Prop :=
  ∃ c : Fin 4 → ℝ, ∀ A, F A = ∑ i, c i * SupportGeometry.support (A : Set Plane) (axisNormals i)

theorem AxisFunctional.zero : AxisFunctional (fun _ => 0) := by
  exact ⟨fun _ => 0, by intro A; simp⟩

theorem AxisFunctional.add {F G : ConvexBody Plane → ℝ}
    (hF : AxisFunctional F) (hG : AxisFunctional G) : AxisFunctional (fun A => F A + G A) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨fun i => c i + d i, ?_⟩
  intro A
  dsimp only
  rw [hc, hd]
  simp only [add_mul, Finset.sum_add_distrib]

theorem AxisFunctional.smul {F : ConvexBody Plane → ℝ}
    (hF : AxisFunctional F) (r : ℝ) : AxisFunctional (fun A => r * F A) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨fun i => r * c i, ?_⟩
  intro A
  dsimp only
  rw [hc, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

theorem AxisFunctional.neg {F : ConvexBody Plane → ℝ}
    (hF : AxisFunctional F) : AxisFunctional (fun A => -F A) := by
  simpa only [neg_one_mul] using hF.smul (-1)

theorem AxisFunctional.sub {F G : ConvexBody Plane → ℝ}
    (hF : AxisFunctional F) (hG : AxisFunctional G) : AxisFunctional (fun A => F A - G A) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

theorem AxisFunctional.sum {ι : Type*} [Fintype ι]
    {F : ι → ConvexBody Plane → ℝ} (hF : ∀ i, AxisFunctional (F i)) :
    AxisFunctional (fun A => ∑ i, F i A) := by
  choose c hc using hF
  refine ⟨fun j => ∑ i, c i j, ?_⟩
  intro A
  simp_rw [hc]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

theorem AxisFunctional.congr {F G : ConvexBody Plane → ℝ}
    (hF : AxisFunctional F) (h : ∀ A, F A = G A) : AxisFunctional G := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, fun A => (h A).symm.trans (hc A)⟩

theorem axisFunctional_support (i : Fin 4) :
    AxisFunctional (fun A => SupportGeometry.support (A : Set Plane) (axisNormals i)) := by
  refine ⟨Pi.single i 1, ?_⟩
  intro A
  simp [Pi.single_apply]

theorem axisFunctional_support_normal_X (r : ℝ) :
    AxisFunctional (fun A => SupportGeometry.support (A : Set Plane) (normal (0, r))) := by
  have h := ((axisFunctional_support 0).smul (max r 0)).add
    ((axisFunctional_support 1).smul (max (-r) 0))
  apply h.congr
  intro A
  have he : r • ((0, 1) : Plane) = (0, r) := by ext <;> simp
  have hn : -((0, 1) : Plane) = (0, -1) := by ext <;> simp
  simpa only [axisNormals, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, he, hn] using
    (support_normal_signed_smul A r (0, 1)).symm

theorem axisFunctional_support_normal_Y (r : ℝ) :
    AxisFunctional (fun A => SupportGeometry.support (A : Set Plane) (normal (r, 0))) := by
  have h := ((axisFunctional_support 2).smul (max r 0)).add
    ((axisFunctional_support 3).smul (max (-r) 0))
  apply h.congr
  intro A
  have he : r • ((1, 0) : Plane) = (r, 0) := by ext <;> simp
  have hn : -((1, 0) : Plane) = (-1, 0) := by ext <;> simp
  simpa only [axisNormals, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, he, hn] using
    (support_normal_signed_smul A r (1, 0)).symm

theorem axisFunctional_support_normal {e : Plane} (he : e.1 = 0 ∨ e.2 = 0) :
    AxisFunctional (fun A => SupportGeometry.support (A : Set Plane) (normal e)) := by
  rcases he with he | he
  · have h : e = (0, e.2) := Prod.ext he rfl
    rw [h]
    exact axisFunctional_support_normal_X _
  · have h : e = (e.1, 0) := Prod.ext rfl he
    rw [h]
    exact axisFunctional_support_normal_Y _

theorem axisFunctional_width : AxisFunctional width := by
  apply ((axisFunctional_support 0).add (axisFunctional_support 1)).congr
  intro A
  exact support_axisX_sum A

theorem axisFunctional_height : AxisFunctional height := by
  apply ((axisFunctional_support 2).add (axisFunctional_support 3)).congr
  intro A
  exact support_axisY_sum A

/-- Translation invariance and the two unit-segment values determine an
axis-supported difference completely. Four tests suffice, even for signed
coefficients and degenerate test bodies. -/
theorem AxisFunctional.eq_zero {F : ConvexBody Plane → ℝ} (hF : AxisFunctional F)
    (hpx : F (pointBody (1, 0)) = 0) (hpy : F (pointBody (0, 1)) = 0)
    (hx : F unitX = 0) (hy : F unitY = 0) : ∀ A, F A = 0 := by
  obtain ⟨c, hc⟩ := hF
  rw [hc] at hpx hpy hx hy
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, axisNormals,
    Matrix.cons_val_zero, Matrix.cons_val_succ, support_pointBody, normal_apply,
    mul_zero, mul_one, zero_sub, sub_zero,
    support_unitX, support_unitY, abs_zero, abs_one, abs_neg] at hpx hpy hx hy
  norm_num at hpx hpy hx hy
  have h0 : c 0 = 0 := by linarith
  have h1 : c 1 = 0 := by linarith
  have h2 : c 2 = 0 := by linarith
  have h3 : c 3 = 0 := by linarith
  have hcz : ∀ i, c i = 0 := by
    intro i
    fin_cases i <;> assumption
  intro A
  rw [hc]
  simp only [hcz, zero_mul, Finset.sum_const_zero]

end VolumePolynomials.PlanarInteraction

end
end AxisFunctionals

@[expose] public section RightTrianglePrism

/-! # The six actual halfspaces of a sum of two right triangles -/

noncomputable section
open Set MeasureTheory Matrix
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarInteraction

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092

theorem mem_rightTriangle_quotients {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (p : Plane) :
    p ∈ rightTriangle a b ↔ 0 ≤ p.1 / a ∧ 0 ≤ p.2 / b ∧ p.1 / a + p.2 / b ≤ 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [diagonalLinear_apply, mul_div_cancel_left₀ _ ha,
      mul_div_cancel_left₀ _ hb] using (mem_unitTriangle q).mp hq
  · intro hp
    refine ⟨(p.1 / a, p.2 / b), (mem_unitTriangle _).mpr hp, ?_⟩
    ext <;> simp only [diagonalLinear_apply] <;> field_simp [ha, hb]

theorem mem_rightTriangle_slice {a b x z : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (x, z) ∈ rightTriangle a b ↔
      0 ≤ x / a ∧ x / a ≤ 1 ∧
        min b 0 * (1 - x / a) ≤ z ∧ z ≤ max b 0 * (1 - x / a) := by
  rw [mem_rightTriangle_quotients ha hb]
  rcases lt_or_gt_of_ne hb with hb | hb
  · rw [min_eq_left hb.le, max_eq_right hb.le, zero_mul]
    constructor
    · rintro ⟨hx, hz, hsum⟩
      have hzu : z / b ≤ 1 - x / a := by linarith
      have hlo := (div_le_iff_of_neg hb).mp hzu
      have hhi := (le_div_iff_of_neg hb).mp hz
      exact ⟨hx, by linarith, by nlinarith, by simpa using hhi⟩
    · rintro ⟨hx, hxu, hlo, hhi⟩
      have hz : 0 ≤ z / b := (le_div_iff_of_neg hb).mpr (by simpa using hhi)
      have hzu : z / b ≤ 1 - x / a := (div_le_iff_of_neg hb).mpr (by nlinarith)
      exact ⟨hx, hz, by linarith⟩
  · rw [min_eq_right hb.le, max_eq_left hb.le, zero_mul]
    constructor
    · rintro ⟨hx, hz, hsum⟩
      have hzu : z / b ≤ 1 - x / a := by linarith
      have hlo := (le_div_iff₀ hb).mp hz
      have hhi := (div_le_iff₀ hb).mp hzu
      exact ⟨hx, by linarith, by simpa using hlo, by nlinarith⟩
    · rintro ⟨hx, hxu, hlo, hhi⟩
      have hz : 0 ≤ z / b := (le_div_iff₀ hb).mpr (by simpa using hlo)
      have hzu : z / b ≤ 1 - x / a := (div_le_iff₀ hb).mpr (by nlinarith)
      exact ⟨hx, hz, by linarith⟩

/-- Minkowski sum of the right triangles in the yz- and xz-coordinate planes. -/
def trianglePlaneSum (a b c d : ℝ) : ConvexBody Space :=
  mapBody embedYZ (rightTriangle a b) + mapBody embedXZ (rightTriangle c d)

theorem mem_trianglePlaneSum {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (p : Space) :
    p ∈ trianglePlaneSum a b c d ↔
      (0 ≤ p.2.1 / c ∧ p.2.1 / c ≤ 1) ∧
      (0 ≤ p.2.2 / a ∧ p.2.2 / a ≤ 1) ∧
      min b 0 * (1 - p.2.2 / a) + min d 0 * (1 - p.2.1 / c) ≤ p.1 ∧
      p.1 ≤ max b 0 * (1 - p.2.2 / a) + max d 0 * (1 - p.2.1 / c) := by
  constructor
  · rintro ⟨u, ⟨u', hu, rfl⟩, v, ⟨v', hv, rfl⟩, he⟩
    have hx : v'.1 = p.2.1 := by simpa [embedYZ, embedXZ] using congrArg (fun q : Space => q.2.1) he
    have hy : u'.1 = p.2.2 := by simpa [embedYZ, embedXZ] using congrArg (fun q : Space => q.2.2) he
    have hz : u'.2 + v'.2 = p.1 := by simpa [embedYZ, embedXZ] using congrArg Prod.fst he
    have hB := (mem_rightTriangle_slice ha hb).mp hu
    have hC := (mem_rightTriangle_slice hc hd).mp hv
    rw [hx] at hC
    rw [hy] at hB
    exact ⟨⟨hC.1, hC.2.1⟩, ⟨hB.1, hB.2.1⟩,
      by linarith [hB.2.2.1, hC.2.2.1], by linarith [hB.2.2.2, hC.2.2.2]⟩
  · rintro ⟨hx, hy, hlo, hhi⟩
    have hB : min b 0 * (1 - p.2.2 / a) ≤ max b 0 * (1 - p.2.2 / a) :=
      mul_le_mul_of_nonneg_right min_le_max (sub_nonneg.mpr hy.2)
    have hC : min d 0 * (1 - p.2.1 / c) ≤ max d 0 * (1 - p.2.1 / c) :=
      mul_le_mul_of_nonneg_right min_le_max (sub_nonneg.mpr hx.2)
    have hmem : p.1 ∈ Icc (min b 0 * (1 - p.2.2 / a)) (max b 0 * (1 - p.2.2 / a)) +
        Icc (min d 0 * (1 - p.2.1 / c)) (max d 0 * (1 - p.2.1 / c)) := by
      rw [Icc_add_Icc hB hC]
      exact ⟨hlo, hhi⟩
    obtain ⟨zB, hzB, zC, hzC, hz⟩ := hmem
    refine ⟨embedYZ (p.2.2, zB), ⟨(p.2.2, zB), ?_, rfl⟩,
      embedXZ (p.2.1, zC), ⟨(p.2.1, zC), ?_, rfl⟩, ?_⟩
    · exact (mem_rightTriangle_slice ha hb).mpr ⟨hy.1, hy.2, hzB.1, hzB.2⟩
    · exact (mem_rightTriangle_slice hc hd).mpr ⟨hx.1, hx.2, hzC.1, hzC.2⟩
    · ext <;> simp [embedYZ, embedXZ, hz]

/-- Projection to the vertical coordinate z in the product model. -/
def zCoord : Space →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Plane
/-- Projection to the first horizontal coordinate x. -/
def xCoord : Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ Plane)
/-- Projection to the second horizontal coordinate y. -/
def yCoord : Space →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ Plane)

/-- Translation vector used to centre the sum of the two right triangles. -/
def prismCenter (a b c d : ℝ) : Space := ((b + d) / 3, (c / 3, a / 3))
/-- Height parameter used to normalize the upper and lower prism constraints. -/
def prismHalfHeight (b d : ℝ) : ℝ := (|b| + |d|) / 3

/-- Supporting functional of the upper roof of the triangle sum. -/
def upperPrismNormal (a b c d : ℝ) : Space →L[ℝ] ℝ :=
  zCoord + (max d 0 / c) • xCoord + (max b 0 / a) • yCoord

/-- Supporting functional of the lower roof of the triangle sum. -/
def lowerPrismNormal (a b c d : ℝ) : Space →L[ℝ] ℝ :=
  -zCoord - (min d 0 / c) • xCoord - (min b 0 / a) • yCoord

/-- Four side normals and the normalized upper and lower roof normals of the prism. -/
def prismNormals (a b c d : ℝ) : Fin 6 → Space →L[ℝ] ℝ :=
  ![(-3 / c) • xCoord, (3 / (2 * c)) • xCoord,
    (-3 / a) • yCoord, (3 / (2 * a)) • yCoord,
    (prismHalfHeight b d)⁻¹ • upperPrismNormal a b c d,
    (prismHalfHeight b d)⁻¹ • lowerPrismNormal a b c d]

theorem prismHalfHeight_positive {b d : ℝ} (hb : b ≠ 0) : 0 < prismHalfHeight b d := by
  unfold prismHalfHeight
  positivity

theorem upperPrismNormal_center {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    upperPrismNormal a b c d (prismCenter a b c d) = max b 0 + max d 0 - prismHalfHeight b d := by
  have hb := twice_positive_part b
  have hd := twice_positive_part d
  simp only [upperPrismNormal, add_apply, smul_apply,
    smul_eq_mul, prismCenter, zCoord, xCoord, yCoord, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hb' : max b 0 / a * (a / 3) = max b 0 / 3 := by field_simp [ha]
  have hd' : max d 0 / c * (c / 3) = max d 0 / 3 := by field_simp [hc]
  rw [hb', hd']
  dsimp only [prismHalfHeight]
  linarith

theorem lowerPrismNormal_center {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    lowerPrismNormal a b c d (prismCenter a b c d) = -min b 0 - min d 0 - prismHalfHeight b d := by
  have hb : b - 2 * min b 0 = |b| := by
    rcases le_total b 0 with hb | hb
    · rw [min_eq_left hb, abs_of_nonpos hb]; ring
    · rw [min_eq_right hb, abs_of_nonneg hb]; ring
  have hd : d - 2 * min d 0 = |d| := by
    rcases le_total d 0 with hd | hd
    · rw [min_eq_left hd, abs_of_nonpos hd]; ring
    · rw [min_eq_right hd, abs_of_nonneg hd]; ring
  simp only [lowerPrismNormal, sub_apply, neg_apply,
    smul_apply, smul_eq_mul, prismCenter, zCoord, xCoord, yCoord,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hb' : min b 0 / a * (a / 3) = min b 0 / 3 := by field_simp [ha]
  have hd' : min d 0 / c * (c / 3) = min d 0 / 3 := by field_simp [hc]
  rw [hb', hd']
  dsimp only [prismHalfHeight]
  linarith

theorem prism_halfspace_body {a b c d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    HalfspacePyramids.body (prismNormals a b c d) =
      (translateBody (-prismCenter a b c d) (trianglePlaneSum a b c d) : Set Space) := by
  have hH := prismHalfHeight_positive (d := d) hb
  ext p
  change (∀ i : Fin 6, prismNormals a b c d i p ≤ 1) ↔
    p ∈ translateBody (-prismCenter a b c d) (trianglePlaneSum a b c d)
  rw [mem_translateBody]
  have hp : p - -prismCenter a b c d = p + prismCenter a b c d := by abel
  rw [hp, mem_trianglePlaneSum ha hb hc hd]
  have hx : (p.2.1 + c / 3) / c = p.2.1 / c + 1 / 3 := by field_simp [hc]
  have hy : (p.2.2 + a / 3) / a = p.2.2 / a + 1 / 3 := by field_simp [ha]
  have hupper := upperPrismNormal_center (b := b) (d := d) ha hc
  have hlower := lowerPrismNormal_center (b := b) (d := d) ha hc
  have hU : upperPrismNormal a b c d (p + prismCenter a b c d) =
      p.1 + max d 0 / c * p.2.1 + max b 0 / a * p.2.2 +
        (max b 0 + max d 0 - prismHalfHeight b d) := by
    rw [map_add, hupper]
    rfl
  have hL : lowerPrismNormal a b c d (p + prismCenter a b c d) =
      -p.1 - min d 0 / c * p.2.1 - min b 0 / a * p.2.2 +
        (-min b 0 - min d 0 - prismHalfHeight b d) := by
    rw [map_add, hlower]
    rfl
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, prismNormals,
    Matrix.cons_val_zero, Matrix.cons_val_succ, smul_apply,
    smul_eq_mul, upperPrismNormal, lowerPrismNormal, add_apply,
    sub_apply, neg_apply, zCoord, xCoord, yCoord,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Prod.fst_add, Prod.snd_add, prismCenter] at *
  rw [hx, hy]
  have heX : (-3 / c) * p.2.1 = -3 * (p.2.1 / c) := by ring
  have heX' : (3 / (2 * c)) * p.2.1 = (3 / 2) * (p.2.1 / c) := by field_simp [hc]
  have heY : (-3 / a) * p.2.2 = -3 * (p.2.2 / a) := by ring
  have heY' : (3 / (2 * a)) * p.2.2 = (3 / 2) * (p.2.2 / a) := by field_simp [ha]
  rw [heX, heX', heY, heY', ← div_eq_inv_mul, ← div_eq_inv_mul,
    div_le_one hH, div_le_one hH]
  have hca (r : ℝ) : r / a * (a / 3) = r / 3 := by field_simp [ha]
  have hcc (r : ℝ) : r / c * (c / 3) = r / 3 := by field_simp [hc]
  rw [hca, hcc] at hupper hlower
  simp only [div_eq_mul_inv] at *
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, _⟩
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
      nlinarith [hU, hL]
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hlo, hhi⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, trivial⟩ <;>
      nlinarith [hU, hL]

end VolumePolynomials.PlanarInteraction

end
end RightTrianglePrism

end Papers.HeineShephard
