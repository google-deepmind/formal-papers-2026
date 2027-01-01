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

public import Papers.HeineShephard.VolumePolynomial.FixedFacetNormals
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame

namespace Papers.HeineShephard

@[expose] public section FiniteFacetFamily

/-!
# Fixed finite facet functionals in an arbitrary finite-dimensional space

The Euclidean halfspace representation is transported through an actual linear
equivalence. The retained data include nonzero functionals, their distinct
positive rays, the exact halfspace formula, and a relative interior witness on
each facet of the unweighted sum.
-/

noncomputable section
open Set Module
open scoped Pointwise RealInnerProductSpace BigOperators

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem image_weighted_sum {ι : Type*} [Fintype ι]
    (L : E →ₗ[ℝ] F) (A : ι → Set E) (t : ι → ℝ) :
    L '' (∑ i, t i • A i) = ∑ i, t i • (L '' A i) := by
  rw [Set.image_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  exact Set.image_smul_comm L (t i) (A i) (fun x => L.map_smul (t i) x)

theorem support_image (L : E →L[ℝ] F) (A : Set E) (l : F →L[ℝ] ℝ) :
    SupportGeometry.support (L '' A) l = SupportGeometry.support A (l.comp L) := by
  unfold SupportGeometry.support
  rw [Set.image_image]
  rfl

/-- Fixed normal directions describing every strictly
positive weighted Minkowski sum of the family. -/
structure FixedFacets {ι : Type*} [Fintype ι] (A : ι → Set E) where
  /-- Number of common facet directions. -/
  count : ℕ
  /-- Nonzero supporting functionals representing the common facet directions. -/
  normal : Fin count → E →L[ℝ] ℝ
  normal_ne_zero : ∀ i, normal i ≠ 0
  positive_ray_injective : ∀ i j {c : ℝ}, 0 < c → normal i = c • normal j → i = j
  body_eq : ∀ t : ι → ℝ, (∀ j, 0 < t j) →
    (∑ j, t j • A j) =
      {x | ∀ i, normal i x ≤ ∑ j, t j * SupportGeometry.support (A j) (normal i)}
  strict_face_point : ∀ i, ∃ x : E,
    normal i x = ∑ j, SupportGeometry.support (A j) (normal i) ∧
    ∀ k, k ≠ i → normal k x < ∑ j, SupportGeometry.support (A j) (normal k)

/-- This proof-data object is constructed from the actual finite hulls. Its
halfspace identity is a conclusion, not an assumed geometric interface. -/
theorem exists_fixedFacets [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (A : ι → Set E)
    (hA : ∀ i, IsFiniteHull (A i)) (hne : ∀ i, (A i).Nonempty)
    (hint : (interior (∑ i, A i)).Nonempty) : Nonempty (FixedFacets A) := by
  classical
  let e : E ≃L[ℝ] Euclidean (finrank ℝ E) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let B : ι → Set (Euclidean (finrank ℝ E)) := fun i => e '' A i
  have hB : ∀ i, IsFiniteHull (B i) := fun i => (hA i).linear_image e.toLinearMap
  have hneB : ∀ i, (B i).Nonempty := fun i => (hne i).image e
  have hsum : (∑ i, B i) = e '' (∑ i, A i) := by
    rw [Set.image_finsetSum]
  have hintB : (interior (∑ i, B i)).Nonempty := by
    rw [hsum]
    change (interior (e.toHomeomorph '' (∑ i, A i))).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hint.image e
  have hsumFinite : IsFiniteHull (∑ i, B i) :=
    IsFiniteHull.sum Finset.univ B (fun i _ => hB i)
  obtain ⟨k, P, hP, he⟩ := hsumFinite.has_irredundant_halfspaces hintB
  let l : Fin k → E →L[ℝ] ℝ := fun i => (innerSL ℝ (P.normal i)).comp e.toContinuousLinearMap
  have hsupport (i : Fin k) (j : ι) :
      SupportGeometry.support (B j) (innerSL ℝ (P.normal i)) =
        SupportGeometry.support (A j) (l i) :=
    support_image e.toContinuousLinearMap (A j) (innerSL ℝ (P.normal i))
  have hheight (i : Fin k) : P.offset i =
      ∑ j, SupportGeometry.support (A j) (l i) := by
    obtain ⟨x, hx, _⟩ := P.exists_strict_face_point_of_essential i (he i)
    have hs : SupportGeometry.support P.body (innerSL ℝ (P.normal i)) = P.offset i :=
      (P.offset_eq_support i ⟨x, hx⟩).symm
    rw [← hs, hP, SupportGeometry.support_sum Finset.univ B
      (fun j _ => (hB j).isCompact) (fun j _ => hneB j)]
    exact Finset.sum_congr rfl (fun j _ => hsupport i j)
  refine ⟨⟨k, l, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    have h := congrArg (fun f : E →L[ℝ] ℝ => f (e.symm (P.normal i))) hi
    simp only [l, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, P.normal_unit,
      one_pow, zero_apply, one_ne_zero] at h
  · intro i j c hc hij
    have hn : P.normal i = c • P.normal j := by
      apply ext_inner_right ℝ
      intro y
      have h := congrArg (fun f : E →L[ℝ] ℝ => f (e.symm y)) hij
      simpa only [l, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, smul_apply,
        smul_eq_mul, innerSL_apply_apply, real_inner_smul_left] using h
    have hc1 : c = 1 := by
      have h := congrArg norm hn
      simpa only [P.normal_unit, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_one]
        using h.symm
    apply P.normal_injective_of_essential he
    simpa only [hc1, one_smul] using hn
  · intro t ht
    have hBt := positive_sum_eq_fixed_halfspaces B hB hneB hintB P hP t ht
    have himage : e '' (∑ i, t i • A i) = ∑ i, t i • B i := by
      have hecoe : (e.toLinearMap : E → Euclidean (finrank ℝ E)) = e := rfl
      simpa only [B, hecoe]
        using image_weighted_sum e.toLinearMap A t
    ext x
    constructor
    · intro hx i
      have hxB : e x ∈ ∑ j, t j • B j := by
        rw [← himage]
        exact mem_image_of_mem e hx
      rw [hBt] at hxB
      simpa only [hsupport, l, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
        using hxB i
    · intro hx
      have hxB : e x ∈ ∑ j, t j • B j := by
        rw [hBt]
        intro i
        simpa only [hsupport, l, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
          using hx i
      rw [← himage] at hxB
      obtain ⟨y, hy, hyx⟩ := hxB
      exact e.injective hyx ▸ hy
  · intro i
    obtain ⟨x, hx, hstrict⟩ := P.exists_strict_face_point_of_essential i (he i)
    refine ⟨e.symm x, ?_, fun j hji => ?_⟩
    · simpa only [l, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply, hheight] using hx.2
    · simpa only [l, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, innerSL_apply_apply, hheight] using hstrict j hji

end VolumePolynomials.PolytopeGeometry

end
end FiniteFacetFamily

@[expose] public section PlanarExtrusion

/-!
# Extrusion from interval fibers and product Lebesgue measure

The statements here use actual compact convex subsets of `ℝ × E`. The first
factor carries Lebesgue measure and the second carries a locally finite Borel
measure on a second-countable real normed space. The plane is obtained by
`E = ℝ`. No mixed-volume functional or extrusion axiom is assumed. Empty and
lower-dimensional sets are permitted.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise ENNReal

namespace VolumePolynomials.PlanarExtrusion

variable {E : Type*} [NormedAddCommGroup E]

/-- A horizontal segment of length `t` when `0 ≤ t`. -/
def horizontal (t : ℝ) : Set (ℝ × E) := Icc 0 t ×ˢ {0}

/-- The horizontal fiber at height `y`. -/
def fiber (C : Set (ℝ × E)) (y : E) : Set ℝ := (fun x : ℝ => (x, y)) ⁻¹' C

/-- Projection to the vertical coordinate. -/
def projection (C : Set (ℝ × E)) : Set E := Prod.snd '' C

theorem horizontal_compact (t : ℝ) : IsCompact (horizontal (E := E) t) :=
  isCompact_Icc.prod (isCompact_singleton (x := (0 : E)))

omit [NormedAddCommGroup E] in
theorem fiber_nonempty_iff (C : Set (ℝ × E)) (y : E) :
    (fiber C y).Nonempty ↔ y ∈ projection C := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, y), hx, rfl⟩
  · rintro ⟨⟨x, z⟩, hx, hz⟩
    change z = y at hz
    subst z
    exact ⟨x, hx⟩

theorem fiber_compact {C : Set (ℝ × E)} (hC : IsCompact C) (y : E) :
    IsCompact (fiber C y) := by
  have heq : fiber C y = Prod.fst '' (C ∩ {p : ℝ × E | p.2 = y}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, y), ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, ha⟩
      change b = y at hb
      change a = x at ha
      subst a
      subst b
      exact hab
  rw [heq]
  exact (hC.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem fiber_convex [NormedSpace ℝ E] {C : Set (ℝ × E)} (hC : Convex ℝ C) (y : E) :
    Convex ℝ (fiber C y) := by
  intro x hx z hz a b ha hb hab
  have h := hC hx hz ha hb hab
  change (a * x + b * z, y) ∈ C
  convert h using 1
  ext
  · simp [smul_eq_mul]
  · simp [← add_smul, hab]

/-- Minkowski addition by a horizontal segment acts independently in each fiber. -/
theorem fiber_add_horizontal (C : Set (ℝ × E)) (t : ℝ) (y : E) :
    fiber (C + horizontal t) y = fiber C y + Icc 0 t := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, hab, ⟨u, v⟩, ⟨hu, hv⟩, heq⟩
    change v = 0 at hv
    subst v
    have hb : b = y := by simpa using congrArg Prod.snd heq
    subst b
    refine ⟨a, hab, u, hu, ?_⟩
    simpa using congrArg Prod.fst heq
  · rintro ⟨a, ha, u, hu, hau⟩
    refine ⟨(a, y), ha, (u, 0), ⟨hu, rfl⟩, ?_⟩
    ext <;> simp [hau]

/-- Exact one-dimensional length increment, including point intervals. -/
theorem length_add_interval {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    volume (K + Icc 0 t) = volume K + ENNReal.ofReal t := by
  have hI : K = Icc (sInf K) (sSup K) :=
    eq_Icc_of_connected_compact ⟨hne, Real.convex_iff_isPreconnected.mp hc⟩ hK
  have hab : sInf K ≤ sSup K := csInf_le_csSup hne hK.bddBelow hK.bddAbove
  rw [hI, Icc_add_Icc hab ht, Real.volume_Icc, Real.volume_Icc]
  simp only [add_zero]
  rw [show sSup K + t - sInf K = (sSup K - sInf K) + t by ring,
    ENNReal.ofReal_add (sub_nonneg.mpr hab) ht]

/-- The measurable indicator records exactly which fibers are nonempty. -/
theorem fiber_measure_increment [NormedSpace ℝ E] {C : Set (ℝ × E)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    volume (fiber (C + horizontal t) y) = volume (fiber C y) +
      (projection C).indicator (fun _ => ENNReal.ofReal t) y := by
  classical
  rw [fiber_add_horizontal]
  by_cases hy : y ∈ projection C
  · rw [Set.indicator_of_mem hy]
    exact length_add_interval (fiber_compact hC y) (fiber_convex hc y)
      ((fiber_nonempty_iff C y).mpr hy) ht
  · have hempty : fiber C y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy ((fiber_nonempty_iff C y).mp ⟨x, hx⟩)
    simp [hempty, Set.indicator_of_notMem hy]

section Measure

variable [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsLocallyFiniteMeasure (volume : Measure E)]

/-- Product extrusion, proved with actual product measure and Tonelli's theorem. -/
theorem volume_add_horizontal {C : Set (ℝ × E)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) :
    volume (C + horizontal t) = volume C + ENNReal.ofReal t * volume (projection C) := by
  have hsum : IsCompact (C + horizontal t) := hC.add (horizontal_compact t)
  have hp : IsCompact (projection C) := hC.image continuous_snd
  calc
    volume (C + horizontal t) = ∫⁻ y, volume (fiber (C + horizontal t) y) :=
      Measure.prod_apply_symm hsum.measurableSet
    _ = ∫⁻ y, volume (fiber C y) +
        (projection C).indicator (fun _ => ENNReal.ofReal t) y :=
      lintegral_congr (fun y => fiber_measure_increment hC hc ht y)
    _ = (∫⁻ y, volume (fiber C y)) +
        ∫⁻ y, (projection C).indicator (fun _ => ENNReal.ofReal t) y :=
      lintegral_add_left (measurable_measure_prodMk_right hC.measurableSet) _
    _ = volume C + ENNReal.ofReal t * volume (projection C) := by
      rw [lintegral_indicator_const hp.measurableSet]
      congr 1
      exact (Measure.prod_apply_symm hC.measurableSet).symm

/-- The real-valued volume identity, with finiteness justified by compactness. -/
theorem realVolume_add_horizontal {C : Set (ℝ × E)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + horizontal t) = volume.real C + t * volume.real (projection C) := by
  change (volume (C + horizontal t)).toReal =
    (volume C).toReal + t * (volume (projection C)).toReal
  have hp : IsCompact (projection C) := hC.image continuous_snd
  have h := congrArg ENNReal.toReal (volume_add_horizontal hC hc ht)
  rw [ENNReal.toReal_add hC.measure_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp.measure_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h
  exact h

end Measure

/-- The planar specialization of the product extrusion theorem. -/
theorem area_add_horizontal {C : Set (ℝ × ℝ)}
    (hC : IsCompact C) (hc : Convex ℝ C) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + horizontal t) = volume.real C + t * volume.real (projection C) :=
  realVolume_add_horizontal hC hc ht

end VolumePolynomials.PlanarExtrusion

end
end PlanarExtrusion

@[expose] public section ExtrusionTransport

/-!
# Extrusion in volume-preserving product coordinates

This transports the interval-fiber theorem across an actual continuous linear
equivalence preserving the specified measures. It is suitable for the rational
quotient coordinates in the return map. No relation between a coordinate determinant
and two differently represented spaces is left implicit.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace VolumePolynomials.ProductExtrusion

open PlanarExtrusion

variable {F E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsLocallyFiniteMeasure (volume : Measure E)]

omit [IsLocallyFiniteMeasure (volume : Measure E)] in
theorem realVolume_image_of_measurePreserving
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume) (S : Set F) :
    volume.real (T '' S) = volume.real S := by
  have h := hT.measure_preimage_emb T.toHomeomorph.measurableEmbedding (T '' S)
  rw [Set.preimage_image_eq S T.injective] at h
  exact congrArg ENNReal.toReal h.symm

omit [MeasureSpace F] [BorelSpace F] [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsLocallyFiniteMeasure (volume : Measure E)] in
theorem image_origin_segment (T : F ≃L[ℝ] (ℝ × E)) {v : F}
    (hv : T v = (1, 0)) (t : ℝ) :
    T '' ((fun s : ℝ => s • v) '' Icc 0 t) = horizontal t := by
  rw [Set.image_image]
  ext p
  constructor
  · rintro ⟨s, hs, hsp⟩
    have heq : (s, (0 : E)) = p := by
      simpa only [Function.comp_apply, map_smul, hv, Prod.smul_mk,
        smul_eq_mul, mul_one, smul_zero] using hsp
    rw [← heq]
    exact ⟨hs, rfl⟩
  · rintro ⟨hp, hp0⟩
    refine ⟨p.1, hp, ?_⟩
    change p.2 = 0 at hp0
    simp only [map_smul, hv, Prod.smul_mk,
      smul_eq_mul, mul_one, smul_zero]
    exact Prod.ext rfl hp0.symm

omit [MeasureSpace F] [BorelSpace F] [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsLocallyFiniteMeasure (volume : Measure E)] in
theorem image_origin_segment_nonneg (T : F ≃L[ℝ] (ℝ × E)) {v : F} {c : ℝ}
    (hv : T v = (c, 0)) (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    T '' ((fun s : ℝ => s • v) '' Icc 0 t) = horizontal (t * c) := by
  have himage : T '' ((fun s : ℝ => s • v) '' Icc 0 t) =
      (fun a : ℝ => (a, (0 : E))) '' ((fun s : ℝ => s * c) '' Icc 0 t) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext s
    simp only [map_smul, hv, Prod.smul_mk,
      smul_eq_mul, smul_zero]
  rw [himage, image_mul_right_Icc ht hc]
  simp only [zero_mul]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨s, hs, heq⟩
    rw [← heq]
    exact ⟨hs, rfl⟩
  · rintro ⟨hx, hy⟩
    change y = 0 at hy
    subst y
    exact ⟨x, hx, rfl⟩

/-- The axial component may have any nonnegative length. -/
theorem realVolume_add_origin_segment_nonneg
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F} {c : ℝ}
    (hv : T v = (c, 0)) (hc0 : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
      volume.real C + (t * c) * volume.real (projection (T '' C)) := by
  calc
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
        volume.real (T '' (C + (fun s : ℝ => s • v) '' Icc 0 t)) :=
      (realVolume_image_of_measurePreserving T hT _).symm
    _ = volume.real (T '' C + horizontal (t * c)) := by
      rw [Set.image_add T, image_origin_segment_nonneg T hv hc0 ht]
    _ = volume.real (T '' C) + (t * c) * volume.real (projection (T '' C)) :=
      realVolume_add_horizontal (hC.image T.continuous) (hc.linear_image T.toLinearMap)
        (mul_nonneg ht hc0)
    _ = volume.real C + (t * c) * volume.real (projection (T '' C)) := by
      rw [realVolume_image_of_measurePreserving T hT]

/-- Extrusion by an arbitrary nonnegative interval in a volume-preserving frame. -/
theorem realVolume_add_origin_segment
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F}
    (hv : T v = (1, 0)) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
      volume.real C + t * volume.real (projection (T '' C)) := by
  calc
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) =
        volume.real (T '' (C + (fun s : ℝ => s • v) '' Icc 0 t)) :=
      (realVolume_image_of_measurePreserving T hT _).symm
    _ = volume.real (T '' C + horizontal t) := by
      rw [Set.image_add T, image_origin_segment T hv]
    _ = volume.real (T '' C) + t * volume.real (projection (T '' C)) :=
      realVolume_add_horizontal (hC.image T.continuous) (hc.linear_image T.toLinearMap) ht
    _ = volume.real C + t * volume.real (projection (T '' C)) := by
      rw [realVolume_image_of_measurePreserving T hT]

omit [MeasureSpace F] [BorelSpace F] in
theorem centered_segment_eq_singleton_add_origin (v : F) :
    (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2) =
      {(-(1 / 2 : ℝ)) • v} + (fun s : ℝ => s • v) '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(-(1 / 2 : ℝ)) • v, rfl, (s + 1 / 2) • v, ?_, ?_⟩
    · exact ⟨s + 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    · change (-(1 / 2 : ℝ)) • v + (s + 1 / 2) • v = s • v
      rw [← add_smul]
      congr 1
      ring
  · rintro ⟨a, ha, b, ⟨s, hs, rfl⟩, rfl⟩
    change a = (-(1 / 2 : ℝ)) • v at ha
    subst a
    refine ⟨s - 1 / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    change (s - 1 / 2) • v = (-(1 / 2 : ℝ)) • v + s • v
    rw [← add_smul]
    congr 1
    ring

theorem realVolume_add_centered_segment_nonneg
    [Measure.IsAddLeftInvariant (volume : Measure F)]
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F} {c : ℝ}
    (hv : T v = (c, 0)) (hc0 : 0 ≤ c) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2)) =
      volume.real C + c * volume.real (projection (T '' C)) := by
  rw [centered_segment_eq_singleton_add_origin, ← add_assoc, add_comm C, add_assoc]
  rw [Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
  simpa only [one_mul, measureReal_def] using
    realVolume_add_origin_segment_nonneg T hT hC hc hv hc0 (by norm_num : (0 : ℝ) ≤ 1)

/-- The centered-segment form used for the three quotient projections. -/
theorem realVolume_add_centered_segment
    [Measure.IsAddLeftInvariant (volume : Measure F)]
    (T : F ≃L[ℝ] (ℝ × E)) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) (hc : Convex ℝ C) {v : F}
    (hv : T v = (1, 0)) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2)) =
      volume.real C + volume.real (projection (T '' C)) := by
  rw [centered_segment_eq_singleton_add_origin, ← add_assoc, add_comm C, add_assoc]
  rw [Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
  simpa only [one_mul, measureReal_def] using
    realVolume_add_origin_segment T hT hC hc hv (by norm_num : (0 : ℝ) ≤ 1)

end VolumePolynomials.ProductExtrusion

end
end ExtrusionTransport

@[expose] public section PyramidVolume

/-!
# Pyramid volume from scaled product fibers

The pyramid is the actual image of a compact base and a closed parameter
interval. Tonelli's theorem and Haar scaling give its volume, including bases
of lower dimension. There is no simplex decomposition or polytope volume axiom.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Module
open scoped Pointwise ENNReal

namespace VolumePolynomials.PyramidVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial segments from the origin to a set. -/
def radialHull (A : Set E) : Set E :=
  (fun p : ℝ × E => p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ A)

theorem radialHull_compact {A : Set E} (hA : IsCompact A) : IsCompact (radialHull A) :=
  (isCompact_Icc.prod hA).image (by fun_prop)

theorem image_radialHull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) (A : Set E) :
    L '' radialHull A = radialHull (L '' A) := by
  ext y
  constructor
  · rintro ⟨z, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩, rfl⟩
    exact ⟨(r, L x), ⟨hr, ⟨x, hx, rfl⟩⟩, (map_smul L r x).symm⟩
  · rintro ⟨⟨r, z⟩, ⟨hr, ⟨x, hx, rfl⟩⟩, rfl⟩
    exact ⟨r • x, ⟨(r, x), ⟨hr, hx⟩, rfl⟩, map_smul L r x⟩

/-- Unit-height pyramid with its base in the first-coordinate-one hyperplane. -/
def unitPyramid (A : Set E) : Set (ℝ × E) :=
  (fun p : ℝ × E => (p.1, p.1 • p.2)) '' (Icc (0 : ℝ) 1 ×ˢ A)

theorem unitPyramid_compact {A : Set E} (hA : IsCompact A) :
    IsCompact (unitPyramid A) :=
  (isCompact_Icc.prod hA).image (by fun_prop)

theorem unitPyramid_fiber (A : Set E) (s : ℝ) :
    Prod.mk s ⁻¹' unitPyramid A = if s ∈ Icc (0 : ℝ) 1 then s • A else ∅ := by
  classical
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [ite_eq_left hs]
    ext y
    constructor
    · rintro ⟨⟨r, x⟩, ⟨hr, hx⟩, heq⟩
      have hrs : r = s := congrArg Prod.fst heq
      subst r
      exact ⟨x, hx, congrArg Prod.snd heq⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  · rw [ite_eq_right hs]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨r, x⟩, ⟨hr, hx⟩, heq⟩
    have hrs : r = s := congrArg Prod.fst heq
    exact hs (hrs ▸ hr)

/-- The sole scalar integral in the pyramid formula. -/
theorem lintegral_unit_pow (d : ℕ) :
    (∫⁻ s : ℝ in Icc 0 1, ENNReal.ofReal (s ^ d)) =
      ENNReal.ofReal (((d + 1 : ℕ) : ℝ)⁻¹) := by
  have hi : IntegrableOn (fun s : ℝ => s ^ d) (Icc (0 : ℝ) 1) :=
    (continuous_id.pow d).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun s : ℝ => s ^ d) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact pow_nonneg hs.1 d
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

section Measure

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

theorem unitPyramid_fiber_measure (A : Set E) (s : ℝ) :
    volume (Prod.mk s ⁻¹' unitPyramid A) =
      (Icc (0 : ℝ) 1).indicator
        (fun r => ENNReal.ofReal (r ^ finrank ℝ E) * volume A) s := by
  classical
  rw [unitPyramid_fiber]
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [ite_eq_left hs, Set.indicator_of_mem hs,
      Measure.addHaar_smul_of_nonneg volume hs.1]
  · simp only [ite_eq_right hs, measure_empty, Set.indicator_of_notMem hs]

/-- Actual product volume of a unit-height pyramid over any compact base. -/
theorem volume_unitPyramid {A : Set E} (hA : IsCompact A) :
    volume (unitPyramid A) =
      ENNReal.ofReal (((finrank ℝ E + 1 : ℕ) : ℝ)⁻¹) * volume A := by
  calc
    volume (unitPyramid A) = ∫⁻ s : ℝ, volume (Prod.mk s ⁻¹' unitPyramid A) :=
      Measure.prod_apply (unitPyramid_compact hA).measurableSet
    _ = ∫⁻ s : ℝ, (Icc (0 : ℝ) 1).indicator
        (fun r => ENNReal.ofReal (r ^ finrank ℝ E) * volume A) s :=
      lintegral_congr (unitPyramid_fiber_measure A)
    _ = ∫⁻ s : ℝ in Icc 0 1, ENNReal.ofReal (s ^ finrank ℝ E) * volume A :=
      lintegral_indicator measurableSet_Icc _
    _ = (∫⁻ s : ℝ in Icc 0 1, ENNReal.ofReal (s ^ finrank ℝ E)) * volume A :=
      lintegral_mul_const _ (by fun_prop)
    _ = ENNReal.ofReal (((finrank ℝ E + 1 : ℕ) : ℝ)⁻¹) * volume A := by
      rw [lintegral_unit_pow]

theorem realVolume_unitPyramid {A : Set E} (hA : IsCompact A) :
    volume.real (unitPyramid A) =
      (((finrank ℝ E + 1 : ℕ) : ℝ)⁻¹) * volume.real A := by
  simp only [measureReal_def, volume_unitPyramid hA, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- Scaling only the first coordinate, with no change to the base coordinates. -/
def axisMap (h : ℝ) : (ℝ × E) →ₗ[ℝ] ℝ × E :=
  (h • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).prodMap (LinearMap.id : E →ₗ[ℝ] E)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure
  (volume : Measure E)] in
@[simp] theorem axisMap_apply (h : ℝ) (p : ℝ × E) :
    axisMap h p = (h * p.1, p.2) := rfl

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem axisMap_det (h : ℝ) : LinearMap.det (axisMap (E := E) h) = h := by
  simp [axisMap, LinearMap.det_prodMap]

/-- Pyramid over A obtained by scaling the height coordinate of the unit pyramid. -/
def pyramid (h : ℝ) (A : Set E) : Set (ℝ × E) := axisMap h '' unitPyramid A

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure
  (volume : Measure E)] in
theorem pyramid_eq_parametric (h : ℝ) (A : Set E) :
    pyramid h A =
      (fun p : ℝ × E => (h * p.1, p.1 • p.2)) '' (Icc (0 : ℝ) 1 ×ˢ A) := by
  rw [pyramid, unitPyramid, Set.image_image]
  rfl

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure
  (volume : Measure E)] in
theorem radialHull_singleton_prod (h : ℝ) (A : Set E) :
    radialHull ({h} ×ˢ A) = pyramid h A := by
  rw [pyramid_eq_parametric]
  ext y
  constructor
  · rintro ⟨⟨r, ⟨s, x⟩⟩, ⟨hr, hs, hx⟩, rfl⟩
    change s = h at hs
    subst s
    exact ⟨(r, x), ⟨hr, hx⟩, Prod.ext (mul_comm h r) rfl⟩
  · rintro ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
    exact ⟨(r, (h, x)), ⟨hr, rfl, hx⟩, Prod.ext (mul_comm r h) rfl⟩

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem pyramid_compact {A : Set E} (hA : IsCompact A) (h : ℝ) :
    IsCompact (pyramid h A) :=
  (unitPyramid_compact hA).image (axisMap (E := E) h).continuous_of_finiteDimensional

/-- The height may be positive, negative, or zero. -/
theorem realVolume_pyramid {A : Set E} (hA : IsCompact A) (h : ℝ) :
    volume.real (pyramid h A) =
      (|h| / ((finrank ℝ E + 1 : ℕ) : ℝ)) * volume.real A := by
  change (volume (axisMap (E := E) h '' unitPyramid A)).toReal = _
  rw [Measure.addHaar_image_linearMap volume (axisMap (E := E) h), axisMap_det,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg h)]
  change |h| * volume.real (unitPyramid A) = _
  rw [realVolume_unitPyramid hA]
  ring

theorem realVolume_pyramid_nonneg {A : Set E} (hA : IsCompact A) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (pyramid h A) =
      (h / ((finrank ℝ E + 1 : ℕ) : ℝ)) * volume.real A := by
  simpa only [abs_of_nonneg hh] using realVolume_pyramid hA h

/-- A pyramid over an arbitrary compact subset of a coordinate hyperplane,
transported through an actual volume-preserving linear frame. -/
theorem realVolume_radialHull_of_frame
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F]
    (T : F ≃L[ℝ] ℝ × E) (hT : MeasurePreserving T volume volume)
    {C : Set F} (hC : IsCompact C) {h : ℝ}
    (hplane : ∀ x ∈ C, (T x).1 = h) :
    volume.real (radialHull C) =
      (|h| / ((finrank ℝ E + 1 : ℕ) : ℝ)) * volume.real (Prod.snd '' (T '' C)) := by
  have himage : T '' C = {h} ×ˢ (Prod.snd '' (T '' C)) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hplane x hx, ⟨T x, ⟨x, hx, rfl⟩, rfl⟩⟩
    · rintro ⟨hp, ⟨q, ⟨x, hx, rfl⟩, hq⟩⟩
      change p.1 = h at hp
      refine ⟨x, hx, Prod.ext ?_ hq⟩
      exact (hplane x hx).trans hp.symm
  calc
    volume.real (radialHull C) = volume.real (T '' radialHull C) :=
      (ProductExtrusion.realVolume_image_of_measurePreserving T hT _).symm
    _ = volume.real (radialHull (T '' C)) := by
      exact congrArg volume.real (image_radialHull T.toLinearMap C)
    _ = volume.real (pyramid h (Prod.snd '' (T '' C))) := by
      exact congrArg volume.real ((congrArg radialHull himage).trans
        (radialHull_singleton_prod h (Prod.snd '' (T '' C))))
    _ = _ := realVolume_pyramid ((hC.image T.continuous).image continuous_snd) h

/-- The same formula for an arbitrary continuous linear frame. Its fixed
positive Haar scalar is explicit, so no measure-preservation hypothesis is
needed. -/
theorem realVolume_radialHull_of_equiv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F]
    [IsAddHaarMeasure (volume : Measure F)]
    (T : F ≃L[ℝ] ℝ × E) {C : Set F} (hC : IsCompact C) {h : ℝ}
    (hplane : ∀ x ∈ C, (T x).1 = h) :
    volume.real (radialHull C) =
      ((LinearFrame.volumeFactor T : ℝ) * |h| / ((finrank ℝ E + 1 : ℕ) : ℝ)) *
        volume.real (Prod.snd '' (T '' C)) := by
  have himage : T '' C = {h} ×ˢ (Prod.snd '' (T '' C)) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hplane x hx, ⟨T x, ⟨x, hx, rfl⟩, rfl⟩⟩
    · rintro ⟨hp, ⟨q, ⟨x, hx, rfl⟩, hq⟩⟩
      change p.1 = h at hp
      refine ⟨x, hx, Prod.ext ?_ hq⟩
      exact (hplane x hx).trans hp.symm
  rw [LinearFrame.realVolume_eq_factor_mul_image T]
  have himageRadial : T '' radialHull C = radialHull (T '' C) :=
    image_radialHull T.toLinearMap C
  rw [himageRadial]
  have hrad := (congrArg radialHull himage).trans
    (radialHull_singleton_prod h (Prod.snd '' (T '' C)))
  rw [hrad, realVolume_pyramid ((hC.image T.continuous).image continuous_snd) h]
  ring

theorem frame_pyramid_constant_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F]
    [IsAddHaarMeasure (volume : Measure F)] (T : F ≃L[ℝ] ℝ × E) :
    0 < (LinearFrame.volumeFactor T : ℝ) / ((finrank ℝ E + 1 : ℕ) : ℝ) := by
  apply div_pos
  · exact_mod_cast LinearFrame.volumeFactor_pos T
  · positivity

end Measure
end VolumePolynomials.PyramidVolume

end
end PyramidVolume

end Papers.HeineShephard
