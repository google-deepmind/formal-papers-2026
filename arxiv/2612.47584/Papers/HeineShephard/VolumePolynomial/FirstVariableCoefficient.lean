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
public import Papers.HeineShephard.VolumePolynomial.PlanarMixedForm
public import Papers.HeineShephard.VolumePolynomial.PolynomialMergeCoefficient
public import Papers.HeineShephard.VolumePolynomial.PyramidVolume

namespace Papers.HeineShephard

@[expose] public section PlanarLinearExtrusion

/-!
# Extrusion in an arbitrary planar direction

The determinant-coordinate version avoids normalization by the Euclidean
length of the direction. The area increment is the one-dimensional Lebesgue
measure of the image under `x ↦ det(v,x)`. It follows from the horizontal
fiber theorem by a determinant-one linear change of coordinates.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise ENNReal

namespace VolumePolynomials.PlanarExtrusion

/-- Real plane for the segment and corner constructions. -/
abbrev Plane := ℝ × ℝ

/-- The standard oriented planar determinant. -/
def determinant (v x : Plane) : ℝ := v.1 * x.2 - v.2 * x.1

/-- The closed segment from the origin to `v`. -/
def originSegment (v : Plane) : Set Plane := (fun s : ℝ => s • v) '' Icc 0 1

/-- The length-one centered parameter interval in direction `v`. -/
def centeredSegment (v : Plane) : Set Plane :=
  (fun s : ℝ => s • v) '' Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)

/-- The linear map with columns `v` and `w`. -/
def frameMap (v w : Plane) : Plane →ₗ[ℝ] Plane where
  toFun p := p.1 • v + p.2 • w
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' := by
    intro a x
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add,
      RingHom.id_apply]

theorem frameMap_det (v w : Plane) : LinearMap.det (frameMap v w) = determinant v w := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, frameMap, determinant, mul_comm]

theorem exists_unit_frame {v : Plane} (hv : v ≠ 0) :
    ∃ w : Plane, determinant v w = 1 := by
  by_cases h : v.1 = 0
  · have h₂ : v.2 ≠ 0 := by
      intro hz
      apply hv
      exact Prod.ext h hz
    refine ⟨(-(v.2)⁻¹, 0), ?_⟩
    simp [determinant, h, h₂]
  · refine ⟨(0, (v.1)⁻¹), ?_⟩
    simp [determinant, h]

/-- A determinant-one frame is an actual linear equivalence. -/
def frameEquiv (v w : Plane) (hw : determinant v w = 1) : Plane ≃ₗ[ℝ] Plane :=
  (frameMap v w).equivOfDetNeZero (by rw [frameMap_det, hw]; exact one_ne_zero)

@[simp] theorem frameEquiv_apply (v w : Plane) (hw : determinant v w = 1) (x : Plane) :
    frameEquiv v w hw x = x.1 • v + x.2 • w := rfl

theorem frameEquiv_det (v w : Plane) (hw : determinant v w = 1) :
    LinearMap.det (frameEquiv v w hw : Plane →ₗ[ℝ] Plane) = 1 := by
  change LinearMap.det (frameMap v w) = 1
  rw [frameMap_det, hw]

theorem determinant_frame (v w : Plane) (hw : determinant v w = 1) (x : Plane) :
    determinant v (frameEquiv v w hw x) = x.2 := by
  rw [frameEquiv_apply]
  have h : determinant v (x.1 • v + x.2 • w) = x.2 * determinant v w := by
    simp only [determinant, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    ring
  rw [h, hw, mul_one]

theorem inverse_frame_snd (v w : Plane) (hw : determinant v w = 1) (x : Plane) :
    ((frameEquiv v w hw).symm x).2 = determinant v x := by
  simpa only [LinearEquiv.apply_symm_apply] using
    (determinant_frame v w hw ((frameEquiv v w hw).symm x)).symm

theorem frame_image_horizontal (v w : Plane) (hw : determinant v w = 1) :
    frameEquiv v w hw '' horizontal 1 = originSegment v := by
  ext x
  constructor
  · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    change z = 0 at hz
    subst z
    refine ⟨s, hs, ?_⟩
    simp
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(s, 0), ⟨hs, rfl⟩, ?_⟩
    simp

theorem area_image_linear (f : Plane →ₗ[ℝ] Plane) (C : Set Plane) :
    volume.real (f '' C) = |LinearMap.det f| * volume.real C := by
  simp only [measureReal_def]
  rw [Measure.addHaar_image_linearMap volume f C, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Transport of the horizontal extrusion theorem by a determinant-one map. -/
theorem area_add_linear_horizontal
    {C : Set Plane} (hC : IsCompact C) (hc : Convex ℝ C)
    (e : Plane ≃ₗ[ℝ] Plane) (he : LinearMap.det (e : Plane →ₗ[ℝ] Plane) = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (C + e '' horizontal t) =
      volume.real C + t * volume.real (projection (e.symm '' C)) := by
  let D : Set Plane := e.symm '' C
  have hD : IsCompact D := hC.image e.symm.toContinuousLinearEquiv.continuous
  have hcD : Convex ℝ D := hc.linear_image (e.symm : Plane →ₗ[ℝ] Plane)
  have hDC : e '' D = C := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hzx⟩
      have hz' : z = x := by simpa only [LinearEquiv.apply_symm_apply] using hzx
      exact hz' ▸ hz
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  have hsum : e '' (D + horizontal t) = C + e '' horizontal t := by
    rw [Set.image_add e, hDC]
  have harea : ∀ S : Set Plane, volume.real (e '' S) = volume.real S := by
    intro S
    simpa [he] using area_image_linear (e : Plane →ₗ[ℝ] Plane) S
  calc
    volume.real (C + e '' horizontal t) = volume.real (D + horizontal t) := by
      rw [← hsum, harea]
    _ = volume.real D + t * volume.real (projection D) := area_add_horizontal hD hcD ht
    _ = volume.real C + t * volume.real (projection D) := by
      rw [← harea D, hDC]

/-- Arbitrary-direction planar extrusion, including the zero direction. -/
theorem area_add_originSegment {C : Set Plane} (hC : IsCompact C) (hc : Convex ℝ C)
    (v : Plane) :
    volume.real (C + originSegment v) =
      volume.real C + volume.real (determinant v '' C) := by
  by_cases hv : v = 0
  · subst v
    have hseg : originSegment (0 : Plane) = {0} := by
      simp [originSegment]
    have hproj : volume.real (determinant (0 : Plane) '' C) = 0 := by
      have hsub : determinant (0 : Plane) '' C ⊆ {0} := by
        rintro x ⟨y, hy, rfl⟩
        simp [determinant]
      have hm : volume (determinant (0 : Plane) '' C) = 0 :=
        measure_mono_null hsub (measure_singleton 0)
      simp [measureReal_def, hm]
    simp [hseg, hproj, Set.singleton_zero]
  · obtain ⟨w, hw⟩ := exists_unit_frame hv
    have hproj : projection ((frameEquiv v w hw).symm '' C) = determinant v '' C := by
      rw [projection, Set.image_image]
      congr 1
      funext x
      exact inverse_frame_snd v w hw x
    have h := area_add_linear_horizontal hC hc (frameEquiv v w hw)
      (frameEquiv_det v w hw) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [frame_image_horizontal, hproj, one_mul] using h

theorem centeredSegment_eq_translate (v : Plane) :
    centeredSegment v = {(-(1 / 2 : ℝ)) • v} + originSegment v := by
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

/-- Centering a segment changes no area; this is the zonotope-ready form. -/
theorem area_add_centeredSegment {C : Set Plane} (hC : IsCompact C) (hc : Convex ℝ C)
    (v : Plane) :
    volume.real (C + centeredSegment v) =
      volume.real C + volume.real (determinant v '' C) := by
  rw [centeredSegment_eq_translate, ← add_assoc, add_comm C, add_assoc]
  rw [Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]
  simpa only [measureReal_def] using area_add_originSegment hC hc v

end VolumePolynomials.PlanarExtrusion

end
end PlanarLinearExtrusion

@[expose] public section PlanarZonotope

/-!
# Area and directional widths of arbitrary finite planar zonotopes

These are identities for Lebesgue measure of actual Minkowski sums of actual
segments. Repeated, collinear, and zero generating vectors are all allowed.
The only geometric input is the extrusion theorem proved from Fubini.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarExtrusion

/-- Length is additive under Minkowski addition of nonempty compact intervals. -/
theorem length_add_compact_convex {S T : Set ℝ}
    (hS : IsCompact S) (hSc : Convex ℝ S) (hSn : S.Nonempty)
    (hT : IsCompact T) (hTc : Convex ℝ T) (hTn : T.Nonempty) :
    volume.real (S + T) = volume.real S + volume.real T := by
  have hs : S = Icc (sInf S) (sSup S) :=
    eq_Icc_of_connected_compact ⟨hSn, Real.convex_iff_isPreconnected.mp hSc⟩ hS
  have ht : T = Icc (sInf T) (sSup T) :=
    eq_Icc_of_connected_compact ⟨hTn, Real.convex_iff_isPreconnected.mp hTc⟩ hT
  have hab : sInf S ≤ sSup S := csInf_le_csSup hSn hS.bddBelow hS.bddAbove
  have hcd : sInf T ≤ sSup T := csInf_le_csSup hTn hT.bddBelow hT.bddAbove
  rw [hs, ht, Icc_add_Icc hab hcd, Real.volume_real_Icc_of_le (add_le_add hab hcd),
    Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hcd]
  ring

/-- Determinant in the second entry, bundled as a linear map. -/
def determinantMap (v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := determinant v
  map_add' := by
    intro x y
    simp only [determinant, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' := by
    intro a x
    simp only [determinant, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem determinantMap_apply (v x : Plane) : determinantMap v x = determinant v x := rfl

theorem continuous_determinant (v : Plane) : Continuous (determinant v) :=
  (continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst)

theorem centeredSegment_compact (v : Plane) : IsCompact (centeredSegment v) :=
  isCompact_Icc.image (continuous_id.smul continuous_const)

theorem centeredSegment_convex (v : Plane) : Convex ℝ (centeredSegment v) :=
  (convex_Icc _ _).linear_image (LinearMap.toSpanSingleton ℝ Plane v)

theorem zero_mem_centeredSegment (v : Plane) : (0 : Plane) ∈ centeredSegment v := by
  refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp

theorem length_image_mul (k : ℝ) (S : Set ℝ) :
    volume.real ((fun s : ℝ => k * s) '' S) = |k| * volume.real S := by
  have h := congrArg ENNReal.toReal
    (Measure.addHaar_image_linearMap (volume : Measure ℝ)
      (k • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) S)
  simpa [measureReal_def, LinearMap.det_ring, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg k)] using h

theorem length_determinant_centeredSegment (v w : Plane) :
    volume.real (determinant v '' centeredSegment w) = |determinant v w| := by
  have himage : determinant v '' centeredSegment w =
      (fun s : ℝ => determinant v w * s) '' Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    rw [centeredSegment, Set.image_image]
    congr 1
    funext s
    simp only [determinant, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [himage, length_image_mul]
  norm_num

/-- The finite Minkowski sum of centered generating segments. -/
def zonotope : List Plane → Set Plane
  | [] => {0}
  | v :: vs => zonotope vs + centeredSegment v

@[simp] theorem zonotope_singleton (v : Plane) : zonotope [v] = centeredSegment v := by
  simp [zonotope, Set.singleton_zero]

theorem zonotope_append (xs ys : List Plane) :
    zonotope (xs ++ ys) = zonotope xs + zonotope ys := by
  induction xs with
  | nil => simp [zonotope, Set.singleton_zero]
  | cons v xs ih => simp [zonotope, ih, add_comm, add_left_comm]

theorem zonotope_range_succ (u : ℕ → Plane) (N : ℕ) :
    zonotope ((List.range (N + 1)).map u) =
      zonotope ((List.range N).map u) + centeredSegment (u N) := by
  simp [List.range_succ, List.map_append, zonotope_append]

theorem zonotope_compact (vs : List Plane) : IsCompact (zonotope vs) := by
  induction vs with
  | nil => exact isCompact_singleton
  | cons v vs ih => exact ih.add (centeredSegment_compact v)

theorem zonotope_convex (vs : List Plane) : Convex ℝ (zonotope vs) := by
  induction vs with
  | nil => exact convex_singleton 0
  | cons v vs ih => exact ih.add (centeredSegment_convex v)

theorem zero_mem_zonotope (vs : List Plane) : (0 : Plane) ∈ zonotope vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      exact ⟨0, ih, 0, zero_mem_centeredSegment v, zero_add 0⟩

theorem determinant_width_zonotope (v : Plane) (vs : List Plane) :
    volume.real (determinant v '' zonotope vs) =
      (vs.map (fun w => |determinant v w|)).sum := by
  induction vs with
  | nil => simp [zonotope, determinant, measureReal_def]
  | cons w vs ih =>
      change volume.real (determinantMap v '' (zonotope vs + centeredSegment w)) = _
      rw [Set.image_add (determinantMap v)]
      have hlen := length_add_compact_convex
        ((zonotope_compact vs).image (continuous_determinant v))
        ((zonotope_convex vs).linear_image (determinantMap v))
        ((show (zonotope vs).Nonempty from ⟨0, zero_mem_zonotope vs⟩).image _)
        ((centeredSegment_compact w).image (continuous_determinant v))
        ((centeredSegment_convex w).linear_image (determinantMap v))
        ((show (centeredSegment w).Nonempty from ⟨0, zero_mem_centeredSegment w⟩).image _)
      change volume.real (determinant v '' zonotope vs + determinant v '' centeredSegment w) = _
      rw [hlen]
      rw [ih, length_determinant_centeredSegment]
      simp [add_comm]

/-- Sum of absolute determinants over every unordered pair of occurrences. -/
def pairArea : List Plane → ℝ
  | [] => 0
  | v :: vs => pairArea vs + (vs.map (fun w => |determinant v w|)).sum

theorem pairArea_append_singleton (vs : List Plane) (w : Plane) :
    pairArea (vs ++ [w]) = pairArea vs + (vs.map (fun v => |determinant v w|)).sum := by
  induction vs with
  | nil => simp [pairArea]
  | cons v vs ih =>
      simp only [List.cons_append, pairArea, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
      ring

theorem list_sum_map_range (f : ℕ → ℝ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => simp [List.range_succ, List.map_append, List.sum_append,
      Finset.sum_range_succ, ih]

theorem pairArea_range_succ (u : ℕ → Plane) (N : ℕ) :
    pairArea ((List.range (N + 1)).map u) = pairArea ((List.range N).map u) +
      ∑ i ∈ Finset.range N, |determinant (u i) (u N)| := by
  simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
    pairArea_append_singleton, List.map_map, Function.comp_def, list_sum_map_range]

theorem pairArea_range (u : ℕ → Plane) (N : ℕ) :
    pairArea ((List.range N).map u) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, |determinant (u i) (u j)| := by
  induction N with
  | zero => simp [pairArea]
  | succ N ih => rw [pairArea_range_succ, Finset.sum_range_succ, ih]

/-- The exact planar zonotope area identity, with no general-position assumption. -/
theorem area_zonotope (vs : List Plane) : volume.real (zonotope vs) = pairArea vs := by
  induction vs with
  | nil => simp [zonotope, pairArea, measureReal_def]
  | cons v vs ih =>
      rw [zonotope, area_add_centeredSegment (zonotope_compact vs) (zonotope_convex vs),
        ih, determinant_width_zonotope, pairArea]

theorem area_zonotope_range (u : ℕ → Plane) (N : ℕ) :
    volume.real (zonotope ((List.range N).map u)) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, |determinant (u i) (u j)| := by
  rw [area_zonotope, pairArea_range]

theorem determinant_width_zonotope_range (v : Plane) (u : ℕ → Plane) (N : ℕ) :
    volume.real (determinant v '' zonotope ((List.range N).map u)) =
      ∑ i ∈ Finset.range N, |determinant v (u i)| := by
  rw [determinant_width_zonotope, List.map_map, list_sum_map_range]
  rfl

end VolumePolynomials.PlanarExtrusion

end
end PlanarZonotope

@[expose] public section PlanarCornerInequality

/-! # The universal planar corner inequality

This proves the corner representation for compact convex planar sets, including
degenerate sets. The proof uses the actual mixed-area form and coordinate
segment extrusion. The width-zero formal differences lie in a negative
orthogonal hyperplane, where ordinary Cauchy--Schwarz applies.
-/

noncomputable section
open Set MeasureTheory Module LinearMap
open scoped BigOperators Pointwise

namespace VolumePolynomials

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem bilinear_corner_inequality (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (e : V)
    (hneg : ∀ x, B x e = 0 → B x x ≤ 0)
    (s t p q : V) (hss : B s s = 0) (htt : B t t = 0)
    (hst : 2 * B s t = 1) (w h w' h' : ℝ)
    (hps : 2 * B p s = h) (hpt : 2 * B p t = w)
    (hqs : 2 * B q s = h') (hqt : 2 * B q t = w') :
    2 * B p q ≥ w * h' + h * w' -
      2 * Real.sqrt ((w * h - B p p) * (w' * h' - B q q)) := by
  let r := s + t
  let x := w • s + h • t - p
  let y := w' • s + h' • t - q
  have hst' : B s t = 1 / 2 := by linarith
  have hps' : B p s = h / 2 := by linarith
  have hpt' : B p t = w / 2 := by linarith
  have hqs' : B q s = h' / 2 := by linarith
  have hqt' : B q t = w' / 2 := by linarith
  have hts : B t s = 1 / 2 := (hB t s).trans hst'
  have hsp : B s p = h / 2 := (hB s p).trans hps'
  have htp : B t p = w / 2 := (hB t p).trans hpt'
  have hsq : B s q = h' / 2 := (hB s q).trans hqs'
  have htq : B t q = w' / 2 := (hB t q).trans hqt'
  have hrr : B r r = 1 := by
    simp only [r, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hss, htt, hst', hts]
    norm_num
  have hxr : B x r = 0 := by
    simp only [x, r, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, hss, htt, hst', hts, hps', hpt']
    ring
  have hyr : B y r = 0 := by
    simp only [y, r, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, hss, htt, hst', hts, hqs', hqt']
    ring
  have hxx : B x x = B p p - w * h := by
    simp only [x, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      hss, htt, hst', hts, hsp, htp, hps', hpt']
    ring
  have hyy : B y y = B q q - w' * h' := by
    simp only [y, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      hss, htt, hst', hts, hsq, htq, hqs', hqt']
    ring
  have hxy : B x y = B p q - (w * h' + h * w') / 2 := by
    simp only [x, y, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      hss, htt, hst', hts, hsq, htq, hps', hpt']
    ring
  have hnegR : ∀ z, B z r = 0 → B z z ≤ 0 := fun z hz =>
    bilinear_nonpos_on_positive_orthogonal B hB e hneg (by rw [hrr]; norm_num) hz
  have hcs := bilinear_negative_cauchy_schwarz B hB r hnegR x y hxr hyr
  rw [hxx, hyy, hxy] at hcs
  have hcs' : (B p q - (w * h' + h * w') / 2) ^ 2 ≤
      (w * h - B p p) * (w' * h' - B q q) := by nlinarith
  have hsqrt := Real.sqrt_le_sqrt hcs'
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  have hlo := (neg_le_neg hsqrt).trans
    (neg_abs_le (B p q - (w * h' + h * w') / 2))
  linarith

end VolumePolynomials

namespace VolumePolynomials.PlanarCorner

open PlanarExtrusion PlanarMixedForm

/-- Centred segment with displacement v bundled as a convex body. -/
def segmentBody (v : Plane) : ConvexBody Plane where
  carrier := centeredSegment v
  convex' := centeredSegment_convex v
  isCompact' := centeredSegment_compact v
  nonempty' := ⟨0, zero_mem_centeredSegment v⟩

/-- Horizontal centred segment of length one. -/
def unitX : ConvexBody Plane := segmentBody (1, 0)
/-- Vertical centred segment of length one. -/
def unitY : ConvexBody Plane := segmentBody (0, 1)

/-- Literal Lebesgue length of the horizontal projection. -/
def width (P : ConvexBody Plane) : ℝ := volume.real (Prod.fst '' (P : Set Plane))

/-- Literal Lebesgue length of the vertical projection. -/
def height (P : ConvexBody Plane) : ℝ := volume.real (Prod.snd '' (P : Set Plane))

theorem plane_finrank : finrank ℝ Plane = 2 := by simp [Plane]

theorem area_segmentBody (v : Plane) : volume.real (segmentBody v : Set Plane) = 0 := by
  change volume.real (centeredSegment v) = 0
  simpa only [zonotope_singleton, pairArea, List.map_nil,
    List.sum_nil, add_zero] using area_zonotope [v]

theorem twice_mixedArea_segment (P : ConvexBody Plane) (v : Plane) :
    2 * mixedArea volume P (segmentBody v) = volume.real (determinant v '' (P : Set Plane)) := by
  have h := area_add_centeredSegment P.isCompact P.convex v
  have hp := area_add volume plane_finrank P (segmentBody v)
  rw [area_segmentBody, add_zero] at hp
  change volume.real ((P + segmentBody v : ConvexBody Plane) : Set Plane) = _ at h
  linarith

theorem twice_mixedArea_unitX (P : ConvexBody Plane) :
    2 * mixedArea volume P unitX = height P := by
  have hd : determinant (1, 0) = Prod.snd := by
    funext x
    simp [determinant]
  rw [unitX, twice_mixedArea_segment, hd]
  rfl

theorem twice_mixedArea_unitY (P : ConvexBody Plane) :
    2 * mixedArea volume P unitY = width P := by
  rw [unitY, twice_mixedArea_segment]
  have himage : determinant (0, 1) '' (P : Set Plane) =
      (fun r : ℝ => (-1) * r) '' (Prod.fst '' (P : Set Plane)) := by
    rw [Set.image_image]
    congr 1
    funext x
    simp [determinant]
  rw [himage, length_image_mul]
  norm_num [width]

theorem twice_mixedArea_axes : 2 * mixedArea volume unitX unitY = 1 := by
  rw [mixedArea_symm, unitX, twice_mixedArea_segment]
  change volume.real (determinant (1, 0) '' centeredSegment (0, 1)) = 1
  rw [length_determinant_centeredSegment]
  norm_num [determinant]

/-- The corner representation without a nondegeneracy, polygonality, or normalization
assumption. All areas and widths retain their ordinary geometric meanings. -/
theorem mixedArea_corner_inequality (P Q : ConvexBody Plane) :
    2 * mixedArea volume P Q ≥ width P * height Q + height P * width Q -
      2 * Real.sqrt ((width P * height P - volume.real (P : Set Plane)) *
        (width Q * height Q - volume.real (Q : Set Plane))) := by
  let K : Fin 4 → ConvexBody Plane := ![P, Q, unitX, unitY]
  let B := form volume K
  let p : Fin 4 → ℝ := Pi.single 0 1
  let q : Fin 4 → ℝ := Pi.single 1 1
  let s : Fin 4 → ℝ := Pi.single 2 1
  let t : Fin 4 → ℝ := Pi.single 3 1
  have hK0 : K 0 = P := rfl
  have hK1 : K 1 = Q := rfl
  have hK2 : K 2 = unitX := rfl
  have hK3 : K 3 = unitY := rfl
  have hentry : 0 < mixedArea volume (K 2) (K 3) := by
    change 0 < mixedArea volume unitX unitY
    linarith [twice_mixedArea_axes]
  have hpositive := form_one_positive_of_entry volume K 2 3 hentry
  have hneg : ∀ x, B x (fun _ => 1) = 0 → B x x ≤ 0 :=
    form_nonpositive_on_orthogonal volume plane_finrank K hpositive
  have hss : B s s = 0 := by
    simp only [B, s, form_single, hK2]
    rw [mixedArea_diagonal volume plane_finrank, unitX, area_segmentBody]
  have htt : B t t = 0 := by
    simp only [B, t, form_single, hK3]
    rw [mixedArea_diagonal volume plane_finrank, unitY, area_segmentBody]
  have hst : 2 * B s t = 1 := by
    simpa only [B, s, t, form_single, hK2, hK3]
      using twice_mixedArea_axes
  have hps : 2 * B p s = height P := by
    simpa only [B, p, s, form_single, hK0, hK2]
      using twice_mixedArea_unitX P
  have hpt : 2 * B p t = width P := by
    simpa only [B, p, t, form_single, hK0, hK3]
      using twice_mixedArea_unitY P
  have hqs : 2 * B q s = height Q := by
    simpa only [B, q, s, form_single, hK1, hK2]
      using twice_mixedArea_unitX Q
  have hqt : 2 * B q t = width Q := by
    simpa only [B, q, t, form_single, hK1, hK3]
      using twice_mixedArea_unitY Q
  have h := bilinear_corner_inequality B (form_symmetric volume K) (fun _ => 1)
    hneg s t p q hss htt hst (width P) (height P) (width Q) (height Q) hps hpt hqs hqt
  simpa only [B, p, q, form_single, hK0, hK1,
    mixedArea_diagonal volume plane_finrank] using h

end VolumePolynomials.PlanarCorner

end
end PlanarCornerInequality

@[expose] public section FirstVariableCoefficient

/-! # Extracting the first added-body coefficient by actual differentiation

The coefficient in the first variable is a polynomial in all the remaining
variables. Its evaluation is the genuine derivative at zero, and its
squarefree coefficient is the squarefree coefficient of the original volume
polynomial. These identities justify coefficient extraction after first
variation without any assumption about a mixed-volume functional.
-/

noncomputable section
open Set Filter MeasureTheory Module MvPolynomial
open scoped BigOperators Pointwise Topology

namespace VolumePolynomials

/-- Coefficient of degree one in the first variable as a polynomial in the remaining variables. -/
def firstVariableCoefficient {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial (Fin n) ℝ := (MvPolynomial.finSuccEquiv ℝ n p).coeff 1

theorem firstVariableCoefficient_coeff {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (m : Fin n →₀ ℕ) :
    (firstVariableCoefficient p).coeff m = p.coeff (m.cons 1) :=
  MvPolynomial.finSuccEquiv_coeff_coeff m p 1

theorem squarefreeExponent_cons (n : ℕ) :
    (squarefreeExponent n).cons 1 = squarefreeExponent (n + 1) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem firstVariableCoefficient_squarefree {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    (firstVariableCoefficient p).coeff (squarefreeExponent n) =
      p.coeff (squarefreeExponent (n + 1)) := by
  rw [firstVariableCoefficient_coeff, squarefreeExponent_cons]

theorem hasDerivAt_eval_firstVariableCoefficient {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (t : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (Fin.cons s t) p)
      (MvPolynomial.eval t (firstVariableCoefficient p)) 0 := by
  let q : Polynomial ℝ :=
    Polynomial.map (MvPolynomial.eval t) (MvPolynomial.finSuccEquiv ℝ n p)
  have he (s : ℝ) : q.eval s = MvPolynomial.eval (Fin.cons s t) p :=
    (MvPolynomial.eval_eq_eval_mv_eval' t s p).symm
  have hd : q.derivative.eval 0 = MvPolynomial.eval t (firstVariableCoefficient p) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one, q,
      Polynomial.coeff_map, firstVariableCoefficient]
  simpa only [he, hd] using q.hasDerivAt 0

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem volumePolynomial_eval_cons {n : ℕ} (A : ConvexBody E)
    (K : Fin n → ConvexBody E) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    {s : ℝ} (hs : 0 ≤ s) :
    MvPolynomial.eval (Fin.cons s t) (volumePolynomial μ (Fin.cons A K)) =
      μ.real ((↑(∑ i, t i • K i) : Set E) + s • (A : Set E)) := by
  rw [volumePolynomial_eval μ (Fin.cons A K) (Fin.cons s t)
    (by intro i; exact Fin.cases hs ht i)]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ConvexBody.coe_add,
    ConvexBody.coe_smul, add_comm]

/-- A genuine right derivative of actual Minkowski volume identifies the
first-variable coefficient, for every fixed nonnegative background tuple. -/
theorem eval_firstVariableCoefficient_eq_of_volume_derivative {n : ℕ}
    (A : ConvexBody E) (K : Fin n → ConvexBody E)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {c : ℝ}
    (hc : HasDerivWithinAt
      (fun s : ℝ => μ.real ((↑(∑ i, t i • K i) : Set E) + s • (A : Set E))) c (Ioi 0) 0) :
    MvPolynomial.eval t (firstVariableCoefficient (volumePolynomial μ (Fin.cons A K))) = c := by
  let p := volumePolynomial μ (Fin.cons A K)
  have hp := (hasDerivAt_eval_firstVariableCoefficient p t).hasDerivWithinAt
    (s := Ioi (0 : ℝ))
  have he := volumePolynomial_eval_cons μ A K t ht (s := 0) le_rfl
  have hv : HasDerivWithinAt
      (fun s : ℝ => μ.real ((↑(∑ i, t i • K i) : Set E) + s • (A : Set E)))
      (MvPolynomial.eval t (firstVariableCoefficient p)) (Ioi 0) 0 :=
    hp.congr (fun s hs => (volumePolynomial_eval_cons μ A K t ht hs.le).symm) he.symm
  have h₁ := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hv
  have h₂ := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mp hc
  exact tendsto_nhds_unique h₁ h₂

end Volume
end VolumePolynomials

end
end FirstVariableCoefficient

end Papers.HeineShephard
