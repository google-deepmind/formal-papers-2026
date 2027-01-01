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
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.LinearFrame
public import Papers.HeineShephard.VolumePolynomial.PolynomialCoordinates
public import Papers.HeineShephard.VolumePolynomial.PyramidVolume

namespace Papers.HeineShephard

@[expose] public section OneBody

/-!
# The complete one-body realization locus

This is the one-body case of Theorem 1, for every positive dimension. It is
proved directly with Lebesgue volume and a dilated unit cube. No mixed-volume
existence theorem is assumed.
-/

noncomputable section

open Set MeasureTheory Finset
open scoped Pointwise BigOperators

namespace VolumePolynomials

/-- Unique degree-d exponent vector in one variable. -/
def oneIndex (d : ℕ) : MultiIndex 1 d :=
  ⟨fun _ => ⟨d, Nat.lt_succ_self d⟩, by simp⟩

theorem oneIndex_unique {d : ℕ} (α : MultiIndex 1 d) : α = oneIndex d := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [oneIndex] using α.property

instance uniqueOneIndex (d : ℕ) : Unique (MultiIndex 1 d) where
  default := oneIndex d
  uniq := oneIndex_unique

@[simp] theorem evaluate_oneVariable {d : ℕ} (c : Coefficients 1 d) (t : Fin 1 → ℝ) :
    evaluate c t = c (oneIndex d) * t 0 ^ d := by
  have hdefault : (default : MultiIndex 1 d) = oneIndex d := oneIndex_unique _
  simp only [evaluate, Fintype.sum_unique, hdefault, oneIndex, Fin.prod_univ_one]

theorem sum_coefficients_oneVariable {d : ℕ} (c : Coefficients 1 d) :
    ∑ α, c α = c (oneIndex d) := by
  exact Fintype.sum_unique c

/-- Unit coordinate cube from zero to one as a convex body. -/
def unitCube (d : ℕ) : Body d where
  carrier := Set.Icc 0 1
  convex' := convex_Icc _ _
  isCompact' := isCompact_Icc
  nonempty' := ⟨0, le_rfl, by intro i; exact zero_le_one⟩

@[simp] theorem bodyVolume_unitCube (d : ℕ) : bodyVolume (unitCube d) = 1 := by
  change (volume (Set.Icc (0 : Space d) 1)).toReal = 1
  simp

theorem exists_body_of_volume {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    ∃ K : Body d, bodyVolume K = a := by
  refine ⟨(a ^ (d : ℝ)⁻¹) • unitCube d, ?_⟩
  rw [bodyVolume_smul _ (Real.rpow_nonneg ha _), bodyVolume_unitCube, mul_one]
  exact Real.rpow_inv_natCast_pow ha hd.ne'

/-- Every nonnegative coefficient, including zero, is realized by one compact
convex body in every positive dimension. -/
theorem oneBody_realizable_iff {d : ℕ} (hd : 0 < d) (c : Coefficients 1 d) :
    c ∈ VolumeLocus 1 d ↔ 0 ≤ c (oneIndex d) := by
  constructor
  · rintro ⟨K, hK⟩
    simpa only [sum_coefficients_oneVariable] using hK.sum_coefficients_nonneg
  · intro hc
    obtain ⟨K, hK⟩ := exists_body_of_volume hd hc
    refine ⟨fun _ => K, fun t ht => ?_⟩
    simp only [volumeFunction, weightedSum, Fin.sum_univ_one, evaluate_oneVariable]
    rw [bodyVolume_smul _ (ht 0), hK, mul_comm]

theorem oneBody_realizable_iff_coefficients_nonneg {d : ℕ} (hd : 0 < d)
    (c : Coefficients 1 d) : c ∈ VolumeLocus 1 d ↔ ∀ α, 0 ≤ c α := by
  rw [oneBody_realizable_iff hd]
  exact ⟨fun h α => oneIndex_unique α ▸ h, fun h => h _⟩

end VolumePolynomials

end
end OneBody

@[expose] public section BodyFrames

/-!
# Normalizing segment frames by their actual volume

A finite family of segments is the linear image of a unit cube after
independent translations. A volume-one hypothesis therefore forces the
column map to have determinant modulus one and supplies an invertible
normalizing map. No mixed-volume or determinant formula is assumed.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials

section Segments
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Closed line segment joining the two endpoints as a convex body. -/
def segmentBody (a b : E) : ConvexBody E where
  carrier := segment ℝ a b
  convex' := convex_segment a b
  isCompact' := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  nonempty' := ⟨a, left_mem_segment ℝ a b⟩

@[simp] theorem coe_segmentBody (a b : E) :
    (segmentBody a b : Set E) = segment ℝ a b := rfl

@[simp] theorem translate_segmentBody (v a b : E) :
    translateBody v (segmentBody a b) = segmentBody (v + a) (v + b) := by
  apply ConvexBody.ext
  simp only [coe_translateBody, coe_segmentBody, vadd_segment, vadd_eq_add]

@[simp] theorem map_segmentBody (f : E →L[ℝ] F) (a b : E) :
    mapBody f (segmentBody a b) = segmentBody (f a) (f b) := by
  apply ConvexBody.ext
  exact image_segment ℝ f.toLinearMap.toAffineMap a b

theorem body_eq_segmentBody {K : ConvexBody E} {a b : E}
    (h : (K : Set E) = segment ℝ a b) : K = segmentBody a b :=
  ConvexBody.ext h

end Segments

/-- Unit coordinate segment from zero to the ith basis vector. -/
def coordinateSegment {d : ℕ} (i : Fin d) : Body d :=
  segmentBody 0 (Pi.single i 1)

@[simp] theorem zero_mem_coordinateSegment {d : ℕ} (i : Fin d) :
    (0 : Space d) ∈ coordinateSegment i := left_mem_segment ℝ _ _

theorem linearHull_segmentBody_zero {d : ℕ} (v : Space d) :
    linearHull (segmentBody 0 v) = ℝ ∙ v := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    exact (Submodule.convex (ℝ ∙ v)).segment_subset
      (Submodule.zero_mem _) (Submodule.mem_span_singleton_self v)
  · apply Submodule.span_le.mpr
    intro x hx
    have h : x = v := Set.mem_singleton_iff.mp hx
    rw [h]
    exact mem_linearHull (right_mem_segment ℝ (0 : Space d) v)

theorem linearHull_coordinateSegment_pair {d : ℕ} (i j : Fin d) :
    linearHull (coordinateSegment i + coordinateSegment j) =
      Submodule.span ℝ {Pi.single i (1 : ℝ), Pi.single j 1} := by
  rw [linearHull_add (zero_mem_coordinateSegment i) (zero_mem_coordinateSegment j)]
  simp only [coordinateSegment, linearHull_segmentBody_zero, ← Submodule.span_union,
    Set.singleton_union]

theorem finrank_coordinateSegment_pair {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    finrank ℝ (linearHull (coordinateSegment i + coordinateSegment j)) = 2 := by
  have hli : LinearIndependent ℝ ![(Pi.single i (1 : ℝ) : Space d), Pi.single j 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    constructor
    · have hi := congrFun h i
      simpa [Pi.single_apply, hij, hij.symm] using hi
    · have hj := congrFun h j
      simpa [Pi.single_apply, hij, hij.symm] using hj
  rw [linearHull_coordinateSegment_pair]
  have hrange : Set.range ![(Pi.single i (1 : ℝ) : Space d), Pi.single j 1] =
      {(Pi.single i (1 : ℝ) : Space d), Pi.single j 1} := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hdim := finrank_span_eq_card hli
  rw [hrange] at hdim
  simpa only [Fintype.card_fin] using hdim

/-- The volume test against two coordinate segments has its literal geometric
meaning: the body has zero remaining coordinate after translation to the
origin. This is the plane constraint used in the nine-body pattern. -/
theorem coordinate_eq_zero_of_volume_zero (K : Body 3) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hzero : (0 : Space 3) ∈ K)
    (hvol : bodyVolume (K + coordinateSegment i + coordinateSegment j) = 0) :
    ∀ x ∈ K, x k = 0 := by
  have hvol' : bodyVolume (K + (coordinateSegment i + coordinateSegment j)) = 0 := by
    simpa only [add_assoc] using hvol
  have hsub := body_subset_linearHull_of_volume_zero_sum K
    (coordinateSegment i + coordinateSegment j) hzero
    (zero_mem_body_add (zero_mem_coordinateSegment i) (zero_mem_coordinateSegment j))
    (finrank_coordinateSegment_pair i j hij) hvol'
  intro x hx
  have hmem := hsub hx
  rw [linearHull_coordinateSegment_pair] at hmem
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hmem
  simp [hik.symm, hjk.symm]

/-- Continuous linear map taking the standard basis vectors to the specified columns. -/
def frameColumnMap {d : ℕ} (v : Fin d → Space d) : Space d →L[ℝ] Space d :=
  (Pi.basisFun ℝ (Fin d)).constrL v

@[simp] theorem frameColumnMap_apply {d : ℕ} (v : Fin d → Space d) (x : Space d) :
    frameColumnMap v x = ∑ i, x i • v i := by
  simp [frameColumnMap, Basis.constrL_apply]

theorem frameColumnMap_basis {d : ℕ} (v : Fin d → Space d) (i : Fin d) :
    frameColumnMap v (Pi.single i 1) = v i := by
  simpa only [frameColumnMap, Pi.basisFun_apply] using
    (Pi.basisFun ℝ (Fin d)).constrL_basis v i

theorem map_unitCube_eq_sum_segments {d : ℕ} (v : Fin d → Space d) :
    mapBody (frameColumnMap v) (unitCube d) = ∑ i, segmentBody 0 (v i) := by
  apply ConvexBody.ext
  rw [coe_mapBody, coe_sum_body]
  change (frameColumnMap v) '' Set.Icc 0 1 = ∑ i, segment ℝ 0 (v i)
  rw [← parallelepiped_eq_sum_segment]
  simp only [parallelepiped, frameColumnMap_apply]

theorem bodyVolume_sum_origin_segments {d : ℕ} (v : Fin d → Space d) :
    bodyVolume (∑ i, segmentBody 0 (v i)) =
      |LinearMap.det (frameColumnMap v).toLinearMap| := by
  rw [← map_unitCube_eq_sum_segments, bodyVolume_map, bodyVolume_unitCube, mul_one]

theorem sum_origin_segments_eq_translate {d : ℕ} (a b : Fin d → Space d) :
    (∑ i, segmentBody 0 (b i - a i)) =
      translateBody (-(∑ i, a i)) (∑ i, segmentBody (a i) (b i)) := by
  have h := weightedSum_translate (fun i => segmentBody (a i) (b i))
    (fun i => -a i) (fun _ => (1 : ℝ))
  simpa only [weightedSum_one, one_smul, Finset.sum_neg_distrib,
    translate_segmentBody, neg_add_cancel, neg_add_eq_sub] using h

theorem normalize_origin_segment_frame {d : ℕ} (v : Fin d → Space d)
    (hvol : bodyVolume (∑ i, segmentBody 0 (v i)) = 1) :
    ∃ g : Space d ≃L[ℝ] Space d,
      |LinearMap.det g.toLinearEquiv.toLinearMap| = 1 ∧
      ∀ i, g (v i) = Pi.single i 1 := by
  let f : Space d →L[ℝ] Space d := frameColumnMap v
  have hdet : |LinearMap.det f.toLinearMap| = 1 := by
    rw [← bodyVolume_sum_origin_segments, hvol]
  have hne : LinearMap.det f.toLinearMap ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet
    exact zero_ne_one hdet
  let e : Space d ≃L[ℝ] Space d := f.toContinuousLinearEquivOfDetNeZero hne
  refine ⟨e.symm, ?_, fun i => ?_⟩
  · change |LinearMap.det e.toLinearEquiv.symm.toLinearMap| = 1
    rw [LinearEquiv.det_coe_symm, abs_inv]
    change |LinearMap.det f.toLinearMap|⁻¹ = 1
    rw [hdet, inv_one]
  · apply e.injective
    rw [e.apply_symm_apply]
    exact (frameColumnMap_basis v i).symm

/-- A volume-one segment frame in any dimension is carried to the standard
coordinate segments by independent translations and a common continuous
linear equivalence whose determinant has modulus one. -/
theorem normalize_segment_frame {d : ℕ} (a b : Fin d → Space d)
    (hvol : bodyVolume (∑ i, segmentBody (a i) (b i)) = 1) :
    ∃ g : Space d ≃L[ℝ] Space d,
      |LinearMap.det g.toLinearEquiv.toLinearMap| = 1 ∧
      ∀ i, mapBody g.toContinuousLinearMap
        (translateBody (-a i) (segmentBody (a i) (b i))) =
          segmentBody 0 (Pi.single i 1) := by
  have hv : bodyVolume (∑ i, segmentBody 0 (b i - a i)) = 1 := by
    rw [sum_origin_segments_eq_translate, bodyVolume_translate, hvol]
  obtain ⟨g, hg, hgv⟩ := normalize_origin_segment_frame (fun i => b i - a i) hv
  refine ⟨g, hg, fun i => ?_⟩
  rw [translate_segmentBody, neg_add_cancel, neg_add_eq_sub, map_segmentBody,
    map_zero]
  change segmentBody (0 : Space d) (g (b i - a i)) = segmentBody 0 (Pi.single i 1)
  rw [hgv]

end VolumePolynomials

end
end BodyFrames

@[expose] public section SegmentVolume
noncomputable section

/-!
# Affine dependence of volume on a segment summand

The interval-fiber extrusion theorem gives affine dependence on every
nonnegative segment length in every ambient dimension. The coordinate frame
is constructed from a nonzero coordinate of the segment vector. Uniqueness of
Haar measure supplies its proved volume factor, which cancels from the final
identity. Translated and degenerate segments are included.
-/

open Set MeasureTheory
open scoped Pointwise

namespace VolumePolynomials

theorem smul_segment_zero_eq_parameter_image {d : ℕ} (v : Space d) {r : ℝ}
    (hr : 0 ≤ r) :
    r • segment ℝ 0 v = (fun s : ℝ => s • v) '' Icc 0 r := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add]
  rw [← Set.image_smul, Set.image_image]
  have hf : (fun s : ℝ => r • (s • v)) =
      (fun s : ℝ => s • v) ∘ (fun s : ℝ => s * r) := by
    funext s
    simp only [Function.comp_apply, smul_smul, mul_comm]
  rw [hf, Set.image_comp, image_mul_right_Icc zero_le_one hr]
  simp only [zero_mul, one_mul]

theorem realVolume_add_segment_parameter_affine {d : ℕ}
    {C : Set (Space d)} (hC : IsCompact C) (hc : Convex ℝ C) (v : Space d)
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (C + (fun s : ℝ => s • v) '' Icc 0 r) =
      volume.real C + r *
        (volume.real (C + (fun s : ℝ => s • v) '' Icc 0 1) - volume.real C) := by
  by_cases hv0 : v = 0
  · subst v
    have hne : (Icc (0 : ℝ) r).Nonempty := ⟨0, le_rfl, hr⟩
    have hne1 : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    simp only [smul_zero, hne.image_const (0 : Space d), hne1.image_const (0 : Space d),
      Set.add_singleton, add_zero, Set.image_id', sub_self, mul_zero, add_zero]
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h
      apply hv0
      funext i
      exact not_not.mp (fun hi => h ⟨i, hi⟩)
    let l : Space d →L[ℝ] ℝ := (v i)⁻¹ • ContinuousLinearMap.proj i
    have hlv : l v = 1 := by simp [l, hi]
    let E := LinearMap.ker l.toLinearMap
    let : MeasureSpace E := ⟨Measure.addHaar⟩
    let : Measure.IsAddHaarMeasure (volume : Measure E) := by
      change Measure.IsAddHaarMeasure (Measure.addHaar : Measure E)
      infer_instance
    let T : Space d ≃L[ℝ] ℝ × E := LinearFrame.continuousEquiv l v hlv
    have hTv : T v = (1, 0) := by
      apply Prod.ext
      · exact hlv
      · apply Subtype.ext
        change v - l v • v = 0
        simp only [hlv, one_smul, sub_self]
    let J : ℝ := LinearFrame.volumeFactor T
    let A : ℝ := volume.real (T '' C)
    let B : ℝ := volume.real (PlanarExtrusion.projection (T '' C))
    have hformula (t : ℝ) (ht : 0 ≤ t) :
        volume.real (C + (fun s : ℝ => s • v) '' Icc 0 t) = J * (A + t * B) := by
      rw [LinearFrame.realVolume_eq_factor_mul_image T,
        Set.image_add T, ProductExtrusion.image_origin_segment T hTv]
      rw [PlanarExtrusion.realVolume_add_horizontal (hC.image T.continuous)
        (hc.linear_image T.toLinearMap) ht]
    have hbase : volume.real C = J * A :=
      LinearFrame.realVolume_eq_factor_mul_image T C
    rw [hformula r hr, hformula 1 zero_le_one, hbase]
    ring

theorem bodyVolume_add_smul_originSegment {d : ℕ} (L : Body d) (v : Space d)
    {r : ℝ} (hr : 0 ≤ r) :
    bodyVolume (L + r • segmentBody 0 v) = bodyVolume L + r *
      (bodyVolume (L + segmentBody 0 v) - bodyVolume L) := by
  change volume.real ((L : Set (Space d)) + r • segment ℝ 0 v) = _
  rw [smul_segment_zero_eq_parameter_image v hr]
  have h := realVolume_add_segment_parameter_affine L.isCompact L.convex v hr
  have hone : segment ℝ (0 : Space d) v = (fun s : ℝ => s • v) '' Icc 0 1 := by
    simp only [segment_eq_image, smul_zero, zero_add]
  simpa only [bodyVolume, ConvexBody.coe_add, coe_segmentBody, hone] using h

/-- No centering, nondegeneracy or full-dimensionality hypothesis is needed. -/
theorem bodyVolume_add_smul_segment {d : ℕ} (L : Body d) (a b : Space d)
    {r : ℝ} (hr : 0 ≤ r) :
    bodyVolume (L + r • segmentBody a b) = bodyVolume L + r *
      (bodyVolume (L + segmentBody a b) - bodyVolume L) := by
  have hseg : segmentBody a b = translateBody a (segmentBody 0 (b - a)) := by
    rw [translate_segmentBody]
    congr 1 <;> abel
  have htranslate (t : ℝ) :
      L + t • translateBody a (segmentBody 0 (b - a)) =
        translateBody (t • a) (L + t • segmentBody 0 (b - a)) := by
    simp only [translateBody, smul_add, ← pointBody_smul]
    ac_rfl
  rw [hseg, htranslate, bodyVolume_translate]
  have hone : L + translateBody a (segmentBody 0 (b - a)) =
      translateBody a (L + segmentBody 0 (b - a)) := by
    simpa only [one_smul] using htranslate 1
  rw [hone, bodyVolume_translate]
  exact bodyVolume_add_smul_originSegment L (b - a) hr

theorem bodyVolume_segment_second_difference {d : ℕ} (K L : Body d)
    (hK : ∃ a b : Space d, (K : Set (Space d)) = segment ℝ a b) :
    bodyVolume (L + (2 : ℝ) • K) - 2 * bodyVolume (L + K) + bodyVolume L = 0 := by
  obtain ⟨a, b, hK⟩ := hK
  have hbody := body_eq_segmentBody hK
  rw [hbody, bodyVolume_add_smul_segment L a b (by norm_num)]
  ring

end VolumePolynomials

end
end SegmentVolume

@[expose] public section CubicSlice
noncomputable section

/-!
# The literal ternary-cubic coefficient slice

The polynomial uses ordinary monomial coefficients. Its
zero pure terms and positive repeated terms force every realizing body to
have affine dimension two. The argument uses actual volume evaluations and
the general segment extrusion theorem; it does not assume degree/dimension
correspondence or a mixed-volume positivity axiom.
-/

open Set Module MvPolynomial
open scoped BigOperators Pointwise

namespace VolumePolynomials.CubicSlice

/-- Ternary cubic polynomial of the three-parameter slice. -/
def polynomial (α s z : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (3 * α) * X 0 ^ 2 * X 1 + C (3 * α) * X 0 ^ 2 * X 2 +
  C 3 * X 0 * X 1 ^ 2 + C 3 * X 1 ^ 2 * X 2 +
  C (3 * s) * X 0 * X 2 ^ 2 + C 3 * X 1 * X 2 ^ 2 +
  C (6 * z) * X 0 * X 1 * X 2

theorem polynomial_homogeneous (α s z : ℝ) : (polynomial α s z).IsHomogeneous 3 := by
  have h21 (a : ℝ) (i j : Fin 3) :
      (C a * X i ^ 2 * X j : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 := by
    simpa only [zero_add, one_mul] using
      ((isHomogeneous_C (σ := Fin 3) a).mul
        ((isHomogeneous_X ℝ i).pow 2)).mul (isHomogeneous_X ℝ j)
  have h12 (a : ℝ) (i j : Fin 3) :
      (C a * X i * X j ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 := by
    simpa only [zero_add, one_mul] using
      ((isHomogeneous_C (σ := Fin 3) a).mul
        (isHomogeneous_X ℝ i)).mul ((isHomogeneous_X ℝ j).pow 2)
  have h111 : (C (6 * z) * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 3 := by
    simpa only [zero_add] using
      (((isHomogeneous_C (σ := Fin 3) (6 * z)).mul
        (isHomogeneous_X ℝ (0 : Fin 3))).mul (isHomogeneous_X ℝ (1 : Fin 3))).mul
        (isHomogeneous_X ℝ (2 : Fin 3))
  exact (((((h21 (3 * α) 0 1).add (h21 (3 * α) 0 2)).add (h12 3 0 1)).add
    (h21 3 1 2)).add (h12 (3 * s) 0 2)).add (h12 3 1 2) |>.add h111

/-- Ordinary homogeneous coefficients of the cubic slice. -/
def coefficients (α s z : ℝ) : Coefficients 3 3 :=
  coefficientsOfPolynomial (polynomial α s z)

/-- Explicit evaluation formula for the three-parameter cubic slice. -/
def value (α s z : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  3 * α * t 0 ^ 2 * t 1 + 3 * α * t 0 ^ 2 * t 2 +
  3 * t 0 * t 1 ^ 2 + 3 * t 1 ^ 2 * t 2 +
  3 * s * t 0 * t 2 ^ 2 + 3 * t 1 * t 2 ^ 2 +
  6 * z * t 0 * t 1 * t 2

theorem evaluate_coefficients (α s z : ℝ) (t : Fin 3 → ℝ) :
    evaluate (coefficients α s z) t = value α s z t := by
  rw [coefficients, evaluate_eq_polynomial_eval,
    coefficientPolynomial_coefficientsOfPolynomial _ (polynomial_homogeneous α s z)]
  simp only [polynomial, value, map_add, map_mul, map_pow, eval_C, eval_X]

theorem realizes_iff (α s z : ℝ) (K : Fin 3 → Body 3) :
    Realizes K (coefficients α s z) ↔
      ∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) → volumeFunction K t = value α s z t := by
  simp only [Realizes, evaluate_coefficients, eq_comm]

theorem pure_volumes_zero {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (coefficients α s z)) (i : Fin 3) : bodyVolume (K i) = 0 := by
  have h := (realizes_iff α s z K).mp hK (Pi.single i 1) (by
    intro j
    by_cases hji : j = i <;> simp [hji])
  rw [volumeFunction, weightedSum_single, one_smul] at h
  fin_cases i <;> simpa [value, Pi.single_apply] using h

theorem pair_volumes {α s z : ℝ} {K : Fin 3 → Body 3}
    (hK : Realizes K (coefficients α s z)) :
    bodyVolume (K 0 + K 1) = 3 * α + 3 ∧
    bodyVolume (K 0 + K 2) = 3 * α + 3 * s ∧
    bodyVolume (K 1 + K 2) = 6 := by
  have hvol := (realizes_iff α s z K).mp hK
  have h01 := hvol ![1, 1, 0] (by intro i; fin_cases i <;> norm_num)
  have h02 := hvol ![1, 0, 1] (by intro i; fin_cases i <;> norm_num)
  have h12 := hvol ![0, 1, 1] (by intro i; fin_cases i <;> norm_num)
  norm_num [volumeFunction, weightedSum, Fin.sum_univ_three, value] at h01 h02 h12
  exact ⟨h01, h02, h12⟩

/-- Cyclic successor of the three body indices. -/
def nextBody : Fin 3 → Fin 3 := ![1, 2, 0]

theorem second_difference_positive {α s z : ℝ} (hα : 0 < α) (hs : 0 < s)
    {K : Fin 3 → Body 3} (hK : Realizes K (coefficients α s z)) (i : Fin 3) :
    0 < bodyVolume (K (nextBody i) + (2 : ℝ) • K i) -
      2 * bodyVolume (K (nextBody i) + K i) + bodyVolume (K (nextBody i)) := by
  have hvol := (realizes_iff α s z K).mp hK
  obtain ⟨h01, h02, h12⟩ := pair_volumes hK
  have hzero := pure_volumes_zero hK
  fin_cases i
  · have h2 := hvol ![2, 1, 0] (by intro j; fin_cases j <;> norm_num)
    norm_num [volumeFunction, weightedSum, Fin.sum_univ_three, value] at h2
    change 0 < bodyVolume (K 1 + (2 : ℝ) • K 0) -
      2 * bodyVolume (K 1 + K 0) + bodyVolume (K 1)
    rw [add_comm (K 1) ((2 : ℝ) • K 0), add_comm (K 1) (K 0), h2, h01, hzero]
    linarith
  · have h2 := hvol ![0, 2, 1] (by intro j; fin_cases j <;> norm_num)
    norm_num [volumeFunction, weightedSum, Fin.sum_univ_three, value] at h2
    change 0 < bodyVolume (K 2 + (2 : ℝ) • K 1) -
      2 * bodyVolume (K 2 + K 1) + bodyVolume (K 2)
    rw [add_comm (K 2) ((2 : ℝ) • K 1), add_comm (K 2) (K 1), h2, h12, hzero]
    norm_num
  · have h2 := hvol ![1, 0, 2] (by intro j; fin_cases j <;> norm_num)
    norm_num [volumeFunction, weightedSum, Fin.sum_univ_three, value] at h2
    change 0 < bodyVolume (K 0 + (2 : ℝ) • K 2) -
      2 * bodyVolume (K 0 + K 2) + bodyVolume (K 0)
    rw [h2, h02, hzero]
    linarith

/-- The first geometric assertion for the cubic slice, with the full parameter
range and every realization retained. -/
theorem centered_linearHulls_are_planes {α s z : ℝ} (hα : 0 < α) (hs : 0 < s)
    {K : Fin 3 → Body 3} (hK : Realizes K (coefficients α s z))
    (h0 : ∀ i, (0 : Space 3) ∈ K i) (i : Fin 3) :
    finrank ℝ (linearHull (K i)) = 2 := by
  have hproper := (bodyVolume_eq_zero_iff_linearHull_ne_top (h0 i)).mp
    (pure_volumes_zero hK i)
  have hlt := Submodule.finrank_lt hproper
  have hspace : finrank ℝ (Space 3) = 3 := by simp [Space]
  rw [hspace] at hlt
  have hnot : ¬ finrank ℝ (linearHull (K i)) ≤ 1 := by
    intro hdim
    obtain ⟨a, b, _, _, hseg⟩ := exists_segment_of_finrank_linearHull_le_one (K i) (h0 i) hdim
    have hz := bodyVolume_segment_second_difference (K i) (K (nextBody i)) ⟨a, b, hseg⟩
    have hp := second_difference_positive hα hs hK i
    rw [hz] at hp
    exact lt_irrefl 0 hp
  omega

theorem pair_volumes_positive {α s z : ℝ} (hα : 0 < α) (hs : 0 < s)
    {K : Fin 3 → Body 3} (hK : Realizes K (coefficients α s z))
    (i j : Fin 3) (hij : i ≠ j) : 0 < bodyVolume (K i + K j) := by
  obtain ⟨h01, h02, h12⟩ := pair_volumes hK
  have hp01 : 0 < bodyVolume (K 0 + K 1) := by rw [h01]; linarith
  have hp02 : 0 < bodyVolume (K 0 + K 2) := by rw [h02]; linarith
  have hp12 : 0 < bodyVolume (K 1 + K 2) := by rw [h12]; norm_num
  have hp10 : 0 < bodyVolume (K 1 + K 0) := by rwa [add_comm]
  have hp20 : 0 < bodyVolume (K 2 + K 0) := by rwa [add_comm]
  have hp21 : 0 < bodyVolume (K 2 + K 1) := by rwa [add_comm]
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | exact hp01
    | exact hp02
    | exact hp12
    | exact hp10
    | exact hp20
    | exact hp21

theorem centered_pair_linearHulls_eq_top {α s z : ℝ} (hα : 0 < α) (hs : 0 < s)
    {K : Fin 3 → Body 3} (hK : Realizes K (coefficients α s z))
    (h0 : ∀ i, (0 : Space 3) ∈ K i) (i j : Fin 3) (hij : i ≠ j) :
    linearHull (K i) ⊔ linearHull (K j) = ⊤ := by
  have h := (bodyVolume_pos_iff_linearHull_eq_top
    (zero_mem_body_add (h0 i) (h0 j))).mp (pair_volumes_positive hα hs hK i j hij)
  rwa [linearHull_add (h0 i) (h0 j)] at h

theorem centered_plane_intersection_is_line {α s z : ℝ} (hα : 0 < α) (hs : 0 < s)
    {K : Fin 3 → Body 3} (hK : Realizes K (coefficients α s z))
    (h0 : ∀ i, (0 : Space 3) ∈ K i) (i j : Fin 3) (hij : i ≠ j) :
    finrank ℝ ((linearHull (K i) ⊓ linearHull (K j)) : Submodule ℝ (Space 3)) = 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (linearHull (K i)) (linearHull (K j))
  rw [centered_pair_linearHulls_eq_top hα hs hK h0 i j hij,
    centered_linearHulls_are_planes hα hs hK h0 i,
    centered_linearHulls_are_planes hα hs hK h0 j] at h
  have hspace : finrank ℝ (⊤ : Submodule ℝ (Space 3)) = 3 := by simp [Space]
  rw [hspace] at h
  omega

theorem exists_centered_planar_realization {α s z : ℝ} (hα : 0 < α) (hs : 0 < s)
    {K : Fin 3 → Body 3} (hK : Realizes K (coefficients α s z)) :
    ∃ p : Fin 3 → Space 3, (∀ i, p i ∈ K i) ∧
      Realizes (fun i => translateBody (-p i) (K i)) (coefficients α s z) ∧
      ∀ i, (0 : Space 3) ∈ translateBody (-p i) (K i) ∧
        finrank ℝ (linearHull (translateBody (-p i) (K i))) = 2 := by
  choose p hp using fun i => (K i).nonempty
  have hreal := hK.translate (fun i => -p i)
  have h0 : ∀ i, (0 : Space 3) ∈ translateBody (-p i) (K i) :=
    fun i => zero_mem_translateBody_neg (hp i)
  exact ⟨p, hp, hreal, fun i => ⟨h0 i, centered_linearHulls_are_planes hα hs hreal h0 i⟩⟩

end VolumePolynomials.CubicSlice

end
end CubicSlice

@[expose] public section HigherLiftCoefficients

noncomputable section

/-! # The exact higher-dimensional coefficient slice

These definitions and evaluation lemmas are shared by the two geometric
implications. Their declaration bodies are preserved from HigherLiftConverse;
no construction or existence of a realizing tuple is part of this specification.
-/

open Set MeasureTheory MvPolynomial
open scoped Pointwise BigOperators

namespace VolumePolynomials.HigherLift

/-- Lift correction factor 2(k+1)/(k+2). -/
def correction (k : ℕ) : ℝ := 2 * (k + 1 : ℝ) / (k + 2 : ℝ)

/-- Lift of the corrected cubic slice by the kth power of its first variable. -/
def polynomial (k : ℕ) (α s z : ℝ) : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ k * CubicSlice.polynomial (correction k * α) s z

theorem polynomial_homogeneous (k : ℕ) (α s z : ℝ) :
    (polynomial k α s z).IsHomogeneous (3 + k) := by
  simpa only [polynomial, Nat.add_comm, one_mul] using
    ((isHomogeneous_X ℝ (0 : Fin 3)).pow k).mul
      (CubicSlice.polynomial_homogeneous (correction k * α) s z)

/-- Ordinary degree-(3+k) coefficient array of the lifted slice. -/
def coefficients (k : ℕ) (α s z : ℝ) : Coefficients 3 (3 + k) :=
  coefficientsOfPolynomial (polynomial k α s z)

theorem evaluate_coefficients (k : ℕ) (α s z : ℝ) (t : Fin 3 → ℝ) :
    evaluate (coefficients k α s z) t =
      t 0 ^ k * CubicSlice.value (correction k * α) s z t := by
  rw [coefficients, evaluate_eq_polynomial_eval,
    coefficientPolynomial_coefficientsOfPolynomial _ (polynomial_homogeneous k α s z)]
  simp only [polynomial, map_mul, map_pow, eval_X,
    ← CubicSlice.evaluate_coefficients, CubicSlice.coefficients,
    evaluate_eq_polynomial_eval,
    coefficientPolynomial_coefficientsOfPolynomial _
      (CubicSlice.polynomial_homogeneous (correction k * α) s z)]

end VolumePolynomials.HigherLift

end
end HigherLiftCoefficients

end Papers.HeineShephard
