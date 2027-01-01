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
public import Papers.HeineShephard.VolumePolynomial.PolytopeFoundation
public import Papers.HeineShephard.VolumePolynomial.RadialSliceIntegral

namespace Papers.HeineShephard

@[expose] public section RadialSectorDecomposition

/-! # Fixed radial sectors and actual volume decomposition

The sectors are truncated rays through the old facets. They cover every set
inside a fixed positive dilation of the old polytope and have pairwise null
overlaps. Each sector is integrated in its actual linear Haar frame.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.RadialSectorDecomposition

open HalfspacePyramids LinearFrame FacetAlmostEverywhere ClippedConeVolume

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Union of radial dilations of A by factors from zero to R. -/
def radialTruncation (R : ℝ) (A : Set E) : Set E :=
  (fun p : ℝ × E => p.1 • p.2) '' (Icc (0 : ℝ) R ×ˢ A)

theorem radialTruncation_compact (R : ℝ) {A : Set E} (hA : IsCompact A) :
    IsCompact (radialTruncation R A) :=
  (isCompact_Icc.prod hA).image (by fun_prop)

omit [Fintype ι] in
theorem smul_body_subset_sectors [Finite ι] (l : ι → E →L[ℝ] ℝ)
    (hC : IsCompact (body l)) {R : ℝ} (hR : 0 ≤ R) :
    R • body l ⊆ (⋃ i, radialTruncation R (face l i)) ∪ {0} := by
  let := Fintype.ofFinite ι
  rintro x ⟨y, hy, rfl⟩
  by_cases hy0 : y = 0
  · right
    simp only [hy0, smul_zero, mem_singleton_iff]
  · obtain ⟨i, ⟨⟨r, q⟩, ⟨hr, hq⟩, hyq⟩⟩ :=
      mem_radialHull_face_of_ne_zero l hC hy hy0
    left
    apply mem_iUnion.mpr
    refine ⟨i, (R * r, q), ⟨⟨mul_nonneg hR hr.1, ?_⟩, hq⟩, ?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hR
    · change (R * r) • q = R • y
      have hyq' : r • q = y := hyq
      rw [mul_smul, hyq']

omit [Fintype ι] in
theorem radialTruncation_inter_subset_ker (l : ι → E →L[ℝ] ℝ)
    (R : ℝ) (i j : ι) :
    radialTruncation R (face l i) ∩ radialTruncation R (face l j) ⊆
      LinearMap.ker ((l i - l j).toLinearMap) := by
  rintro x ⟨⟨⟨r, a⟩, ⟨hr, ha⟩, hax⟩, ⟨⟨s, b⟩, ⟨hs, hb⟩, hbx⟩⟩
  have hi : l i x = r := by
    rw [← hax, map_smul, smul_eq_mul, ha.2, mul_one]
  have hj : l j x = s := by
    rw [← hbx, map_smul, smul_eq_mul, hb.2, mul_one]
  have hij : l i x ≤ s := by
    rw [← hbx, map_smul, smul_eq_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb.1 i) hs.1
  have hji : l j x ≤ r := by
    rw [← hax, map_smul, smul_eq_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha.1 j) hr.1
  change l i x - l j x = 0
  linarith

section Measure

variable [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [Nontrivial E] [Fintype ι] in
theorem radialTruncation_faces_aedisjoint (l : ι → E →L[ℝ] ℝ)
    (hl : Function.Injective l) (R : ℝ) :
    Pairwise (fun i j => AEDisjoint volume
      (radialTruncation R (face l i)) (radialTruncation R (face l j))) := by
  intro i j hij
  have hker : LinearMap.ker ((l i - l j).toLinearMap) ≠ ⊤ := by
    intro htop
    apply hij
    apply hl
    ext x
    have hx : x ∈ LinearMap.ker ((l i - l j).toLinearMap) := by
      rw [htop]
      exact Submodule.mem_top
    change l i x - l j x = 0 at hx
    exact sub_eq_zero.mp hx
  exact measure_mono_null (radialTruncation_inter_subset_ker l R i j)
    (Measure.addHaar_submodule volume _ hker)

theorem realVolume_eq_sum_sector_intersections
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l)
    (hC : IsCompact (body l)) {R : ℝ} (hR : 0 ≤ R)
    {K : Set E} (hK : IsCompact K) (hKR : K ⊆ R • body l) :
    volume.real K = ∑ i, volume.real (K ∩ radialTruncation R (face l i)) := by
  classical
  let S : ι → Set E := fun i => K ∩ radialTruncation R (face l i)
  have hcover : K ⊆ (⋃ i, S i) ∪ {0} := by
    intro x hx
    rcases smul_body_subset_sectors l hC hR (hKR hx) with hi | hz
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hi
      exact Or.inl (mem_iUnion.mpr ⟨i, hx, hi⟩)
    · exact Or.inr hz
  have hvol : volume K = volume (⋃ i, S i) := by
    apply le_antisymm
    · calc
        volume K ≤ volume ((⋃ i, S i) ∪ {0}) := measure_mono hcover
        _ ≤ volume (⋃ i, S i) + volume ({0} : Set E) := measure_union_le _ _
        _ = _ := by simp
    · exact measure_mono (iUnion_subset fun i => inter_subset_left)
  have hcomp (i : ι) : IsCompact (S i) :=
    hK.inter (radialTruncation_compact R (face_compact l hC i))
  have hdis : Pairwise (fun i j => AEDisjoint volume (S i) (S j)) := by
    intro i j hij
    exact (radialTruncation_faces_aedisjoint l hl R hij).mono inter_subset_right inter_subset_right
  rw [measureReal_def, hvol]
  change volume.real (⋃ i, S i) = _
  simpa only [S, Finset.mem_univ, iUnion_true] using
    measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ) (f := S)
    (fun i _ j _ hij => hdis hij)
    (fun i _ => (hcomp i).measurableSet.nullMeasurableSet)
    (fun i _ => (hcomp i).measure_ne_top)

end Measure

section Frame

variable [FiniteDimensional ℝ E]

theorem frame_radialMap (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (y : LinearMap.ker l.toLinearMap) (r : ℝ) :
    continuousEquiv l v hv (r • (v + y.val)) = radialMap (r, y) := by
  apply Prod.ext
  · change l (r • (v + y.val)) = r
    simp [map_smul, map_add, hv]
  · apply Subtype.ext
    change r • (v + y.val) - l (r • (v + y.val)) • v = r • y.val
    have hy0 : l y.val = 0 := y.property
    simp only [map_smul, map_add, hv, hy0, mul_zero, add_zero, smul_eq_mul, mul_one,
      smul_add]
    abel

theorem radialMap_mem_frame_image_iff (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (y : LinearMap.ker l.toLinearMap) (r : ℝ) (K : Set E) :
    radialMap (r, y) ∈ continuousEquiv l v hv '' K ↔ r • (v + y.val) ∈ K := by
  rw [← frame_radialMap l v hv y r]
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxq := (continuousEquiv l v hv).injective heq
    simpa only [hxq] using hx
  · intro hx
    exact ⟨r • (v + y.val), hx, rfl⟩

omit [Fintype ι] in
theorem image_sector_frame (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E)
    (hv : l i v = 1) (R : ℝ) :
    continuousEquiv (l i) v hv '' radialTruncation R (face l i) =
      radialMap '' (Icc (0 : ℝ) R ×ˢ facetBase l i v) := by
  ext z
  constructor
  · rintro ⟨x, ⟨⟨r, q⟩, ⟨hr, hq⟩, rfl⟩, rfl⟩
    refine ⟨(r, kernelPart (l i) v hv q), ⟨hr, ?_⟩, ?_⟩
    · have he : v + (q - v) = q := by abel
      change v + (q - l i q • v) ∈ body l
      simpa only [hq.2, one_smul, he] using hq.1
    · apply Prod.ext
      · change r = l i (r • q)
        simp only [map_smul, smul_eq_mul, hq.2, mul_one]
      · change r • kernelPart (l i) v hv q = kernelPart (l i) v hv (r • q)
        exact (map_smul (kernelPart (l i) v hv) r q).symm
  · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
    refine ⟨r • (v + y.val),
      ⟨(r, v + y.val), ⟨hr, facetBase_point_mem_face l i v hv hy⟩, rfl⟩, ?_⟩
    exact frame_radialMap (l i) v hv y r

omit [Fintype ι] in
theorem image_sector_intersection_frame
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    (R : ℝ) (K : Set E) :
    continuousEquiv (l i) v hv '' (K ∩ radialTruncation R (face l i)) =
      clippedCone R (facetBase l i v) (continuousEquiv (l i) v hv '' K) := by
  rw [Set.image_inter (continuousEquiv (l i) v hv).injective, image_sector_frame]
  exact Set.inter_comm _ _

end Frame
end VolumePolynomials.RadialSectorDecomposition

end
end RadialSectorDecomposition

@[expose] public section PolytopeConeFirstVariation

/-! # First variation on one fixed old facet cone

The moving body is the actual Minkowski sum. The proof uses the exact radial
endpoint off the lower-dimensional intersections, a uniform polynomial bound,
and dominated convergence. The support maximizer is an actual point of the
added compact body, whose existence follows from compactness.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped Pointwise Topology BigOperators

-- The supplied kernel MeasureSpace determines its measurable-space structure.
-- Give that projection priority over the inherited ambient subtype instance.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace VolumePolynomials.PolytopeConeFirstVariation

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeRadialGeometry
open RadialSectorDecomposition ClippedConeVolume ConeDerivative

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- Minkowski perturbation of the body expressed in the transverse facet frame. -/
def movingFrame (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    (A : Set E) (t : ℝ) : Set (ℝ × LinearMap.ker (l i).toLinearMap) :=
  continuousEquiv (l i) v hv '' (body l + t • A)

omit [Fintype ι] in
theorem movingFrame_compact (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E)
    (hv : l i v = 1) (hS : IsCompact (body l)) {A : Set E} (hA : IsCompact A)
    (t : ℝ) : IsCompact (movingFrame l i v hv A t) :=
  (hS.add (hA.smul t)).image (continuousEquiv (l i) v hv).continuous

omit [Fintype ι] in
theorem radialSlice_moving_bounds
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / ((k + 1 : ℕ) : ℝ) ≤ radialSlice k (1 + C) (movingFrame l i v hv A t) y ∧
      radialSlice k (1 + C) (movingFrame l i v hv A t) y ≤
        (1 + t * C) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hq := facetBase_point_mem_face l i v hv hy
  constructor
  · simpa only [one_pow] using power_le_radialSlice_of_lower_bound k
      (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ 1 + C)
      (movingFrame l i v hv A t) y (by
        intro r hr hr1
        rw [movingFrame, radialMap_mem_frame_image_iff]
        exact body_subset_add_smul l hA0 t
          ((convex_body l).smul_mem_of_zero_mem (zero_mem_body l) hq.1 ⟨hr, hr1⟩))
  · apply radialSlice_le_power_of_upper_bound k (by positivity)
      (by nlinarith : 1 + t * C ≤ 1 + C)
    intro r hr hrK
    rw [movingFrame, radialMap_mem_frame_image_iff] at hrK
    rcases hrK with ⟨s, hs, z, ⟨a, ha, rfl⟩, heq⟩
    have he := congrArg (l i) heq
    simp only [map_add, map_smul, smul_eq_mul, hq.2, mul_one] at he
    have hb := mul_le_mul_of_nonneg_left (hbound a ha) ht
    linarith [hs i]

omit [Fintype ι] in
theorem radialSlice_moving_zero
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v) :
    radialSlice k (1 + C) (movingFrame l i v hv A 0) y = 1 / ((k + 1 : ℕ) : ℝ) := by
  have h := radialSlice_moving_bounds l i v hv hA0 hC hbound k hy (t := 0)
    le_rfl zero_le_one
  simp only [zero_mul, add_zero, one_pow] at h
  exact le_antisymm h.2 h.1

omit [Fintype ι] in
theorem radialSlice_moving_quotient_bound
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA0 : (0 : E) ∈ A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ a ∈ A, l i a ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |(radialSlice k (1 + C) (movingFrame l i v hv A t) y -
        radialSlice k (1 + C) (movingFrame l i v hv A 0) y) / t| ≤ C * (1 + C) ^ k := by
  rw [radialSlice_moving_zero l i v hv hA0 hC hbound k hy]
  have hb := radialSlice_moving_bounds l i v hv hA0 hC hbound k hy ht.le ht1
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hb.1) ht.le)]
  calc
    (radialSlice k (1 + C) (movingFrame l i v hv A t) y - 1 / ((k + 1 : ℕ) : ℝ)) / t ≤
        ((1 + t * C) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
          1 / ((k + 1 : ℕ) : ℝ)) / t :=
      div_le_div_of_nonneg_right (sub_le_sub_right hb.2 _) ht.le
    _ = ((1 + t * C) ^ (k + 1) - 1) / (((k + 1 : ℕ) : ℝ) * t) := by ring
    _ ≤ _ := radialPower_quotient_bound k hC ht ht1

omit [Fintype ι] in
theorem tendsto_radialSlice_moving_quotient [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C) (k : ℕ)
    {y : LinearMap.ker (l i).toLinearMap} (hy : y ∈ facetBase l i v)
    (hstrict : ∀ j, j ≠ i → l j (v + y.val) < 1) :
    Tendsto (fun t : ℝ =>
      (radialSlice k (1 + C) (movingFrame l i v hv A t) y -
        radialSlice k (1 + C) (movingFrame l i v hv A 0) y) / t)
      (𝓝[>] 0) (𝓝 (l i a)) := by
  let := Fintype.ofFinite ι
  have hc : 0 ≤ l i a := by simpa using hmax 0 hA0
  have hcC : l i a ≤ C := hbound a ha
  have hevent := (eventually_radial_mem_iff l i
    (facetBase_point_mem_face l i v hv hy) hstrict hA hA0 ha hmax).filter_mono
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
  apply (tendsto_radialPower_quotient k (l i a)).congr'
  filter_upwards [hevent, self_mem_nhdsWithin, hlt] with t ht ht0 ht1
  change 0 < t at ht0
  have hlam : 0 ≤ 1 + t * l i a := by positivity
  have hlamR : 1 + t * l i a ≤ 1 + C := by nlinarith
  rw [radialSlice_moving_zero l i v hv hA0 hC hbound k hy,
    radialSlice_eq_power_of_interval k hlam hlamR (movingFrame l i v hv A t) y]
  intro r hr
  rw [movingFrame, radialMap_mem_frame_image_iff]
  exact ht r hr

section Measure

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [Fintype ι] in
/-- The actual integral over one old facet has right derivative equal to its
support displacement times its actual lower-dimensional Haar measure. -/
theorem tendsto_facet_integral_quotient [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C)
    [MeasureSpace (LinearMap.ker (l i).toLinearMap)]
    [BorelSpace (LinearMap.ker (l i).toLinearMap)]
    [Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))] :
    Tendsto (fun t : ℝ =>
      ((∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          (1 + C) (movingFrame l i v hv A t) y) -
        ∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          (1 + C) (movingFrame l i v hv A 0) y) / t)
      (𝓝[>] 0) (𝓝 (l i a * volume.real (facetBase l i v))) := by
  let := Fintype.ofFinite ι
  let k := finrank ℝ (LinearMap.ker (l i).toLinearMap)
  let B := facetBase l i v
  let μ : Measure (LinearMap.ker (l i).toLinearMap) := volume.restrict B
  let F : ℝ → (LinearMap.ker (l i).toLinearMap) → ℝ :=
    fun t => radialSlice k (1 + C) (movingFrame l i v hv A t)
  have hB := facetBase_compact l hS i v hv
  let : IsFiniteMeasure μ := ⟨by
    simpa only [μ, B, Measure.restrict_apply_univ] using hB.measure_lt_top⟩
  have hFi (t : ℝ) : Integrable (F t) μ :=
    integrableOn_radialSlice k (by positivity) hB
      (IsCompact.measurableSet (movingFrame_compact l i v hv hS hAcompact t))
  have hbound' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂μ,
      |(F t y - F 0 y) / t| ≤ C * (1 + C) ^ k := by
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt] with t ht ht1
    filter_upwards [ae_restrict_mem hB.measurableSet] with y hy
    exact radialSlice_moving_quotient_bound l i v hv hA0 hC hbound k hy ht ht1.le
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun t : ℝ => (F t y - F 0 y) / t)
      (𝓝[>] 0) (𝓝 (l i a)) := by
    filter_upwards [ae_restrict_mem hB.measurableSet,
      ae_strict_other_facets l hl hS i v hv volume] with y hy hstrict
    exact tendsto_radialSlice_moving_quotient l i v hv hA hA0 ha hmax hC hbound k hy hstrict
  have h := tendsto_integral_difference_quotient μ F (fun _ => l i a)
    (C * (1 + C) ^ k) (hFi 0) (Eventually.of_forall hFi) hbound' hlim
  simpa only [F, k, μ, B, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, mul_comm] using h

end Measure
end VolumePolynomials.PolytopeConeFirstVariation

end
end PolytopeConeFirstVariation

@[expose] public section PolytopeFirstVariation

/-! # Actual first variation of a finite halfspace polytope

The derivative is proved by summing fixed old facet sectors. Each coefficient
is the actual Haar change-of-frame factor times the actual facet-base measure.
No mixed-volume formula, divergence theorem, or cancellation of moving facet
derivatives is assumed.
-/

noncomputable section
open Set Filter MeasureTheory Module
open scoped Pointwise Topology BigOperators

-- Keep the specified facet measures and their Borel structures on the same
-- measurable space when the facet is presented as an ambient subtype.
attribute [local instance 1100] MeasureSpace.toMeasurableSpace

namespace VolumePolynomials.PolytopeFirstVariation

open HalfspacePyramids LinearFrame FacetAlmostEverywhere PolytopeRadialGeometry
open RadialSectorDecomposition ClippedConeVolume PolytopeConeFirstVariation
open OAI.Paper092

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

section GivenFacetMeasures

variable (l : ι → E →L[ℝ] ℝ)
  [∀ i, MeasureSpace (LinearMap.ker (l i).toLinearMap)]
  [∀ i, BorelSpace (LinearMap.ker (l i).toLinearMap)]
  [∀ i, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l i).toLinearMap))]

/-- Facet base volume converted to ambient coordinates by the frame factor. -/
def facetWeight (i : ι) (v : E) (hv : l i v = 1) : ℝ :=
  (volumeFactor (continuousEquiv (l i) v hv) : ℝ) * volume.real (facetBase l i v)

omit [Nontrivial E] [Fintype ι] in
theorem facetWeight_nonneg (i : ι) (v : E) (hv : l i v = 1) :
    0 ≤ facetWeight l i v hv :=
  mul_nonneg (NNReal.coe_nonneg _) measureReal_nonneg

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem realVolume_add_smul_translate (S A : Set E) (a : E) (t : ℝ) :
    volume.real (S + t • (({a} : Set E) + A)) = volume.real (S + t • A) := by
  rw [smul_add, Set.smul_set_singleton,
    show S + (({t • a} : Set E) + t • A) = ({t • a} : Set E) + (S + t • A) by ac_rfl,
    Set.singleton_add]
  simp only [measureReal_def, Set.image_add_left, measure_preimage_add]

omit [Nontrivial E] [Fintype ι] in
theorem sector_volume_identity (hS : IsCompact (body l)) (i : ι)
    (v : E) (hv : l i v = 1) {A : Set E} (hA : IsCompact A)
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    volume.real ((body l + t • A) ∩ radialTruncation R (face l i)) =
      (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
        ∫ y in facetBase l i v, radialSlice (finrank ℝ (LinearMap.ker (l i).toLinearMap))
          R (movingFrame l i v hv A t) y := by
  rw [realVolume_eq_factor_mul_image (continuousEquiv (l i) v hv),
    image_sector_intersection_frame]
  change (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
    volume.real (clippedCone R (facetBase l i v) (movingFrame l i v hv A t)) = _
  rw [realVolume_clippedCone hR (facetBase_compact l hS i v hv)
    (IsCompact.isClosed (movingFrame_compact l i v hv hS hA t))]

omit [Nontrivial E] [Fintype ι] in
theorem tendsto_sector_volume_quotient [Finite ι]
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (i : ι) (v : E) (hv : l i v = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A)
    {a : E} (ha : a ∈ A) (hmax : ∀ x ∈ A, l i x ≤ l i a)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ A, l i x ≤ C) :
    Tendsto (fun t : ℝ =>
      (volume.real ((body l + t • A) ∩ radialTruncation (1 + C) (face l i)) -
        volume.real ((body l + (0 : ℝ) • A) ∩ radialTruncation (1 + C) (face l i))) / t)
      (𝓝[>] 0) (𝓝 (facetWeight l i v hv * l i a)) := by
  let := Fintype.ofFinite ι
  have h := Filter.Tendsto.const_mul
    (volumeFactor (continuousEquiv (l i) v hv) : ℝ)
    (tendsto_facet_integral_quotient l hl hS i v hv hAcompact hA hA0 ha hmax hC hbound)
  have heq : (volumeFactor (continuousEquiv (l i) v hv) : ℝ) *
      (l i a * volume.real (facetBase l i v)) = facetWeight l i v hv * l i a := by
    unfold facetWeight
    ring
  rw [heq] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [sector_volume_identity l hS i v hv hAcompact (by positivity) t,
      sector_volume_identity l hS i v hv hAcompact (by positivity) 0]
    ring

/-- First variation for any compact convex added set containing the origin.
All support values on the right are the actual suprema on that set. -/
theorem tendsto_volume_quotient_centered
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hA0 : (0 : E) ∈ A) :
    Tendsto (fun t : ℝ => (volume.real (body l + t • A) - volume.real (body l)) / t)
      (𝓝[>] 0)
      (𝓝 (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_uniform_normal_bound l hAcompact
  choose a ha hsupp using fun i => SupportGeometry.exists_support hAcompact ⟨0, hA0⟩ (l i)
  have hmax (i : ι) (x : E) (hx : x ∈ A) : l i x ≤ l i (a i) := by
    rw [hsupp i]
    exact SupportGeometry.le_support hAcompact (l i) hx
  let f : ι → ℝ → ℝ := fun i t =>
    volume.real ((body l + t • A) ∩ radialTruncation (1 + C) (face l i))
  have hlim (i : ι) :
      Tendsto (fun t : ℝ => (f i t - f i 0) / t) (𝓝[>] 0)
        (𝓝 (facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
    rw [← hsupp i]
    exact tendsto_sector_volume_quotient l hl hS i (v i) (hv i) hAcompact hA hA0
      (ha i) (hmax i) hC (fun x hx => (le_abs_self _).trans (hbound i x hx))
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  have hdecomp {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      volume.real (body l + t • A) = ∑ i, f i t := by
    apply realVolume_eq_sum_sector_intersections l hl hS (by positivity)
      (hS.add (hAcompact.smul t))
    intro x hx
    apply Iff.mpr (mem_smul_body_iff l (by positivity : 0 < 1 + C) x)
    have hx' := add_smul_subset_smul_body l hC ht
      (fun i a ha => (le_abs_self _).trans (hbound i a ha)) hx
    have hb := Iff.mp (mem_smul_body_iff l (by positivity : 0 < 1 + t * C) x) hx'
    intro i
    exact (hb i).trans (by nlinarith)
  have hzero : body l + (0 : ℝ) • A = body l := by
    rw [Set.zero_smul_set ⟨0, hA0⟩]
    simp
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one)
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin, hlt] with t ht ht1
  rw [hdecomp ht.le ht1.le, ← hzero, hdecomp le_rfl zero_le_one,
    ← Finset.sum_sub_distrib, Finset.sum_div]

/-- The balance identity follows from actual translation invariance applied to
the two oppositely oriented segments. It is not an assumed divergence theorem. -/
theorem facet_balance
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1) (a : E) :
    (∑ i, facetWeight l i (v i) (hv i) * l i a) = 0 := by
  have hp := tendsto_volume_quotient_centered l hl hS v hv
    (SupportGeometry.isCompact_segment (0 : E) a) (convex_segment (0 : E) a)
    (left_mem_segment ℝ (0 : E) a)
  have hm := tendsto_volume_quotient_centered l hl hS v hv
    (SupportGeometry.isCompact_segment (0 : E) (-a)) (convex_segment (0 : E) (-a))
    (left_mem_segment ℝ (0 : E) (-a))
  have htranslate : segment ℝ (0 : E) a = ({a} : Set E) + segment ℝ (0 : E) (-a) := by
    rw [Set.singleton_add]
    change segment ℝ (0 : E) a = a +ᵥ segment ℝ (0 : E) (-a)
    rw [vadd_segment]
    simp only [vadd_eq_add, add_zero, add_neg_cancel]
    exact segment_symm ℝ 0 a
  have hsame (t : ℝ) : volume.real (body l + t • segment ℝ (0 : E) a) =
      volume.real (body l + t • segment ℝ (0 : E) (-a)) := by
    rw [htranslate, realVolume_add_smul_translate]
  have heq := tendsto_nhds_unique hp (hm.congr' (Eventually.of_forall fun t => by
    dsimp only
    rw [hsame]))
  simp only [SupportGeometry.support_segment, map_zero, map_neg] at heq
  have hmax (x : ℝ) : max 0 x - max 0 (-x) = x := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), sub_zero]
    · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
      rw [max_eq_left hx', max_eq_right (neg_nonneg.mpr hx'), zero_sub, neg_neg]
  calc
    (∑ i, facetWeight l i (v i) (hv i) * l i a) =
        ∑ i, facetWeight l i (v i) (hv i) * (max 0 (l i a) - max 0 (-l i a)) := by
      simp only [hmax]
    _ = (∑ i, facetWeight l i (v i) (hv i) * max 0 (l i a)) -
        ∑ i, facetWeight l i (v i) (hv i) * max 0 (-l i a) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr heq

/-- Full first variation for an arbitrary nonempty compact convex added set.
The support values and Haar facet weights retain their literal meanings. -/
theorem tendsto_volume_quotient
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    Tendsto (fun t : ℝ => (volume.real (body l + t • A) - volume.real (body l)) / t)
      (𝓝[>] 0)
      (𝓝 (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))) := by
  classical
  obtain ⟨a, ha⟩ := hAne
  let A' : Set E := ({-a} : Set E) + A
  have hA'compact : IsCompact A' := isCompact_singleton.add hAcompact
  have hA' : Convex ℝ A' := (convex_singleton (-a)).add hA
  have hA'0 : (0 : E) ∈ A' := ⟨-a, rfl, a, ha, neg_add_cancel a⟩
  have hsupp (i : ι) : SupportGeometry.support A' (l i) =
      -l i a + SupportGeometry.support A (l i) := by
    dsimp only [A']
    rw [SupportGeometry.support_add isCompact_singleton (singleton_nonempty _)
      hAcompact ⟨a, ha⟩]
    simp [SupportGeometry.support, map_neg]
  have h := tendsto_volume_quotient_centered l hl hS v hv hA'compact hA' hA'0
  have hsum : (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A' (l i)) =
      ∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i) := by
    simp_rw [hsupp, mul_add, mul_neg]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, facet_balance l hl hS v hv a,
      neg_zero, zero_add]
  rw [hsum] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [show A' = ({-a} : Set E) + A from rfl, realVolume_add_smul_translate]

theorem hasDerivWithinAt_volume
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (body l + t • A))
      (∑ i, facetWeight l i (v i) (hv i) * SupportGeometry.support A (l i)) (Ioi 0) 0 := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).mpr
  have hzero : body l + (0 : ℝ) • A = body l := by
    rw [Set.zero_smul_set hAne]
    simp
  change Tendsto (fun t : ℝ => slope (fun s : ℝ => volume.real (body l + s • A)) 0 t) _ _
  simpa only [slope_def_field, hzero, sub_zero] using
    tendsto_volume_quotient l hl hS v hv hAcompact hA hAne

end GivenFacetMeasures

/-- Canonical actual Haar measures on the facet kernels, so the final endpoint
has no unprovided family of lower-dimensional measures as a hypothesis. -/
def canonicalFacetWeight (l : ι → E →L[ℝ] ℝ) (i : ι) (v : E) (hv : l i v = 1) : ℝ :=
  letI : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
  letI : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
    fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
  facetWeight l i v hv

omit [Nontrivial E] [Fintype ι] in
theorem canonicalFacetWeight_nonneg (l : ι → E →L[ℝ] ℝ)
    (i : ι) (v : E) (hv : l i v = 1) : 0 ≤ canonicalFacetWeight l i v hv := by
  let : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
  let : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
    fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
  exact facetWeight_nonneg l i v hv

omit [Nontrivial E] in
theorem firstVariation_coefficient_mono (l : ι → E →L[ℝ] ℝ)
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A B : Set E} (hA : A.Nonempty) (hB : IsCompact B) (hAB : A ⊆ B) :
    (∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support A (l i)) ≤
      ∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support B (l i) := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (canonicalFacetWeight_nonneg l i (v i) (hv i))
  exact SupportGeometry.support_le hA (l i)
    (fun x hx => SupportGeometry.le_support hB (l i) (hAB hx))

theorem first_variation (l : ι → E →L[ℝ] ℝ)
    (hl : Function.Injective l) (hS : IsCompact (body l))
    (v : ι → E) (hv : ∀ i, l i (v i) = 1)
    {A : Set E} (hAcompact : IsCompact A) (hA : Convex ℝ A) (hAne : A.Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real (body l + t • A))
      (∑ i, canonicalFacetWeight l i (v i) (hv i) * SupportGeometry.support A (l i))
      (Ioi 0) 0 := by
  let : ∀ j, MeasureSpace (LinearMap.ker (l j).toLinearMap) := fun _ => ⟨Measure.addHaar⟩
  let : ∀ j, Measure.IsAddHaarMeasure (volume : Measure (LinearMap.ker (l j).toLinearMap)) :=
    fun _ => by change Measure.IsAddHaarMeasure Measure.addHaar; infer_instance
  exact hasDerivWithinAt_volume l hl hS v hv hAcompact hA hAne

end VolumePolynomials.PolytopeFirstVariation

end
end PolytopeFirstVariation

end Papers.HeineShephard
