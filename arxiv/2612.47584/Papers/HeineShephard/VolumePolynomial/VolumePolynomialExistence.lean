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
public import Papers.HeineShephard.VolumePolynomial.FiniteBodyApproximation
public import Papers.HeineShephard.VolumePolynomial.Foundation
public import Papers.HeineShephard.VolumePolynomial.PyramidVolume

namespace Papers.HeineShephard

@[expose] public section HalfspacePyramids

/-!
# Volume decomposition of a bounded finite halfspace intersection

Inequalities are normalized to `lᵢ x ≤ 1`, so the origin is strictly feasible.
Every nonzero point lies on a radial segment to an active face. Distinct radial
pyramids overlap only in the kernel of a nonzero linear functional, hence in a
Lebesgue-null set. This proves the full facet-pyramid volume identity from set
geometry and measure additivity; no triangulation or divergence theorem is used.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise BigOperators

namespace VolumePolynomials.HalfspacePyramids

open PyramidVolume

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Intersection of the halfspaces with common right-hand side one. -/
def body (l : ι → E →L[ℝ] ℝ) : Set E := {x | ∀ i, l i x ≤ 1}

/-- Face where the ith normalized inequality is attained. -/
def face (l : ι → E →L[ℝ] ℝ) (i : ι) : Set E :=
  {x | x ∈ body l ∧ l i x = 1}

omit [Fintype ι] in
theorem zero_mem_body (l : ι → E →L[ℝ] ℝ) : (0 : E) ∈ body l := by
  intro i
  simp

omit [Fintype ι] in
theorem face_compact (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) (i : ι) :
    IsCompact (face l i) :=
  hC.inter_right (isClosed_eq (l i).continuous continuous_const)

omit [Fintype ι] in
theorem radialHull_face_subset (l : ι → E →L[ℝ] ℝ) (i : ι) :
    radialHull (face l i) ⊆ body l := by
  rintro x ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ j
  change l j (r • y) ≤ 1
  rw [map_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (hy.1 j) hr.1).trans (by simpa using hr.2)

omit [Fintype ι] in
/-- Boundedness excludes a nonzero direction on which all defining functionals
are nonpositive, since its entire positive ray would remain in the body. -/
theorem exists_positive_normal [Finite ι] (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l))
    {x : E} (hx : x ≠ 0) : ∃ i, 0 < l i x := by
  let := Fintype.ofFinite ι
  by_contra! h
  obtain ⟨R, hR, hbound⟩ := hC.isBounded.exists_pos_norm_le
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c : ℝ := (R + 1) / ‖x‖
  have hc : 0 < c := div_pos (by linarith) hn
  have hcx : c • x ∈ body l := by
    intro i
    rw [map_smul, smul_eq_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos hc.le (h i)).trans zero_le_one
  have hb := hbound (c • x) hcx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hb
  dsimp only [c] at hb
  rw [div_mul_cancel₀ _ hn.ne'] at hb
  linarith

omit [Fintype ι] in
/-- The maximum active value provides an exact radial representation. -/
theorem mem_radialHull_face_of_ne_zero [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l))
    {x : E} (hx : x ∈ body l) (hx0 : x ≠ 0) :
    ∃ i, x ∈ radialHull (face l i) := by
  let := Fintype.ofFinite ι
  classical
  obtain ⟨j, hj⟩ := exists_positive_normal l hC hx0
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => l i x)
    ⟨j, Finset.mem_univ j⟩
  have hm : 0 < l i x := hj.trans_le (hmax j (Finset.mem_univ j))
  let y : E := (l i x)⁻¹ • x
  have hy : y ∈ face l i := by
    constructor
    · intro k
      change l k ((l i x)⁻¹ • x) ≤ 1
      rw [map_smul, smul_eq_mul]
      have h := mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ k))
        (inv_nonneg.mpr hm.le)
      simpa only [inv_mul_cancel₀ hm.ne'] using h
    · change l i ((l i x)⁻¹ • x) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']
  refine ⟨i, (l i x, y), ⟨⟨hm.le, hx i⟩, hy⟩, ?_⟩
  simp only [y, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]

omit [Fintype ι] in
theorem body_subset_radialHull_union_zero [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) :
    body l ⊆ (⋃ i, radialHull (face l i)) ∪ {0} := by
  let := Fintype.ofFinite ι
  intro x hx
  by_cases hx0 : x = 0
  · exact Or.inr hx0
  · obtain ⟨i, hi⟩ := mem_radialHull_face_of_ne_zero l hC hx hx0
    exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)

omit [Fintype ι] in
/-- On the intersection of two radial pyramids the normalized facet functionals
agree. This statement also includes the common apex. -/
theorem radialHull_inter_subset_ker (l : ι → E →L[ℝ] ℝ) (i j : ι) :
    radialHull (face l i) ∩ radialHull (face l j) ⊆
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

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

omit [Nontrivial E] [Fintype ι] in
theorem radialHull_faces_aedisjoint
    (l : ι → E →L[ℝ] ℝ) (hl : Function.Injective l) :
    Pairwise (fun i j => AEDisjoint volume (radialHull (face l i)) (radialHull (face l j))) := by
  intro i j hij
  change volume (radialHull (face l i) ∩ radialHull (face l j)) = 0
  have hk : LinearMap.ker ((l i - l j).toLinearMap) ≠ ⊤ := by
    intro htop
    apply hij
    apply hl
    ext x
    have hx : x ∈ LinearMap.ker ((l i - l j).toLinearMap) := by
      rw [htop]
      exact Submodule.mem_top
    change l i x - l j x = 0 at hx
    exact sub_eq_zero.mp hx
  exact measure_mono_null (radialHull_inter_subset_ker l i j)
    (Measure.addHaar_submodule volume _ hk)

omit [Fintype ι] in
theorem volume_body_eq_radialHull_union [Finite ι]
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) :
    volume (body l) = volume (⋃ i, radialHull (face l i)) := by
  let := Fintype.ofFinite ι
  apply le_antisymm
  · calc
      volume (body l) ≤ volume ((⋃ i, radialHull (face l i)) ∪ {0}) :=
        measure_mono (body_subset_radialHull_union_zero l hC)
      _ ≤ volume (⋃ i, radialHull (face l i)) + volume ({0} : Set E) := measure_union_le _ _
      _ = volume (⋃ i, radialHull (face l i)) := by simp
  · apply measure_mono
    exact iUnion_subset (radialHull_face_subset l)

/-- The full finite pyramid decomposition of actual Lebesgue volume. Redundant
inequalities are allowed; their pyramids automatically have zero volume when
their faces have smaller dimension. -/
theorem realVolume_body_eq_sum_radialHull
    (l : ι → E →L[ℝ] ℝ) (hC : IsCompact (body l)) (hl : Function.Injective l) :
    volume.real (body l) = ∑ i, volume.real (radialHull (face l i)) := by
  have hmeasure : volume.real (body l) = volume.real (⋃ i, radialHull (face l i)) :=
    congrArg ENNReal.toReal (volume_body_eq_radialHull_union l hC)
  rw [hmeasure]
  classical
  simpa using measureReal_biUnion_finset₀ (μ := volume) (s := Finset.univ)
    (f := fun i => radialHull (face l i))
    (fun i _ j _ hij => radialHull_faces_aedisjoint l hl hij)
    (fun i _ => (radialHull_compact (face_compact l hC i)).measurableSet.nullMeasurableSet)
    (fun i _ => (radialHull_compact (face_compact l hC i)).measure_ne_top)

end Measure
end VolumePolynomials.HalfspacePyramids

end
end HalfspacePyramids

@[expose] public section CenteredFacetFamily

/-!
# Centered finite facet families and their genuine lower-dimensional bodies

The height coefficients are supports of the original summands. Containing the
origin makes each one nonnegative; interior of the total makes every positive
weighted height positive. The lower-dimensional bodies are actual projected
exposed faces in the kernels of the facet functionals.
-/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem support_nonneg_of_zero_mem {A : Set E} (hA : IsCompact A)
    (h0 : (0 : E) ∈ A) (l : E →L[ℝ] ℝ) :
    0 ≤ SupportGeometry.support A l := by
  simpa only [map_zero] using SupportGeometry.le_support hA l h0

theorem support_pos_of_zero_mem_interior {A : Set E} (hA : IsCompact A)
    (h0 : (0 : E) ∈ interior A) (l : E →L[ℝ] ℝ) (hl : l ≠ 0) :
    0 < SupportGeometry.support A l := by
  obtain ⟨v, hv⟩ := LinearFrame.exists_unit_value l hl
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let t : ℝ := ε / (2 * ‖v‖)
  have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hn)
  have htv : t • v ∈ A := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have heq : t * ‖v‖ = ε / 2 := by dsimp [t]; field_simp
    rw [heq]
    linarith
  have h := SupportGeometry.le_support hA l htv
  simp only [map_smul, smul_eq_mul, hv, mul_one] at h
  exact ht.trans_le h

theorem exposed_eq_support_level {A : Set E} (hA : IsCompact A) (hne : A.Nonempty)
    (l : E →L[ℝ] ℝ) :
    l.toExposed A = {x | x ∈ A ∧ l x = SupportGeometry.support A l} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, le_antisymm (SupportGeometry.le_support hA l hx.1)
      (SupportGeometry.support_le hne l hx.2)⟩
  · rintro ⟨hx, heq⟩
    refine ⟨hx, ?_⟩
    intro y hy
    rw [heq]
    exact SupportGeometry.le_support hA l hy

namespace FixedFacets

variable {ι : Type*} [Fintype ι] {A : ι → Set E} (D : FixedFacets A)

/-- Support value of the jth summand in the ith facet direction. -/
def heightCoefficient (i : Fin D.count) (j : ι) : ℝ :=
  SupportGeometry.support (A j) (D.normal i)

/-- Weighted sum of the supporting heights in one facet direction. -/
def height (t : ι → ℝ) (i : Fin D.count) : ℝ :=
  ∑ j, t j * D.heightCoefficient i j

theorem heightCoefficient_nonneg (hA : ∀ j, IsCompact (A j))
    (h0 : ∀ j, (0 : E) ∈ A j) (i : Fin D.count) (j : ι) :
    0 ≤ D.heightCoefficient i j :=
  support_nonneg_of_zero_mem (hA j) (h0 j) (D.normal i)

theorem height_eq_support (hA : ∀ j, IsCompact (A j))
    (hne : ∀ j, (A j).Nonempty) (t : ι → ℝ) (ht : ∀ j, 0 < t j) (i : Fin D.count) :
    D.height t i = SupportGeometry.support (∑ j, t j • A j) (D.normal i) :=
  (support_positive_sum A hA hne t ht (D.normal i)).symm

theorem height_one_pos (hA : ∀ j, IsCompact (A j))
    (h0 : ∀ j, (0 : E) ∈ A j) (hint : (0 : E) ∈ interior (∑ j, A j))
    (i : Fin D.count) : 0 < ∑ j, D.heightCoefficient i j := by
  have hcompact : IsCompact (∑ j, A j) :=
    Finset.sum_induction A IsCompact (fun _ _ ha hb => ha.add hb)
      isCompact_singleton (fun j _ => hA j)
  have h := support_pos_of_zero_mem_interior hcompact hint (D.normal i) (D.normal_ne_zero i)
  rw [SupportGeometry.support_sum Finset.univ A (fun j _ => hA j)
    (fun j _ => ⟨0, h0 j⟩)] at h
  exact h

theorem height_pos (hA : ∀ j, IsCompact (A j))
    (h0 : ∀ j, (0 : E) ∈ A j) (hint : (0 : E) ∈ interior (∑ j, A j))
    (t : ι → ℝ) (ht : ∀ j, 0 < t j) (i : Fin D.count) : 0 < D.height t i := by
  have hn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ D.heightCoefficient i j :=
    fun j _ => D.heightCoefficient_nonneg hA h0 i j
  obtain ⟨j, hj, hjpos⟩ := (Finset.sum_pos_iff_of_nonneg hn).mp (D.height_one_pos hA h0 hint i)
  apply (Finset.sum_pos_iff_of_nonneg (fun j _ =>
    mul_nonneg (ht j).le (D.heightCoefficient_nonneg hA h0 i j))).mpr
  exact ⟨j, hj, mul_pos (ht j) hjpos⟩

/-- Facet functional divided by its height for the weighted body. -/
def normalized (t : ι → ℝ) (i : Fin D.count) : E →L[ℝ] ℝ :=
  (D.height t i)⁻¹ • D.normal i

theorem normalized_le_one_iff (t : ι → ℝ) (i : Fin D.count)
    (hi : 0 < D.height t i) (x : E) :
    D.normalized t i x ≤ 1 ↔ D.normal i x ≤ D.height t i := by
  change (D.height t i)⁻¹ * D.normal i x ≤ 1 ↔ _
  rw [mul_comm, ← div_eq_mul_inv, div_le_one hi]

theorem normalized_eq_one_iff (t : ι → ℝ) (i : Fin D.count)
    (hi : 0 < D.height t i) (x : E) :
    D.normalized t i x = 1 ↔ D.normal i x = D.height t i := by
  change (D.height t i)⁻¹ * D.normal i x = 1 ↔ _
  rw [mul_comm, ← div_eq_mul_inv, div_eq_one_iff_eq hi.ne']

theorem normalized_body (t : ι → ℝ) (ht : ∀ j, 0 < t j)
    (hheight : ∀ i, 0 < D.height t i) :
    HalfspacePyramids.body (D.normalized t) = ∑ j, t j • A j := by
  rw [D.body_eq t ht]
  ext x
  change (∀ i, D.normalized t i x ≤ 1) ↔ _
  simp_rw [D.normalized_le_one_iff t _ (hheight _) x]
  rfl

theorem normalized_injective (t : ι → ℝ) (hheight : ∀ i, 0 < D.height t i) :
    Function.Injective (D.normalized t) := by
  intro i j hij
  apply D.positive_ray_injective i j (div_pos (hheight i) (hheight j))
  have h := congrArg (fun L : E →L[ℝ] ℝ => D.height t i • L) hij
  simpa only [normalized, smul_smul, mul_inv_cancel₀ (hheight i).ne', one_smul,
    ← div_eq_mul_inv] using h

theorem normalized_face (hA : ∀ j, IsCompact (A j))
    (hne : ∀ j, (A j).Nonempty) (t : ι → ℝ) (ht : ∀ j, 0 < t j)
    (hheight : ∀ i, 0 < D.height t i) (i : Fin D.count) :
    HalfspacePyramids.face (D.normalized t) i =
      (D.normal i).toExposed (∑ j, t j • A j) := by
  have hc : IsCompact (∑ j, t j • A j) :=
    Finset.sum_induction _ IsCompact (fun _ _ ha hb => ha.add hb)
      isCompact_singleton (fun j _ => (hA j).image (continuous_const.smul continuous_id))
  have hn : (∑ j, t j • A j).Nonempty :=
    PolytopeFaces.nonempty_sum Finset.univ _ (fun j _ => (hne j).image (fun x => t j • x))
  rw [exposed_eq_support_level hc hn, ← D.height_eq_support hA hne t ht i]
  ext x
  change (x ∈ HalfspacePyramids.body (D.normalized t) ∧ D.normalized t i x = 1) ↔ _
  rw [D.normalized_body t ht hheight, D.normalized_eq_one_iff t i (hheight i) x]
  rfl

end FixedFacets

section KernelBody

variable [FiniteDimensional ℝ E]

/-- Exposed face projected into the kernel along the chosen transverse vector. -/
def kernelBody (K : ConvexBody E) (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    ConvexBody (LinearMap.ker l.toLinearMap) where
  carrier := LinearFrame.kernelPart l v hv '' l.toExposed (K : Set E)
  convex' := (ContinuousLinearMap.toExposed.isExposed.convex K.convex).linear_image
    (LinearFrame.kernelPart l v hv)
  isCompact' := (ContinuousLinearMap.toExposed.isExposed.isCompact K.isCompact).image
    (LinearFrame.kernelPart l v hv).continuous_of_finiteDimensional
  nonempty' := (PolytopeFaces.exposed_nonempty l K.isCompact K.nonempty).image _

theorem kernelBody_isFiniteHull (K : ConvexBody E) (hK : IsFiniteHull (K : Set E))
    (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    IsFiniteHull (kernelBody K l v hv : Set (LinearMap.ker l.toLinearMap)) :=
  (hK.exposed l).linear_image (LinearFrame.kernelPart l v hv)

theorem image_exposed_positive_sum {ι : Type*} [Fintype ι]
    (K : ι → ConvexBody E) (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (t : ι → ℝ) (ht : ∀ j, 0 < t j) :
    Prod.snd '' (LinearFrame.continuousEquiv l v hv ''
      l.toExposed (∑ j, t j • (K j : Set E))) =
        (↑(∑ j, t j • kernelBody (K j) l v hv) : Set (LinearMap.ker l.toLinearMap)) := by
  rw [Set.image_image]
  change LinearFrame.kernelPart l v hv '' l.toExposed (∑ j, t j • (K j : Set E)) = _
  rw [PolytopeFaces.exposed_weighted_sum l Finset.univ _ t (fun j _ => ht j),
    image_weighted_sum, coe_sum_body]
  apply Finset.sum_congr rfl
  intro j hj
  rfl

end KernelBody
end VolumePolynomials.PolytopeGeometry

end
end CenteredFacetFamily

@[expose] public section PolytopeVolumeDecomposition

/-!
# Facet-volume decomposition of positive sums of finite convex hulls

Every entry of the decomposition is built from the given bodies: a nonzero
facet functional, its kernel, a genuine additive Haar measure on that kernel,
and the projected exposed faces of the summands. The volume identity follows
from the exact halfspace representation, disjoint radial pyramids, and Fubini.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PolytopeGeometry

open OAI.Paper092

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

/-- Additive Haar measure on the kernel of the supporting functional. -/
def kernelMeasure (l : E →L[ℝ] ℝ) : Measure (LinearMap.ker l.toLinearMap) :=
  Measure.addHaar

scoped instance kernelMeasure_isAddHaarMeasure (l : E →L[ℝ] ℝ) :
    IsAddHaarMeasure (kernelMeasure l) := by
  unfold kernelMeasure
  infer_instance

/-- Frame volume factor divided by one plus the dimension of the kernel. -/
def facetConstant (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) : ℝ :=
  letI : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  letI : IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  (LinearFrame.volumeFactor (LinearFrame.continuousEquiv l v hv) : ℝ) /
    ((finrank ℝ (LinearMap.ker l.toLinearMap) + 1 : ℕ) : ℝ)

theorem facetConstant_pos (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) :
    0 < facetConstant l v hv := by
  let : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  let : IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  exact PyramidVolume.frame_pyramid_constant_pos (LinearFrame.continuousEquiv l v hv)

theorem realVolume_radialHull_exposed_sum {ι : Type*} [Fintype ι]
    (K : ι → ConvexBody E) (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1)
    (t : ι → ℝ) (ht : ∀ j, 0 < t j)
    (hh : 0 ≤ SupportGeometry.support (∑ j, t j • (K j : Set E)) l) :
    volume.real (PyramidVolume.radialHull (l.toExposed (∑ j, t j • (K j : Set E)))) =
      facetConstant l v hv * SupportGeometry.support (∑ j, t j • (K j : Set E)) l *
        (kernelMeasure l).real
          (↑(∑ j, t j • kernelBody (K j) l v hv) : Set (LinearMap.ker l.toLinearMap)) := by
  let : MeasureSpace (LinearMap.ker l.toLinearMap) := ⟨kernelMeasure l⟩
  let : IsAddHaarMeasure (volume : Measure (LinearMap.ker l.toLinearMap)) :=
    kernelMeasure_isAddHaarMeasure l
  have hc : IsCompact (∑ j, t j • (K j : Set E)) := by
    simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).isCompact
  have hn : (∑ j, t j • (K j : Set E)).Nonempty := by
    simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).nonempty
  have he : IsExposed ℝ (∑ j, t j • (K j : Set E))
      (l.toExposed (∑ j, t j • (K j : Set E))) := ContinuousLinearMap.toExposed.isExposed
  have hplane : ∀ x ∈ l.toExposed (∑ j, t j • (K j : Set E)),
      (LinearFrame.continuousEquiv l v hv x).1 =
        SupportGeometry.support (∑ j, t j • (K j : Set E)) l := by
    intro x hx
    rw [exposed_eq_support_level hc hn l] at hx
    exact hx.2
  have h := PyramidVolume.realVolume_radialHull_of_equiv
    (LinearFrame.continuousEquiv l v hv) (he.isCompact hc) hplane
  rw [image_exposed_positive_sum K l v hv t ht, abs_of_nonneg hh] at h
  rw [h]
  change ((_ : ℝ) * _ / _) * (kernelMeasure l).real _ = (_ / _) * _ * _
  ring

theorem FixedFacets.volume_decomposition [Nontrivial E]
    {ι : Type*} [Fintype ι] (K : ι → ConvexBody E)
    (D : FixedFacets (fun j => (K j : Set E)))
    (h0 : ∀ j, (0 : E) ∈ K j)
    (hint : (0 : E) ∈ interior (∑ j, (K j : Set E)))
    (v : Fin D.count → E) (hv : ∀ i, D.normal i (v i) = 1)
    (t : ι → ℝ) (ht : ∀ j, 0 < t j) :
    volume.real (↑(∑ j, t j • K j) : Set E) =
      ∑ i, facetConstant (D.normal i) (v i) (hv i) * D.height t i *
        (kernelMeasure (D.normal i)).real
          (↑(∑ j, t j • kernelBody (K j) (D.normal i) (v i) (hv i)) :
            Set (LinearMap.ker (D.normal i).toLinearMap)) := by
  have hheight : ∀ i, 0 < D.height t i :=
    D.height_pos (fun j => (K j).isCompact) h0 hint t ht
  have hbody := D.normalized_body t ht hheight
  have hc : IsCompact (HalfspacePyramids.body (D.normalized t)) := by
    rw [hbody]
    simpa only [coe_sum_body, ConvexBody.coe_smul] using (∑ j, t j • K j).isCompact
  rw [coe_sum_body]
  change volume.real (∑ j, t j • (K j : Set E)) = _
  rw [← hbody, HalfspacePyramids.realVolume_body_eq_sum_radialHull
    (D.normalized t) hc (D.normalized_injective t hheight)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [D.normalized_face (fun j => (K j).isCompact) (fun j => (K j).nonempty)
    t ht hheight i]
  have hh : 0 ≤ SupportGeometry.support (∑ j, t j • (K j : Set E)) (D.normal i) := by
    rw [← D.height_eq_support (fun j => (K j).isCompact) (fun j => (K j).nonempty) t ht i]
    exact (hheight i).le
  rw [realVolume_radialHull_exposed_sum K (D.normal i) (v i) (hv i) t ht hh,
    ← D.height_eq_support (fun j => (K j).isCompact) (fun j => (K j).nonempty) t ht i]

/-- The complete geometric data needed by induction on dimension. In
particular, the lower-dimensional bodies and their Haar measures are part of
the constructed data, and the identity concerns actual set volume. -/
structure CenteredDecomposition {n : ℕ} (K : Fin n → ConvexBody E) where
  /-- Number of terms in the lower-dimensional volume decomposition. -/
  count : ℕ
  /-- Codimension-one subspace for each lower-dimensional volume term. -/
  kernel : Fin count → Submodule ℝ E
  /-- Tuple of finite hulls in each codimension-one subspace. -/
  lowerBody : ∀ i, Fin n → ConvexBody (kernel i)
  /-- Haar measure used to compute each lower-dimensional volume. -/
  lowerMeasure : ∀ i, Measure (kernel i)
  lowerMeasure_haar : ∀ i, IsAddHaarMeasure (lowerMeasure i)
  lowerBody_finite : ∀ i j, IsFiniteHull (lowerBody i j : Set (kernel i))
  lower_finrank : ∀ i, finrank ℝ (kernel i) + 1 = finrank ℝ E
  /-- Positive scalar prefactor of each lower-dimensional contribution. -/
  constant : Fin count → ℝ
  constant_pos : ∀ i, 0 < constant i
  /-- Nonnegative height coefficients for each term and each summand. -/
  height : Fin count → Fin n → ℝ
  height_nonneg : ∀ i j, 0 ≤ height i j
  volume_identity : ∀ t : Fin n → ℝ, (∀ j, 0 < t j) →
    volume.real (↑(∑ j, t j • K j) : Set E) =
      ∑ i, constant i * (∑ j, t j * height i j) *
        (lowerMeasure i).real (↑(∑ j, t j • lowerBody i j) : Set (kernel i))

/-- Every centered full-dimensional finite-hull tuple has the exact inductive
volume decomposition, with no simplicity or general-position assumption. -/
theorem exists_centeredDecomposition [Nontrivial E] {n : ℕ}
    (K : Fin n → ConvexBody E) (hK : ∀ j, IsFiniteHull (K j : Set E))
    (h0 : ∀ j, (0 : E) ∈ K j)
    (hint : (0 : E) ∈ interior (∑ j, (K j : Set E))) :
    Nonempty (CenteredDecomposition K) := by
  classical
  obtain ⟨D⟩ := exists_fixedFacets (fun j => (K j : Set E)) hK
    (fun j => (K j).nonempty) ⟨0, hint⟩
  choose v hv using fun i => LinearFrame.exists_unit_value (D.normal i) (D.normal_ne_zero i)
  refine ⟨{
    count := D.count
    kernel := fun i => LinearMap.ker (D.normal i).toLinearMap
    lowerBody := fun i j => kernelBody (K j) (D.normal i) (v i) (hv i)
    lowerMeasure := fun i => kernelMeasure (D.normal i)
    lowerMeasure_haar := fun i => inferInstance
    lowerBody_finite := fun i j => kernelBody_isFiniteHull (K j) (hK j) _ _ _
    lower_finrank := fun i => LinearFrame.finrank_kernel_add_one (D.normal i) (v i) (hv i)
    constant := fun i => facetConstant (D.normal i) (v i) (hv i)
    constant_pos := fun i => facetConstant_pos (D.normal i) (v i) (hv i)
    height := D.heightCoefficient
    height_nonneg := D.heightCoefficient_nonneg (fun j => (K j).isCompact) h0
    volume_identity := fun t ht => D.volume_decomposition K h0 hint v hv t ht
  }⟩

end VolumePolynomials.PolytopeGeometry

end
end PolytopeVolumeDecomposition

@[expose] public section VolumePolynomialExistence

noncomputable section

/-!
# Polynomiality of volume and nonnegative mixed coefficients

The proof is induction on ambient dimension for arbitrary finite convex hulls,
using the actual facet/kernel decomposition. Finite-hull approximation and the
closed evaluation embedding then give the theorem for every tuple of nonempty
compact convex bodies. Degenerate bodies and zero weights are included.
-/

open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials
open PolytopeGeometry

theorem finiteHull_hasPositiveVolumePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {n : ℕ} (K : Fin n → ConvexBody E)
    (hpoly : ∀ i, IsFiniteHull (K i : Set E)) :
    HasPositiveVolumePolynomial volume K := by
  classical
  suffices ∀ d, finrank ℝ E = d → HasPositiveVolumePolynomial volume K from this _ rfl
  intro d hdim
  induction d using Nat.strongRecOn generalizing E with
  | ind d ih =>
    cases d with
    | zero =>
        let : Subsingleton E := Module.finrank_zero_iff.mp hdim
        refine ⟨MvPolynomial.C (volume.real (Set.univ : Set E)), ?_,
          PolynomialNonnegativeCoefficients.C ENNReal.toReal_nonneg, ?_⟩
        · rw [hdim]
          exact MvPolynomial.isHomogeneous_C (σ := Fin n) (R := ℝ)
            (volume.real (Set.univ : Set E))
        · intro t _
          have hset : ((∑ i, t i • K i : ConvexBody E) : Set E) = Set.univ := by
            apply Set.eq_univ_of_forall
            intro x
            obtain ⟨y, hy⟩ := (∑ i, t i • K i : ConvexBody E).nonempty
            exact (Subsingleton.elim y x) ▸ hy
          rw [MvPolynomial.eval_C, hset]
    | succ d =>
        let : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.zero_lt_succ d)
        apply hasPositiveVolumePolynomial_of_centered_case volume ?_ K hpoly
        intro L hL hzero hinterior
        have hint : (0 : E) ∈ interior (∑ i, (L i : Set E)) := by
          simpa only [coe_sum_body] using hinterior
        obtain ⟨D⟩ := exists_centeredDecomposition L hL hzero hint
        have hd : ∀ i, finrank ℝ (D.kernel i) = d := by
          intro i
          exact Nat.add_right_cancel ((D.lower_finrank i).trans hdim)
        have hsmall : ∀ i, HasPositiveVolumePolynomial (D.lowerMeasure i) (D.lowerBody i) := by
          intro i
          let : MeasureSpace (D.kernel i) := ⟨D.lowerMeasure i⟩
          let : Measure.IsAddHaarMeasure (volume : Measure (D.kernel i)) := D.lowerMeasure_haar i
          exact ih d (Nat.lt_succ_self d) (K := D.lowerBody i)
            (hpoly := D.lowerBody_finite i) (hd i)
        choose q hqdegree hqcoeff hqvolume using hsmall
        apply hasPositiveVolumePolynomial_of_facets volume L d hdim D.constant
          (fun i => (D.constant_pos i).le) D.height D.height_nonneg q
          (fun i => (hd i) ▸ hqdegree i) hqcoeff
        intro t ht
        rw [D.volume_identity t ht]
        apply Finset.sum_congr rfl
        intro i _
        rw [hqvolume i t (fun j => (ht j).le)]
        congr 2
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- Minkowski's volume polynomial for every tuple and every dimension, with
ordinary monomial coefficients nonnegative and no interior assumption. -/
theorem exists_nonnegative_volume_polynomial {n d : ℕ} (K : Fin n → Body d) :
    ∃ c : Coefficients n d, (∀ α, 0 ≤ c α) ∧ Realizes K c := by
  apply exists_nonnegative_realizes_of_all_finiteHulls n d _ K
  intro L hL
  exact (finiteHull_hasPositiveVolumePolynomial L hL).exists_realizes

theorem exists_volume_polynomial {n d : ℕ} (K : Fin n → Body d) :
    ∃ c : Coefficients n d, Realizes K c := by
  obtain ⟨c, _, hc⟩ := exists_nonnegative_volume_polynomial K
  exact ⟨c, hc⟩

theorem Realizes.coefficients_nonnegative {n d : ℕ} {K : Fin n → Body d}
    {c : Coefficients n d} (hc : Realizes K c) : ∀ α, 0 ≤ c α := by
  obtain ⟨c', hn, hc'⟩ := exists_nonnegative_volume_polynomial K
  rw [hc.unique hc']
  exact hn

theorem volumeLocus_coefficients_nonnegative {n d : ℕ} {c : Coefficients n d}
    (hc : c ∈ VolumeLocus n d) : ∀ α, 0 ≤ c α := by
  obtain ⟨K, hK⟩ := hc
  exact hK.coefficients_nonnegative

end VolumePolynomials

end
end VolumePolynomialExistence

end Papers.HeineShephard
