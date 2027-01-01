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
public import Papers.HeineShephard.VolumePolynomial.RightTriangleFormula

namespace Papers.HeineShephard

@[expose] public section PlanarLinearMixedArea

/-! # Linear changes of planar mixed area and right triangles -/

noncomputable section
open Set MeasureTheory Module
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

theorem area_mapBody (L : Plane →L[ℝ] Plane) (P : ConvexBody Plane) :
    volume.real (mapBody L P : Set Plane) =
      |LinearMap.det L.toLinearMap| * volume.real (P : Set Plane) := by
  have h := congrArg ENNReal.toReal
    (Measure.addHaar_image_linearMap (volume : Measure Plane) L.toLinearMap (P : Set Plane))
  simpa only [coe_mapBody, ContinuousLinearMap.coe_coe, measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] using h

theorem mixedArea_mapBody (L : Plane →L[ℝ] Plane) (P Q : ConvexBody Plane) :
    mixedArea volume (mapBody L P) (mapBody L Q) =
      |LinearMap.det L.toLinearMap| * mixedArea volume P Q := by
  have h := area_add volume plane_finrank (mapBody L P) (mapBody L Q)
  rw [← mapBody_add, area_mapBody, area_mapBody, area_mapBody,
    area_add volume plane_finrank] at h
  nlinarith

/-- Linear map scaling the two planar coordinates by a and b. -/
def diagonalLinear (a b : ℝ) : Plane →L[ℝ] Plane :=
  (frameMap (a, 0) (0, b)).toContinuousLinearMap

@[simp] theorem diagonalLinear_apply (a b : ℝ) (x : Plane) :
    diagonalLinear a b x = (a * x.1, b * x.2) := by
  change x.1 • ((a, 0) : Plane) + x.2 • ((0, b) : Plane) = _
  ext <;> simp [mul_comm]

@[simp] theorem diagonalLinear_det (a b : ℝ) :
    LinearMap.det (diagonalLinear a b).toLinearMap = a * b := by
  change LinearMap.det (frameMap (a, 0) (0, b)) = _
  rw [frameMap_det]
  simp [determinant]

/-- Planar diagonal equivalence for nonzero determinant. -/
def diagonalEquiv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Plane ≃L[ℝ] Plane :=
  ((diagonalLinear a b).toLinearMap.equivOfDetNeZero
    (by rw [diagonalLinear_det]; exact mul_ne_zero ha hb)).toContinuousLinearEquiv

@[simp] theorem diagonalEquiv_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (x : Plane) :
    diagonalEquiv a b ha hb x = (a * x.1, b * x.2) := diagonalLinear_apply a b x

theorem diagonalEquiv_toContinuousLinearMap (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonalEquiv a b ha hb).toContinuousLinearMap = diagonalLinear a b := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem diagonalEquiv_symm_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (x : Plane) :
    (diagonalEquiv a b ha hb).symm x = (x.1 / a, x.2 / b) := by
  apply (diagonalEquiv a b ha hb).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, diagonalEquiv_apply]
  ext <;> simp [ha, hb, mul_div_cancel₀]

theorem width_map_diagonal (a b : ℝ) (P : ConvexBody Plane) :
    width (mapBody (diagonalLinear a b) P) = |a| * width P := by
  have he : Prod.fst '' (mapBody (diagonalLinear a b) P : Set Plane) =
      (fun x : ℝ => a * x) '' (Prod.fst '' (P : Set Plane)) := by
    simp only [coe_mapBody, Set.image_image]
    congr 1
    funext x
    simp only [diagonalLinear_apply]
  rw [width, he, length_image_mul]
  rfl

theorem height_map_diagonal (a b : ℝ) (P : ConvexBody Plane) :
    height (mapBody (diagonalLinear a b) P) = |b| * height P := by
  have he : Prod.snd '' (mapBody (diagonalLinear a b) P : Set Plane) =
      (fun x : ℝ => b * x) '' (Prod.snd '' (P : Set Plane)) := by
    simp only [coe_mapBody, Set.image_image]
    congr 1
    funext x
    simp only [diagonalLinear_apply]
  rw [height, he, length_image_mul]
  rfl

theorem support_mapBody (L : Plane →L[ℝ] Plane) (P : ConvexBody Plane)
    (l : Plane →L[ℝ] ℝ) :
    SupportGeometry.support (mapBody L P : Set Plane) l =
      SupportGeometry.support (P : Set Plane) (l.comp L) := by
  simp only [SupportGeometry.support, coe_mapBody, Set.image_image]
  rfl

theorem support_inverse_diagonal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (P : ConvexBody Plane) (e : Plane) :
    |a * b| * SupportGeometry.support
        (mapBody (diagonalEquiv a b ha hb).symm.toContinuousLinearMap P : Set Plane) (normal e) =
      SupportGeometry.support (P : Set Plane)
        (normal (|a * b| / b * e.1, |a * b| / a * e.2)) := by
  rw [support_mapBody, ← support_smul_functional _ _ (abs_nonneg _)]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, diagonalEquiv_symm_apply, normal_apply, smul_eq_mul]
  field_simp [ha, hb]

/-- Diagonal image of the unit triangle with axis factors a and b. -/
def rightTriangle (a b : ℝ) : ConvexBody Plane := mapBody (diagonalLinear a b) unitTriangle

@[simp] theorem rightTriangle_width (a b : ℝ) : width (rightTriangle a b) = |a| := by
  rw [rightTriangle, width_map_diagonal, width_unitTriangle, mul_one]

@[simp] theorem rightTriangle_height (a b : ℝ) : height (rightTriangle a b) = |b| := by
  rw [rightTriangle, height_map_diagonal, height_unitTriangle, mul_one]

theorem rightTriangle_finiteHull (a b : ℝ) :
    PolytopeGeometry.IsFiniteHull (rightTriangle a b : Set Plane) :=
  unitTriangle_finiteHull.linear_image (diagonalLinear a b).toLinearMap

theorem rightTriangle_support (a b : ℝ) (l : Plane →L[ℝ] ℝ) :
    SupportGeometry.support (rightTriangle a b : Set Plane) l =
      max 0 (max (a * l (1, 0)) (b * l (0, 1))) := by
  let M := max 0 (max (a * l (1, 0)) (b * l (0, 1)))
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMa : a * l (1, 0) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMb : b * l (0, 1) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  apply le_antisymm
  · apply SupportGeometry.support_le (rightTriangle a b).nonempty l
    rintro x ⟨y, hy, rfl⟩
    rw [diagonalLinear_apply, functional_coordinates]
    have h1 := mul_le_mul_of_nonneg_left hMa hy.1
    have h2 := mul_le_mul_of_nonneg_left hMb hy.2.1
    have hsum := mul_le_mul_of_nonneg_right hy.2.2 hM0
    change _ ≤ M
    nlinarith
  · apply max_le
    · have hx : (0 : Plane) ∈ rightTriangle a b :=
        ⟨0, ⟨le_rfl, le_rfl, by norm_num⟩, by simp⟩
      simpa only [map_zero] using SupportGeometry.le_support (rightTriangle a b).isCompact l hx
    · apply max_le
      · have hx : ((a, 0) : Plane) ∈ rightTriangle a b :=
          ⟨(1, 0), ⟨zero_le_one, le_rfl, by norm_num⟩, by simp⟩
        have h := SupportGeometry.le_support (rightTriangle a b).isCompact l hx
        simpa only [functional_coordinates l (a, 0), zero_mul, add_zero] using h
      · have hx : ((0, b) : Plane) ∈ rightTriangle a b :=
          ⟨(0, 1), ⟨le_rfl, zero_le_one, by norm_num⟩, by simp⟩
        have h := SupportGeometry.le_support (rightTriangle a b).isCompact l hx
        simpa only [functional_coordinates l (0, b), zero_mul, zero_add] using h

theorem rightTriangle_mixedArea (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (A : ConvexBody Plane) :
    2 * mixedArea volume A (rightTriangle a b) =
      SupportGeometry.support (A : Set Plane) (normal (0, -(|a * b| / a))) +
      SupportGeometry.support (A : Set Plane) (normal (|a * b| / b, 0)) +
      SupportGeometry.support (A : Set Plane) (normal (-(|a * b| / b), |a * b| / a)) := by
  let T := diagonalEquiv a b ha hb
  let A' := mapBody T.symm.toContinuousLinearMap A
  have hA : mapBody T.toContinuousLinearMap A' = A := by
    apply ConvexBody.ext
    simp only [A', coe_mapBody, Set.image_image]
    change (fun x => T (T.symm x)) '' (A : Set Plane) = (A : Set Plane)
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hyx : y = x := by simpa only [ContinuousLinearEquiv.apply_symm_apply] using he
      exact hyx ▸ hy
    · intro hx
      exact ⟨x, hx, T.apply_symm_apply x⟩
  have h := mixedArea_mapBody T.toContinuousLinearMap A' unitTriangle
  rw [hA, show T.toContinuousLinearMap = diagonalLinear a b from
      diagonalEquiv_toContinuousLinearMap a b ha hb, diagonalLinear_det] at h
  change mixedArea volume A (rightTriangle a b) = |a * b| * mixedArea volume A' unitTriangle at h
  have hf := unitTriangle_mixedArea A'
  have h0 := support_inverse_diagonal a b ha hb A (0, -1)
  have h1 := support_inverse_diagonal a b ha hb A (1, 0)
  have h2 := support_inverse_diagonal a b ha hb A (-1, 1)
  simp only [mul_zero, mul_one, mul_neg_one] at h0 h1 h2
  change |a * b| * SupportGeometry.support (A' : Set Plane) (normal (0, -1)) = _ at h0
  change |a * b| * SupportGeometry.support (A' : Set Plane) (normal (1, 0)) = _ at h1
  change |a * b| * SupportGeometry.support (A' : Set Plane) (normal (-1, 1)) = _ at h2
  nlinarith [congrArg (fun z : ℝ => |a * b| * z) hf]

end VolumePolynomials.PlanarEdges

end
end PlanarLinearMixedArea

@[expose] public section PlanarSupportWidth

/-! # Directional widths as sums of actual support values -/

noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

theorem image_length_eq_support (P : ConvexBody Plane) (l : Plane →L[ℝ] ℝ) :
    volume.real (l '' (P : Set Plane)) =
      SupportGeometry.support (P : Set Plane) l +
        SupportGeometry.support (P : Set Plane) (-l) := by
  let S := l '' (P : Set Plane)
  have hc : IsCompact S := P.isCompact.image l.continuous
  have hv : Convex ℝ S := P.convex.linear_image l.toLinearMap
  have hn : S.Nonempty := P.nonempty.image l
  have hI : S = Icc (sInf S) (sSup S) :=
    eq_Icc_of_connected_compact ⟨hn, Real.convex_iff_isPreconnected.mp hv⟩ hc
  have hle : sInf S ≤ sSup S := csInf_le_csSup hn hc.bddBelow hc.bddAbove
  have hneg : (-l) '' (P : Set Plane) = -S := by
    ext z
    change (∃ x, x ∈ P ∧ (-l) x = z) ↔ -z ∈ S
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, he⟩
      refine ⟨x, hx, ?_⟩
      change -l x = z
      linarith
  change volume.real S = sSup S + sSup ((-l) '' (P : Set Plane))
  rw [hneg, Real.sSup_neg]
  calc
    volume.real S = volume.real (Icc (sInf S) (sSup S)) := congrArg volume.real hI
    _ = sSup S - sInf S := Real.volume_real_Icc_of_le hle
    _ = sSup S + -sInf S := sub_eq_add_neg _ _

@[simp] theorem normal_neg (e : Plane) : normal (-e) = -normal e := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [normal_apply, Prod.fst_neg, Prod.snd_neg, neg_apply]
  ring

@[simp] theorem normal_zero : normal (0 : Plane) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [normal_apply, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self,
    zero_apply]

@[simp] theorem normal_pair_zero : normal ((0, 0) : Plane) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [normal_apply, zero_mul, sub_self, zero_apply]

@[simp] theorem support_zero (P : ConvexBody Plane) :
    SupportGeometry.support (P : Set Plane) (0 : Plane →L[ℝ] ℝ) = 0 := by
  apply le_antisymm
  · exact SupportGeometry.support_le P.nonempty 0 (fun _ _ => le_rfl)
  · obtain ⟨p, hp⟩ := P.nonempty
    exact SupportGeometry.le_support P.isCompact 0 hp

theorem twice_mixedArea_segment_support (P : ConvexBody Plane) (e : Plane) :
    2 * mixedArea volume P (PlanarCorner.segmentBody e) =
      SupportGeometry.support (P : Set Plane) (normal e) +
        SupportGeometry.support (P : Set Plane) (normal (-e)) := by
  rw [twice_mixedArea_segment]
  have he : (determinantMap e).toContinuousLinearMap = normal (-e) := by
    apply ContinuousLinearMap.ext
    intro x
    change determinantMap e x = normal (-e) x
    simp only [determinantMap_apply, normal_apply, Prod.fst_neg, Prod.snd_neg, determinant]
    ring
  change volume.real ((determinantMap e).toContinuousLinearMap '' (P : Set Plane)) = _
  rw [he, image_length_eq_support, normal_neg, neg_neg]
  exact add_comm _ _

theorem support_axisX_sum (P : ConvexBody Plane) :
    SupportGeometry.support (P : Set Plane) (normal (0, 1)) +
      SupportGeometry.support (P : Set Plane) (normal (0, -1)) = width P := by
  have h := twice_mixedArea_segment_support P (0, 1)
  rw [show PlanarCorner.segmentBody (0, 1) = unitY from rfl, twice_mixedArea_unitY] at h
  simpa only [Prod.neg_mk, neg_zero] using h.symm

theorem support_axisY_sum (P : ConvexBody Plane) :
    SupportGeometry.support (P : Set Plane) (normal (1, 0)) +
      SupportGeometry.support (P : Set Plane) (normal (-1, 0)) = height P := by
  have h := twice_mixedArea_segment_support P (1, 0)
  rw [show PlanarCorner.segmentBody (1, 0) = unitX from rfl, twice_mixedArea_unitX] at h
  simpa only [Prod.neg_mk, neg_zero] using h.symm

theorem originSegment_eq_translate_centered (v : Plane) :
    originSegment v = ({(1 / 2 : ℝ) • v} : Set Plane) + centeredSegment v := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(1 / 2 : ℝ) • v, rfl, (t - 1 / 2) • v,
      ⟨t - 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩
    change (1 / 2 : ℝ) • v + (t - 1 / 2) • v = t • v
    rw [← add_smul]
    congr 1
    ring
  · rintro ⟨u, hu, y, ⟨t, ht, rfl⟩, rfl⟩
    change u = (1 / 2 : ℝ) • v at hu
    subst u
    refine ⟨t + 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    change (t + 1 / 2) • v = (1 / 2 : ℝ) • v + t • v
    rw [← add_smul]
    congr 1
    ring

theorem rightTriangle_zero_right (a : ℝ) :
    rightTriangle a 0 = translateBody ((1 / 2 : ℝ) • (a, 0)) (PlanarCorner.segmentBody (a, 0)) := by
  apply ConvexBody.ext
  have he : (rightTriangle a 0 : Set Plane) = originSegment (a, 0) := by
    change (diagonalLinear a 0) '' (unitTriangle : Set Plane) = _
    have hf : (diagonalLinear a 0 : Plane → Plane) =
        (fun t : ℝ => t • ((a, 0) : Plane)) ∘ Prod.fst := by
      funext x
      ext <;> simp [diagonalLinear_apply, mul_comm]
    rw [hf, Set.image_comp, unitTriangle_projections.1]
    rfl
  rw [he, originSegment_eq_translate_centered]
  rfl

theorem rightTriangle_zero_left (b : ℝ) :
    rightTriangle 0 b = translateBody ((1 / 2 : ℝ) • (0, b)) (PlanarCorner.segmentBody (0, b)) := by
  apply ConvexBody.ext
  have he : (rightTriangle 0 b : Set Plane) = originSegment (0, b) := by
    change (diagonalLinear 0 b) '' (unitTriangle : Set Plane) = _
    have hf : (diagonalLinear 0 b : Plane → Plane) =
        (fun t : ℝ => t • ((0, b) : Plane)) ∘ Prod.snd := by
      funext x
      ext <;> simp [diagonalLinear_apply, mul_comm]
    rw [hf, Set.image_comp, unitTriangle_projections.2]
    rfl
  rw [he, originSegment_eq_translate_centered]
  rfl

end VolumePolynomials.PlanarEdges

end
end PlanarSupportWidth

@[expose] public section EdgeTriangles

/-! # A literal right triangle for each oriented edge

Axis vectors give degenerate triangles, namely actual segments. Every vector
has the same three-term support formula. Consequently no sorting of edge
directions is needed in the finite corner calculus.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

/-- Orientation sign determined by the product of the edge coordinates. -/
def orientation (e : Plane) : ℝ := if 0 ≤ e.1 * e.2 then 1 else -1

theorem abs_orientation (e : Plane) : |orientation e| = 1 := by
  unfold orientation
  split_ifs <;> norm_num

theorem orientation_ne_zero (e : Plane) : orientation e ≠ 0 := by
  intro h
  have h' := abs_orientation e
  rw [h, abs_zero] at h'
  norm_num at h'

theorem orientation_mul_product (e : Plane) :
    orientation e * (e.1 * e.2) = |e.1 * e.2| := by
  unfold orientation
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- Axis-aligned right triangle assigned to one directed edge. -/
def triangleFromEdge (e : Plane) : ConvexBody Plane :=
  rightTriangle (orientation e * e.1) (-orientation e * e.2)

@[simp] theorem triangleFromEdge_width (e : Plane) : width (triangleFromEdge e) = |e.1| := by
  rw [triangleFromEdge, rightTriangle_width, abs_mul, abs_orientation, one_mul]

@[simp] theorem triangleFromEdge_height (e : Plane) : height (triangleFromEdge e) = |e.2| := by
  rw [triangleFromEdge, rightTriangle_height, abs_mul, abs_neg, abs_orientation, one_mul]

theorem triangleFromEdge_finiteHull (e : Plane) :
    PolytopeGeometry.IsFiniteHull (triangleFromEdge e : Set Plane) :=
  rightTriangle_finiteHull _ _

theorem triangleFromEdge_mixedArea (e : Plane) (A : ConvexBody Plane) :
    2 * mixedArea volume A (triangleFromEdge e) =
      SupportGeometry.support (A : Set Plane) (normal e) +
      SupportGeometry.support (A : Set Plane) (normal (0, -e.2)) +
      SupportGeometry.support (A : Set Plane) (normal (-e.1, 0)) := by
  rcases e with ⟨x, y⟩
  by_cases hx : x = 0
  · subst x
    have h := twice_mixedArea_segment_support A (0, -y)
    simp only [triangleFromEdge, orientation, zero_mul, le_refl, ite_eq_left, one_mul,
      neg_one_mul, rightTriangle_zero_left, mixedArea_translate_right,
      neg_zero, normal_pair_zero, support_zero, add_zero]
    simpa only [Prod.neg_mk, neg_zero, neg_neg, add_comm] using h
  by_cases hy : y = 0
  · subst y
    have h := twice_mixedArea_segment_support A (x, 0)
    simp only [triangleFromEdge, orientation, mul_zero, le_refl, ite_eq_left, one_mul,
      rightTriangle_zero_right, mixedArea_translate_right,
      neg_zero, normal_pair_zero, support_zero, add_zero]
    simpa only [Prod.neg_mk, neg_zero] using h
  let k := orientation (x, y)
  have hk : k ≠ 0 := orientation_ne_zero _
  have ha : k * x ≠ 0 := mul_ne_zero hk hx
  have hb : -k * y ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hk) hy
  have hab : |(k * x) * (-k * y)| = |x * y| := by
    simp only [abs_mul, abs_neg, show |k| = 1 from abs_orientation _, one_mul]
  have hdiva : |(k * x) * (-k * y)| / (k * x) = y := by
    apply (div_eq_iff ha).mpr
    rw [hab]
    calc
      |x * y| = k * (x * y) := (orientation_mul_product (x, y)).symm
      _ = y * (k * x) := by ring
  have hdivb : |(k * x) * (-k * y)| / (-k * y) = -x := by
    apply (div_eq_iff hb).mpr
    rw [hab]
    calc
      |x * y| = k * (x * y) := (orientation_mul_product (x, y)).symm
      _ = -x * (-k * y) := by ring
  have h := rightTriangle_mixedArea (k * x) (-k * y) ha hb A
  rw [hdiva, hdivb, neg_neg] at h
  change 2 * mixedArea volume A (triangleFromEdge (x, y)) = _ at h
  linarith

/-- The edge together with two axial edges closing its triangle. -/
def edgeTriple (e : Plane) : Fin 3 → Plane := ![e, (0, -e.2), (-e.1, 0)]

theorem triangleFromEdge_represents (e : Plane) : Represents (triangleFromEdge e)
    (edgeTriple e) := by
  intro A
  simpa only [edgeTriple, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, add_assoc] using triangleFromEdge_mixedArea e A

theorem positive_negative_parts (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

theorem hinge_kernel_identity (u v : ℝ) :
    max 0 (max u v) + max 0 (-u) + max 0 (-v) =
      |u| + |v| - min (max u 0) (max v 0) := by
  have hm : max 0 (max u v) = max (max u 0) (max v 0) := by
    simp only [max_assoc, max_left_comm, max_comm, max_self]
  rw [hm, max_comm 0 (-u), max_comm 0 (-v)]
  linarith [max_add_min (max u 0) (max v 0), positive_negative_parts u,
    positive_negative_parts v]

/-- Nonnegative pairwise correction from the two oriented cross-products. -/
def pairKernel (e f : Plane) : ℝ :=
  min (max (orientation e * e.1 * f.2) 0) (max (orientation e * e.2 * f.1) 0)

theorem pairKernel_nonnegative (e f : Plane) : 0 ≤ pairKernel e f :=
  le_min (le_max_right _ _) (le_max_right _ _)

theorem triangleFromEdge_support (e f : Plane) :
    SupportGeometry.support (triangleFromEdge e : Set Plane) (normal f) =
      max 0 (max (orientation e * e.1 * f.2) (orientation e * e.2 * f.1)) := by
  rw [triangleFromEdge, rightTriangle_support]
  simp only [normal_apply, mul_one, mul_zero, zero_sub, sub_zero]
  congr 2; ring

theorem triangle_pair_mixedArea (e f : Plane) :
    2 * mixedArea volume (triangleFromEdge e) (triangleFromEdge f) =
      |e.1| * |f.2| + |e.2| * |f.1| - pairKernel e f := by
  let u := orientation e * e.1 * f.2
  let v := orientation e * e.2 * f.1
  have h0 : SupportGeometry.support (triangleFromEdge e : Set Plane) (normal f) =
      max 0 (max u v) := triangleFromEdge_support e f
  have h1 : SupportGeometry.support (triangleFromEdge e : Set Plane) (normal (0, -f.2)) =
      max 0 (-u) := by
    rw [triangleFromEdge_support]
    simp only [u, mul_zero, mul_neg, max_comm]
    exact max_eq_right (le_max_left _ _)
  have h2 : SupportGeometry.support (triangleFromEdge e : Set Plane) (normal (-f.1, 0)) =
      max 0 (-v) := by
    rw [triangleFromEdge_support]
    simp only [v, mul_zero, mul_neg]
    exact max_eq_right (le_max_left _ _)
  have hu : |u| = |e.1| * |f.2| := by simp only [u, abs_mul, abs_orientation, one_mul]
  have hv : |v| = |e.2| * |f.1| := by simp only [v, abs_mul, abs_orientation, one_mul]
  rw [triangleFromEdge_mixedArea, h0, h1, h2, hinge_kernel_identity, hu, hv]
  rfl

theorem positive_parts_min (u v : ℝ) :
    min (max u 0) (max v 0) =
      if 0 < u ∧ 0 < v then min |u| |v| else 0 := by
  by_cases h : 0 < u ∧ 0 < v
  · rw [ite_eq_left h, max_eq_left h.1.le, max_eq_left h.2.le,
      abs_of_pos h.1, abs_of_pos h.2]
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with hu | hv
    · rw [max_eq_right (le_of_not_gt hu), min_eq_left (le_max_right _ _)]
    · rw [max_eq_right (le_of_not_gt hv), min_eq_right (le_max_right _ _)]

theorem positive_cross_iff (e f : Plane) :
    (0 < orientation e * e.1 * f.2 ∧ 0 < orientation e * e.2 * f.1) ↔
      (0 < e.1 * f.1 ∧ 0 < e.2 * f.2) := by
  by_cases hx : e.1 = 0
  · simp [hx]
  by_cases hy : e.2 = 0
  · simp [hy]
  have hprod : 0 < |e.1 * e.2| := abs_pos.mpr (mul_ne_zero hx hy)
  have hfirst : (orientation e * e.1 * f.2) * e.2 ^ 2 =
      |e.1 * e.2| * (e.2 * f.2) := by
    calc
      _ = (orientation e * (e.1 * e.2)) * (e.2 * f.2) := by ring
      _ = _ := by rw [orientation_mul_product]
  have hsecond : (orientation e * e.2 * f.1) * e.1 ^ 2 =
      |e.1 * e.2| * (e.1 * f.1) := by
    calc
      _ = (orientation e * (e.1 * e.2)) * (e.1 * f.1) := by ring
      _ = _ := by rw [orientation_mul_product]
  have h₁ : (0 < orientation e * e.1 * f.2) ↔ 0 < e.2 * f.2 := by
    rw [← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hy), hfirst,
      mul_pos_iff_of_pos_left hprod]
  have h₂ : (0 < orientation e * e.2 * f.1) ↔ 0 < e.1 * f.1 := by
    rw [← mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hx), hsecond,
      mul_pos_iff_of_pos_left hprod]
  rw [h₁, h₂, and_comm]

/-- The same-corner minimum for two edges. Axis vectors
contribute zero automatically. -/
theorem pairKernel_eq_min (e f : Plane) :
    pairKernel e f = if 0 < e.1 * f.1 ∧ 0 < e.2 * f.2 then
      min (|e.1| * |f.2|) (|e.2| * |f.1|) else 0 := by
  rw [pairKernel, positive_parts_min]
  simp only [positive_cross_iff, abs_mul, abs_orientation, one_mul]

theorem pairKernel_symmetric (e f : Plane) : pairKernel e f = pairKernel f e := by
  rw [pairKernel_eq_min, pairKernel_eq_min]
  simp only [mul_comm, min_comm]

end VolumePolynomials.PlanarEdges

end
end EdgeTriangles

@[expose] public section CornerAreaIdentity

/-! # Exact corner area identities from actual right triangles

Each vector is replaced by a literal right triangle. Summing their three-term
mixed-area formulas and using the proved balance and width identities supplies
the exact area and mixed-area corner formulas. No shoelace formula, angular
sorting, or polygon reconstruction is assumed.
-/

noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators

namespace VolumePolynomials.PlanarEdges

open PlanarExtrusion PlanarMixedForm PlanarCorner OAI.Paper092

@[simp] theorem normal_smul (r : ℝ) (e : Plane) : normal (r • e) = r • normal e := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [normal_apply, Prod.smul_fst, Prod.smul_snd,
    smul_apply, smul_eq_mul]
  ring

theorem support_normal_signed_smul (P : ConvexBody Plane) (r : ℝ) (e : Plane) :
    SupportGeometry.support (P : Set Plane) (normal (r • e)) =
      max r 0 * SupportGeometry.support (P : Set Plane) (normal e) +
        max (-r) 0 * SupportGeometry.support (P : Set Plane) (normal (-e)) := by
  rcases le_total 0 r with hr | hr
  · rw [normal_smul, support_smul_functional _ _ hr, max_eq_left hr,
      max_eq_right (neg_nonpos.mpr hr), zero_mul, add_zero]
  · have he : r • e = (-r) • (-e) := by module
    rw [he, normal_smul, support_smul_functional _ _ (neg_nonneg.mpr hr),
      max_eq_right hr, max_eq_left (neg_nonneg.mpr hr), zero_mul, zero_add]

theorem support_sum_balanced {ι : Type*} [Fintype ι]
    (A : ConvexBody Plane) (r : ι → ℝ) (v : Plane) (c : ℝ)
    (hp : (∑ i, max (r i) 0) = c) (hn : (∑ i, max (-r i) 0) = c) :
    (∑ i, SupportGeometry.support (A : Set Plane) (normal (r i • v))) =
      c * (SupportGeometry.support (A : Set Plane) (normal v) +
        SupportGeometry.support (A : Set Plane) (normal (-v))) := by
  simp_rw [support_normal_signed_smul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp, hn]
  ring

theorem width_sum {ι : Type*} [Fintype ι] (K : ι → ConvexBody Plane) :
    width (∑ i, K i) = ∑ i, width (K i) := by
  calc
    width (∑ i, K i) = 2 * mixedArea volume (∑ i, K i) unitY :=
      (twice_mixedArea_unitY _).symm
    _ = 2 * ∑ i, mixedArea volume (K i) unitY := by rw [mixedArea_sum_left]
    _ = ∑ i, width (K i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => twice_mixedArea_unitY (K i))

theorem height_sum {ι : Type*} [Fintype ι] (K : ι → ConvexBody Plane) :
    height (∑ i, K i) = ∑ i, height (K i) := by
  calc
    height (∑ i, K i) = 2 * mixedArea volume (∑ i, K i) unitX :=
      (twice_mixedArea_unitX _).symm
    _ = 2 * ∑ i, mixedArea volume (K i) unitX := by rw [mixedArea_sum_left]
    _ = ∑ i, height (K i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => twice_mixedArea_unitX (K i))

/-- Minkowski sum of the right triangles associated to the indexed edges. -/
def triangleSum {ι : Type*} [Fintype ι] (e : ι → Plane) : ConvexBody Plane :=
  ∑ i, triangleFromEdge (e i)

theorem triangleSum_width {ι : Type*} [Fintype ι] (e : ι → Plane) :
    width (triangleSum e) = ∑ i, |(e i).1| := by
  simp only [triangleSum, width_sum, triangleFromEdge_width]

theorem triangleSum_height {ι : Type*} [Fintype ι] (e : ι → Plane) :
    height (triangleSum e) = ∑ i, |(e i).2| := by
  simp only [triangleSum, height_sum, triangleFromEdge_height]

theorem Represents.axis_correction_x {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) (A : ConvexBody Plane) :
    (∑ i, SupportGeometry.support (A : Set Plane) (normal (0, -(e i).2))) =
      height P * width A := by
  have hp := h.signed_variation
  have hsum := support_sum_balanced A (fun i => -(e i).2) (0, 1) (height P)
    hp.2.2.2 (by simpa only [neg_neg] using hp.2.1)
  have he (i : ι) : (-(e i).2) • ((0, 1) : Plane) = (0, -(e i).2) := by
    ext <;> simp
  simp only [he, Prod.neg_mk, neg_zero, support_axisX_sum] at hsum
  exact hsum

theorem Represents.axis_correction_y {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) (A : ConvexBody Plane) :
    (∑ i, SupportGeometry.support (A : Set Plane) (normal (-(e i).1, 0))) =
      width P * height A := by
  have hp := h.signed_variation
  have hsum := support_sum_balanced A (fun i => -(e i).1) (1, 0) (width P)
    hp.2.2.1 (by simpa only [neg_neg] using hp.1)
  have he (i : ι) : (-(e i).1) • ((1, 0) : Plane) = (-(e i).1, 0) := by
    ext <;> simp
  simp only [he, Prod.neg_mk, neg_zero, support_axisY_sum] at hsum
  exact hsum

theorem Represents.triangleSum_functional {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) (A : ConvexBody Plane) :
    2 * mixedArea volume A (triangleSum e) = 2 * mixedArea volume A P +
      height P * width A + width P * height A := by
  rw [triangleSum, mixedArea_sum_right, Finset.mul_sum]
  simp_rw [triangleFromEdge_mixedArea]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h A,
    h.axis_correction_x A, h.axis_correction_y A]

/-- Sum of the corner corrections over all pairs from two edge families. -/
def cornerPairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → Plane) (f : κ → Plane) : ℝ := ∑ i, ∑ j, pairKernel (e i) (f j)

theorem cornerPairing_nonnegative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → Plane) (f : κ → Plane) : 0 ≤ cornerPairing e f :=
  Finset.sum_nonneg (fun _i _ => Finset.sum_nonneg (fun _j _ => pairKernel_nonnegative _ _))

theorem cornerPairing_symmetric {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → Plane) (f : κ → Plane) : cornerPairing e f = cornerPairing f e := by
  rw [cornerPairing, cornerPairing, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl (fun i _ => pairKernel_symmetric _ _)

theorem triangleSum_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → Plane) (f : κ → Plane) :
    2 * mixedArea volume (triangleSum e) (triangleSum f) =
      (∑ i, |(e i).1|) * (∑ j, |(f j).2|) +
      (∑ i, |(e i).2|) * (∑ j, |(f j).1|) - cornerPairing e f := by
  rw [triangleSum, triangleSum, mixedArea_sum_left, Finset.mul_sum]
  simp_rw [mixedArea_sum_right, Finset.mul_sum, triangle_pair_mixedArea]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, cornerPairing]

/-- Mixed area in terms of finite edge representations. -/
theorem Represents.mixedArea_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : ConvexBody Plane} {e : ι → Plane} {f : κ → Plane}
    (hP : Represents P e) (hQ : Represents Q f) :
    2 * mixedArea volume P Q =
      width P * height Q + height P * width Q - cornerPairing e f := by
  have hQP := hQ.triangleSum_functional P
  have hPT := hP.triangleSum_functional (triangleSum f)
  have hpair := triangleSum_pairing e f
  rw [mixedArea_symm volume (triangleSum f) (triangleSum e),
    mixedArea_symm volume (triangleSum f) P,
    triangleSum_width, triangleSum_height, hQ.total_variation.1, hQ.total_variation.2] at hPT
  rw [hP.total_variation.1, hP.total_variation.2,
    hQ.total_variation.1, hQ.total_variation.2] at hpair
  nlinarith

/-- Ordinary area from the finite edge representation. -/
theorem Represents.area_identity {ι : Type*} [Fintype ι]
    {P : ConvexBody Plane} {e : ι → Plane} (h : Represents P e) :
    volume.real (P : Set Plane) = width P * height P - cornerPairing e e / 2 := by
  have harea := h.mixedArea_identity h
  rw [mixedArea_diagonal volume plane_finrank] at harea
  nlinarith

end VolumePolynomials.PlanarEdges

end
end CornerAreaIdentity

end Papers.HeineShephard
